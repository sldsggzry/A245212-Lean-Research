import A245212R14All
import A245212R15Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- The larger scale is chosen after bounding the unique negative
correction. This depends only on the number of distinct bases. -/
def outer15 (r : ℕ) := step15 r + scaleCap15 r (step15 r)
def blockCap15 (r : ℕ) := scaleCap15 r (outer15 r)
def supportCap15 (r : ℕ) := (blockCap15 r)^r

theorem outer_ge15 (r : ℕ) : step15 r≤outer15 r := Nat.le_add_right _ _

theorem Cut15.clean {s h B T r R} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hu : s.card≤r) (hR : outer15 r≤R) (hT : T=B^R)
    (ha : join15 one15 s (full15 h)=2) :
    ∀ i ∈ s, i^(h i)≤B := by
  have hmono : step15 s.card≤step15 r := by unfold step15;omega
  have hbig := hmono.trans ((outer_ge15 r).trans hR)
  have he := c.freeze (oneAdmiss15 c.b) hbig hT
    (by rw [ha,sub_self,abs_zero];have := c.tpos;positivity)
  apply c.safe (C:=one15) zero_lt_one zero_lt_one _ he ha
  intro i hi
  by_cases hm : 2≤(locks15 s h B T).card
  · have hgt := c.multiple hr hbig hT hm he
    exact (hgt.ne ha.symm).elim
  have hpos := Finset.card_pos.mpr (show (locks15 s h B T).Nonempty from ⟨i,hi⟩)
  obtain ⟨p,hp⟩:=Finset.card_eq_one.mp (by omega : (locks15 s h B T).card=1)
  obtain ⟨x,t,hx,v⟩:=c.extractCore hr hp he ha
  have hbound := v.bound ((Finset.card_le_card hx).trans hu)
  rw [hp,Finset.mem_singleton] at hi
  subst i
  have hL := (memLocks15.mp (show p∈locks15 s h B T by simp [hp])).2
  have hle : h p≤R := hbound.trans ((Nat.le_add_left _ _).trans hR)
  have hb := c.b
  exact (hL.2.not_ge ((Nat.pow_le_pow_left hL.1 _).trans
    ((Nat.pow_le_pow_right (by omega) hle).trans hT.ge))).elim

theorem Valid15.blocks {s h r} (v : Valid15 s h)
    (hr : 3≤s.card) (hu : s.card≤r) (ha : join15 one15 s (full15 h)=2) :
    ∀ i ∈ s, i^(h i) ≤ blockCap15 r := by
  obtain ⟨A,B,_,hx,hb,c,_,_⟩:=buildScale15 v hu (outer_ge15 r) 1 1
  have hcl := c.clean hr hu le_rfl rfl ha
  have hb' := finishScale15 v hx hb hcl
  exact fun i hi => (hcl i hi).trans hb'

def height15 (n p : ℕ) := n.factorization p + 1

theorem heights_valid15 (n : ℕ) : Valid15 n.primeFactors (height15 n) :=
  fun _ hp => ⟨(Nat.mem_primeFactors.mp hp).1, Nat.succ_le_succ (support_pos hp)⟩

theorem primeProduct15 {n : ℕ} (hn : 0<n) :
    (∏ p ∈ n.primeFactors, p^(n.factorization p))=n := by
  exact Nat.prod_factorization_pow_eq_self hn.ne'

theorem eq_to_normal15 {n : ℕ} (hn : 0<n) (ha : a n = (σ 1 n : ℤ)) :
    join15 one15 n.primeFactors (full15 (height15 n))=2 := by
  let s:=n.primeFactors
  let w:=full15 (height15 n)
  have hD : dd15 s w=n.divisors.card*n := by
    simp only [dd15,w,full15,height15,exact15,Nat.add_sub_cancel]
    rw [Finset.prod_mul_distrib,primeProduct15 hn,Nat.card_divisors hn.ne']
  have hF : ff15 s w * (dd15 s w:ℚ) = (F n:ℚ) := by
    rw [(blocks14 hn).1,SupportProd,Int.cast_prod,ff15,dd15,Nat.cast_prod,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => (expr15 (Nat.mem_primeFactors.mp hp).1).1)
  have hS : ss15 s w * (dd15 s w:ℚ) = (S n:ℚ) := by
    rw [(blocks14 hn).2,SupportProd,Int.cast_prod,ss15,dd15,Nat.cast_prod,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => (expr15 (Nat.mem_primeFactors.mp hp).1).2)
  have he : D n=0 := sub_eq_zero.mpr ha
  rw [D_eq hn] at he
  have hp : (F n:ℚ)+(S n:ℚ)=2*(P n:ℚ) := by
    exact_mod_cast (show F n+S n=2*P n by omega)
  have had := (prodInt15 (s:=s) (w:=w)
    (fun i hi => exactInt15 ((heights_valid15 n) i hi).1 ((heights_valid15 n) i hi).2)).1
  apply mul_right_cancel₀ (by positivity : (dd15 s w:ℚ)≠0)
  change (1*ff15 s w+1*ss15 s w)*dd15 s w=2*dd15 s w
  rw [one_mul,one_mul,add_mul,hF,hS,hp,hD,P]
  push_cast
  ring
#print axioms outer_ge15
#print axioms Cut15.clean
#print axioms Valid15.blocks
#print axioms heights_valid15
#print axioms primeProduct15
#print axioms eq_to_normal15
end OeisA245212
