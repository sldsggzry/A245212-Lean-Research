import A245212R14All
import A245212R15Local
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

def ff15 (s : Finset ℕ) (w : ℕ → W15) := ∏ i ∈ s, (w i).f
def ss15 (s : Finset ℕ) (w : ℕ → W15) := ∏ i ∈ s, (w i).s
def dd15 (s : Finset ℕ) (w : ℕ → W15) := ∏ i ∈ s, (w i).d
def join15 (C : W15) (s : Finset ℕ) (w : ℕ → W15) := C.f * ff15 s w + C.s * ss15 s w
def one15 : W15 := ⟨1,1,1⟩
def admiss15 (B : ℕ) (C : W15) :=
  0≤C.f ∧ C.f≤2 ∧ 0≤C.s ∧ C.s≤2 ∧ num15 C ∧ C.d≤B^4

theorem oneAdmiss15 {B : ℕ} (h : 2≤B) : admiss15 B one15 := by
  have ht : 1≤B^4 := Nat.pow_pos (by omega)
  norm_num [admiss15,one15,num15,ht]
  exact ⟨1, by norm_num⟩

theorem prodInt15 {s : Finset ℕ} {w : ℕ → W15} (h : ∀ p ∈ s, num15 (w p)) :
    0<dd15 s w ∧ ∃ a b : ℕ, ff15 s w * dd15 s w=a ∧ ss15 s w * dd15 s w=b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [dd15],1,1,by simp [ff15,dd15],by simp [ss15,dd15]⟩
  | @insert p s hp ih =>
    obtain ⟨hd,a,b,ha,hb⟩:=h p (Finset.mem_insert_self _ _)
    obtain ⟨hd',u,v,hu,hv⟩:=ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [ff15,ss15,dd15,Finset.prod_insert hp] at *
    refine ⟨Nat.mul_pos hd hd',a*u,b*v,?_,?_⟩
    · rw [Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm,ha,hu]
    · rw [Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm,hb,hv]

theorem joinInt15 {s : Finset ℕ} {w : ℕ → W15} {C : W15}
    (hc : num15 C) (h : ∀ p ∈ s, num15 (w p)) :
    ∃ k : ℕ, join15 C s w * ((C.d * dd15 s w:ℕ):ℚ) = k := by
  obtain ⟨_,a,b,ha,hb⟩:=hc
  obtain ⟨_,u,v,hu,hv⟩:=prodInt15 h
  refine ⟨a*u+b*v,?_⟩
  rw [join15,Nat.cast_mul,add_mul,mul_mul_mul_comm C.f,mul_mul_mul_comm C.s,ha,hb,hu,hv]
  push_cast
  rfl

theorem closeProd15 {s : Finset ℕ} {f g : ℕ → ℚ} {T : ℕ} (ht : 0<T)
    (h : ∀ p ∈ s, 0≤f p ∧ f p≤2 ∧ 0≤g p ∧ g p≤2 ∧ |f p-g p|≤1/(T:ℚ)) :
    |(∏ p ∈ s, f p)-(∏ p ∈ s, g p)| ≤ 8^(s.card+1)/(T:ℚ) := by
  have ht0 : (0:ℚ)<T := by exact_mod_cast ht
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,sub_self,abs_zero]
    positivity
  | @insert p s hp ih =>
    obtain ⟨hf,hf',_,_,he⟩:=h p (Finset.mem_insert_self _ _)
    have hh := fun i (hi : i∈s) => h i (Finset.mem_insert_of_mem hi)
    have hprod : (∏ i ∈ s, g i)≤(8:ℚ)^s.card := by
      apply (Finset.prod_le_prod (g:=fun _ => 8) (fun i hi => (hh i hi).2.2.1)
        (fun i hi => le_trans (hh i hi).2.2.2.1 (by norm_num))).trans
      rw [Finset.prod_const]
    have hg := Finset.prod_nonneg (s:=s) (f:=g) (fun i hi => (hh i hi).2.2.1)
    rw [Finset.prod_insert hp,Finset.prod_insert hp,Finset.card_insert_of_notMem hp]
    refine (abs_sub_le _ (f p*(∏ i ∈ s, g i)) _).trans ?_
    rw [←mul_sub,←sub_mul,abs_mul,abs_mul,abs_of_nonneg hf,abs_of_nonneg hg]
    apply (add_le_add (mul_le_mul hf' (ih hh) (abs_nonneg _) (by norm_num))
      (mul_le_mul he hprod hg (by positivity))).trans
    field_simp
    rw [pow_succ,pow_succ,pow_succ]
    linarith [show (0:ℚ)≤8^s.card by positivity]

theorem Cut15.close {s h B T C} (c : Cut15 s h B T) (hc : admiss15 B C)
    (hm : |2-join15 C s (full15 h)|≤8^(s.card+1)/(T:ℚ)) :
    |2-join15 C s (app15 B T h)|≤8^(s.card+2)/(T:ℚ) := by
  have hf (p) (hp : p∈s) : tight15 (full15 h p) :=
    (exactBounds15 (c.val p hp).1.two_le (c.val p hp).2).1
  have hg (p) (hp : p∈s) := (c.basic hp).1
  have hF : |ff15 s (full15 h)-ff15 s (app15 B T h)|≤8^(s.card+1)/(T:ℚ) :=
    closeProd15 c.tpos (fun p hp => ⟨zero_le_one.trans (hf p hp).1,(hf p hp).2.1,
      zero_le_one.trans (hg p hp).1,(hg p hp).2.1,(c.near hp).1⟩)
  have hS : |ss15 s (full15 h)-ss15 s (app15 B T h)|≤8^(s.card+1)/(T:ℚ) :=
    closeProd15 c.tpos (fun p hp => ⟨(hf p hp).2.2.1.le,(hf p hp).2.2.2.trans (by norm_num),
      (hg p hp).2.2.1.le,(hg p hp).2.2.2.trans (by norm_num),(c.near hp).2⟩)
  apply (abs_sub_le _ (join15 C s (full15 h)) _).trans
  rw [join15,join15,add_sub_add_comm,←mul_sub,←mul_sub]
  apply (add_le_add hm (abs_add_le _ _)).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hc.1,abs_of_nonneg hc.2.2.1]
  apply (add_le_add le_rfl (add_le_add (mul_le_mul hc.2.1 hF (abs_nonneg _) (by norm_num))
    (mul_le_mul hc.2.2.2.1 hS (abs_nonneg _) (by norm_num)))).trans
  rw [pow_succ (8:ℚ) (s.card+1)]
  have ht := c.tpos
  field_simp
  linarith [show (0:ℚ)≤8^(s.card+1) by positivity]

theorem lattice15 {a : ℚ} {d k : ℕ} (hd : 0<d) (hk : a*d=k)
    (hh : |2-a| * (d:ℚ)<1) : a=2 := by
  rw [←abs_of_nonneg (by positivity : (0:ℚ)≤d),←abs_mul,
    sub_mul,hk,abs_lt] at hh
  have h₁ : 2*d<k+1 := by exact_mod_cast (show (2:ℚ)*d < k+1 by linarith)
  have h₂ : k<2*d+1 := by exact_mod_cast (show (k:ℚ) < 2*d+1 by linarith)
  apply mul_right_cancel₀ (by positivity : (d:ℚ)≠0)
  rw [hk]
  exact_mod_cast (by omega : k=2*d)

def step15 (r : ℕ) := 20*(r+2)

theorem Cut15.freeze {s h B T C R} (c : Cut15 s h B T) (hc : admiss15 B C)
    (hR : step15 s.card≤R) (hT : T=B^R)
    (hm : |2-join15 C s (full15 h)|≤8^(s.card+1)/(T:ℚ)) :
    join15 C s (app15 B T h)=2 := by
  let w:=app15 B T h
  have hw : ∀ p ∈ s, num15 (w p) := fun _ hp => (c.basic hp).2.2.1
  obtain ⟨k,hk⟩:=joinInt15 hc.2.2.2.2.1 hw
  have hd := Nat.mul_pos hc.2.2.2.2.1.1 (prodInt15 hw).1
  refine lattice15 hd hk ?_
  have hbound : C.d * dd15 s w ≤ B^(4+3*s.card) := by
    rw [pow_add,pow_mul]
    apply Nat.mul_le_mul hc.2.2.2.2.2
    apply (Finset.prod_le_prod (g:=fun _ => B^3) (fun _ _ => Nat.zero_le _)
      (fun i hi => (c.basic hi).2.2.2)).trans
    rw [Finset.prod_const]
  have hb := c.b
  have htop : 8^(s.card+2)*(C.d*dd15 s w)<T := by
    rw [hT]
    have hr : 3*(s.card+2)+(4+3*s.card)<R := by unfold step15 at hR;omega
    apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by omega : 1<B) hr)
    rw [pow_add B (3*(s.card+2)),pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by simpa using Nat.pow_le_pow_left hb 3) _) hbound
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (c.close hc hm) (by positivity))
  rw [div_mul_eq_mul_div]
  have hT' : (0:ℚ)<T := by exact_mod_cast c.tpos
  rw [div_lt_iff₀ hT',one_mul]
  exact_mod_cast htop
#print axioms oneAdmiss15
#print axioms prodInt15
#print axioms joinInt15
#print axioms closeProd15
#print axioms Cut15.close
#print axioms lattice15
#print axioms Cut15.freeze
end OeisA245212
