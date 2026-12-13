import A245212Denominator18
import A245212R19Dual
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

def Plus19 (x : ℕ) : Prop := ∃ p e, Nat.Prime p ∧ 0<e ∧ Part17 x (p^e) ∧
  p%3=1 ∧ e%3=1 ∧ (3:ℤ)∣F (p^e)

def Minus19 (x : ℕ) : Prop := ∃ p e, Nat.Prime p ∧ 0<e ∧ Part17 x (p^e) ∧
  p%3=2 ∧ e%6=4 ∧ (3:ℤ)∣F (p^e)

theorem incompatible19 {x : ℕ} (h3 : ¬3∣x) (hs : ¬(3:ℤ)∣S x)
    (ht : ¬(3:ℤ)∣P x) (ha : ¬S x ≡ (x:ℤ) [ZMOD 3]) (hb : ¬S x ≡ P x [ZMOD 3]) :
    Plus19 x ∧ Minus19 x ∧ (9:ℤ)∣F x := by
  have hx:=Nat.pos_of_ne_zero (by intro h;exact h3 (by rw [h];simp) : x≠0)
  obtain ⟨p,e,hp,he,hpe,hu⟩:=witness19 (fun i=>(i:ℤ)) (by simp) (fun _=>Nat.cast_mul _ _) hx ha
  obtain ⟨q,f,hq,hf,hqf,hv⟩:=witness19 P (by simp [P]) (fun h=>P_mul h) hx hb
  obtain ⟨hp3,he3,hpf⟩:=faultA19 hp (fun h=>h3 (h.trans (hpe.pd he)))
    (fun h=>hs (h.trans hpe.sd)) hu
  have hd : P (q^f)∣P x:=by
    obtain ⟨y,hy,he⟩:=hqf
    rw [he,P_mul hy];exact dvd_mul_right _ _
  obtain ⟨hq3,hf3,hqff⟩:=faultB19 hq (fun h=>h3 (h.trans (hqf.pd hf)))
    (fun h=>hs (h.trans hqf.sd)) (fun h=>ht (h.trans hd)) hv
  refine ⟨⟨p,e,hp,he,hpe,hp3,he3,hpf⟩,⟨q,f,hq,hf,hqf,hq3,hf3,hqff⟩,?_⟩
  obtain ⟨t,hc,hxt⟩:=hpe
  have hh:=hqf.remove19 (Nat.pow_pos hq.pos)
    (((Nat.coprime_primes hq hp).mpr (by omega)).pow_left f |>.pow_right e) hxt
  rw [hxt,F_mul hc]
  exact mul_dvd_mul hpf (hqff.trans hh.fd)

/-- Remove the forced block of weight seven. -/
structure Tail19 (x : ℕ) extends Six19 (7*x) where
  poss : 0<x
  cop : Nat.Coprime 7 x

theorem Six19.tail {m : ℕ} (h : Six19 m) : ∃ x, m=7*x ∧ Tail19 x := by
  obtain ⟨t,hc,hm⟩:=h.hasSeven
  rw [pow_one] at hm hc
  have h0:=h.toHit18.pos
  exact ⟨t,hm,hm ▸ h,by omega,hc⟩

theorem Tail19.h3 {x : ℕ} (h : Tail19 x) : ¬3∣x:=fun hd=>h.toSix19.no3 (dvd_mul_of_dvd_right hd _)

theorem Tail19.sx {x : ℕ} (h : Tail19 x) : 127*S x=140*(x:ℤ) := by
  have hh:=h.sm
  rw [S_mul h.cop,show S 7=8 from ep7_1.1] at hh
  push_cast at hh;linarith only [hh]

theorem Tail19.fx {x : ℕ} (h : Tail19 x) :
    769*15*F x=7*(1792*P x-160*(x:ℤ)) := by
  have hh:=h.toSix19.formula
  rw [F_mul h.cop,show F 7=15 from ep7_1.2,h.cop.card_divisors_mul] at hh
  have ht : (7:ℕ).divisors.card=2:=by
    conv => lhs;arg 1;arg 1;rw [←pow_one 7]
    rw [Nat.divisors_prime_pow ep7,Finset.card_map,Finset.card_range]
  rw [ht] at hh
  unfold P;push_cast at hh;linarith only [hh]

theorem Tail19.div9 {x : ℕ} (h : Tail19 x) :
    Plus19 x ∧ Minus19 x ∧ (9:ℤ)∣F x := by
  have hn:=h.h3
  have hs:=h.sx
  have hf:=h.fx
  have ha : (3:ℤ)∣S x+x:=⟨47*x-42*S x,by linarith only [hs]⟩
  have hb : (3:ℤ)∣P x-x:=⟨3845*F x-4181*P x+373*x,by linarith only [hf]⟩
  clear hs hf
  apply incompatible19 hn
  · omega
  · omega
  · unfold Int.ModEq;omega
  · unfold Int.ModEq;omega

theorem Six19.div27 {m : ℕ} (h : Six19 m) : (27:ℤ)∣F m := by
  obtain ⟨x,rfl,hx⟩:=h.tail
  rw [F_mul hx.cop,show F 7=15 from ep7_1.2]
  exact mul_dvd_mul (by decide : (3:ℤ)∣15) hx.div9.2.2

theorem stripN19 {s m : ℕ} (h : s.Coprime m) {x:ℤ} (hd : (s:ℤ)∣x*m) : (s:ℤ)∣x := by
  have hh:=Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hh
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (h.dvd_of_dvd_mul_right hh))

theorem Six19.three27 {m : ℕ} (h : Six19 m) : m.divisors.card%27=5 := by
  have hh:=dvd_mul_of_dvd_right h.div27 769
  rw [h.formula] at hh
  have hc:= (ep3.coprime_iff_not_dvd.mpr h.no3).pow_left 3
  have h0 : (27:ℤ)∣((896*(m.divisors.card:ℤ)-160):ℤ) := stripN19 hc hh
  obtain ⟨r,hr⟩:=h0
  have ht : (27:ℤ)∣(m.divisors.card:ℤ)-5:=
    ⟨11*r-365*m.divisors.card+65,by linarith only [hr]⟩
  clear hh hr
  omega
#print axioms incompatible19
#print axioms Six19.tail
#print axioms Tail19.h3
#print axioms Tail19.sx
#print axioms Tail19.fx
#print axioms Tail19.div9
#print axioms Six19.div27
#print axioms stripN19
#print axioms Six19.three27
end OeisA245212
