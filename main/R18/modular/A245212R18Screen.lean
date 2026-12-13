import A245212Integer17
import A245212R18Four
import A245212R18Slope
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

/-- The full contribution is an integer after dividing only by the odd part. -/
structure Covered18 (k m z : ℕ) extends Hit18 k m where
  value : (M18 k:ℤ)*S m=(z:ℤ)*m

theorem Hit18.covered {k m : ℕ} (h : Hit18 k m) (h0 : ¬External18 k m) :
    ∃ z, Covered18 k m z := by
  obtain ⟨z,hz⟩:=not_not.mp (mt h.external_iff.mpr h0)
  have he : S (2^k*m)=(z:ℤ)*m:=by rw [S,hz,Nat.cast_mul,mul_comm]
  rw [S_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _),S_two,←M18.raw] at he
  exact ⟨z,h,he⟩

theorem Covered18.fullEq {k m z : ℕ} (h : Covered18 k m z) :
    S (2^k*m)=(z:ℤ)*m := by
  rw [S_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _),S_two,←M18.raw,h.value]

theorem Covered18.val {k m z : ℕ} (h : Covered18 k m z) :
    i17 m=(z:ℚ)/M18 k := by
  have hp : (0:ℚ)<M18 k:=by exact_mod_cast M18.pos k
  have hs : (M18 k:ℚ)*S m=(z:ℚ)*m:=by exact_mod_cast h.value
  rw [i17,div_eq_div_iff (by have:=h.toHit18.pos;positivity) hp.ne',mul_comm];exact hs

theorem Covered18.low {k m z : ℕ} (h : Covered18 k m z) : M18 k < z := by
  have hh:=strict_i17 h.big
  rw [h.val,one_lt_div (by exact_mod_cast M18.pos k)] at hh
  exact_mod_cast hh

theorem Covered18.high {k m z : ℕ} (h : Covered18 k m z) :
    (z:ℚ)/M18 k < (2/f17 (2^k))^2 := by
  rw [←h.val];exact h.toHit18.im le_rfl

theorem Covered18.notfull {k m z : ℕ} (h : Covered18 k m z) : ¬2^k∣z := by
  intro hd
  have hb:=h.big
  have hn : 1<2^k*m:=hb.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  apply nonintegral17 hn h.eq
  have hh : (↑(2^k*m:ℕ):ℤ)∣S (2^k*m):=by
    rw [h.fullEq,Nat.cast_mul]
    exact mul_dvd_mul (by exact_mod_cast hd) (dvd_refl _)
  exact_mod_cast hh

theorem Covered18.oddS {k m z : ℕ} (h : Covered18 k m z) (hz : ¬2∣z) : ¬(2:ℤ)∣S m := by
  intro hd
  have hh := dvd_mul_of_dvd_right hd (M18 k:ℤ)
  rw [h.value] at hh
  have hx:=(Nat.prime_two.dvd_mul.mp (by exact_mod_cast hh : 2∣z*m)).resolve_left hz
  have ho:=Nat.odd_iff.mp h.odd
  omega

theorem Covered18.oddmod {k m z : ℕ} (h : Covered18 k m z) (hz : ¬2∣z) :
    (4:ℤ)∣(z:ℤ)-(M18 k:ℤ) := by
  have hs:=h.oddS hz
  obtain ⟨a,b,_⟩:=four_global18 h.odd hs (h.toHit18.twin hs)
  have hc:=dvd_sub (dvd_mul_of_dvd_left a (M18 k:ℤ)) (dvd_mul_of_dvd_left b (z:ℤ))
  have he:=h.value
  rw [show (S m-1)*(M18 k:ℤ)-((m:ℤ)-1)*z=(z:ℤ)-M18 k by linarith only [he]] at hc
  exact hc

theorem Hit18.strict {k m p : ℕ} (h : Hit18 k m) (hp : p.Prime) (hd : p∣m) :
    i17 (p^1)< i17 m := by
  obtain ⟨e,b,hx⟩:=split17 h.pos hp
  have he:=hx.powpos hd
  have hb : 1<b:=by
    by_contra! h0
    have hg:=hx.pos
    have hh:=h.eq
    rw [hx.eq,show b=1 by omega,mul_one] at hh
    exact exclude_one_odd_prime k hp (h.odd.of_dvd_nat hd) he hh
  rw [hx.i]
  exact (i17_mono hp he).trans_lt (lt_mul_of_one_lt_right (i17_pos (Nat.pow_pos hp.pos)) (strict_i17 hb))

theorem Hit18.lowerD {k m : ℕ} (h : Hit18 k m) (hs : ¬(2:ℤ)∣S m) :
    998/1000 ≤ d17 m := by
  have hf:=h.twin hs
  obtain ⟨a,t,ht⟩:=split17 h.pos ep3
  have he : a=0 ∨ 4≤a:=by
    rcases Nat.eq_zero_or_pos a with h0|ha
    · exact Or.inl h0
    exact Or.inr (regular_one17 ep3 (by decide) ha
      (fun h1 => hs (h1.trans ht.left.sd)) (fun h1 => hf (h1.trans ht.left.fd)))
  have hu:=slope18 (h.odd.of_dvd_nat ht.right.dvd) ht.clear
    (fun h1=>hs (h1.trans ht.right.sd)) (fun h1=>hf (h1.trans ht.right.fd))
  have hl : 1≤d17 t:=by
    rw [d17,r17,one_le_div (pow_pos (i17_pos ht.pos) _)]
    rw [r17,le_div_iff₀ (pow_pos (i17_pos ht.pos) _)] at hu
    have hx : i17 t ≤ lift18 (i17 t):=by unfold lift18;linarith only [i17_one ht.pos]
    linarith only [hu,mul_le_mul_of_nonneg_right hx (sq_nonneg (i17 t))]
  rw [ht.d]
  simpa using mul_le_mul (gain3_low17 he) hl (by norm_num) (r17_pos 4 3 (Nat.pow_pos ep3.pos)).le
#print axioms Hit18.covered
#print axioms Covered18.fullEq
#print axioms Covered18.val
#print axioms Covered18.low
#print axioms Covered18.high
#print axioms Covered18.notfull
#print axioms Covered18.oddS
#print axioms Covered18.oddmod
#print axioms Hit18.strict
#print axioms Hit18.lowerD
end OeisA245212
