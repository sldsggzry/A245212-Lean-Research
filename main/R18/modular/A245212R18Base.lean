import A245212Integer17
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

/-- A hypothetical non-dyadic solution, expressed on its actual odd part. -/
structure Hit18 (k m : ℕ) : Prop where
  odd : Odd m
  big : 1<m
  eq : a (2^k*m)=(σ 1 (2^k*m):ℤ)

theorem Hit18.pos {k m : ℕ} (h : Hit18 k m) : 0<m := by have := h.big;omega

theorem Hit18.full {k m : ℕ} (h : Hit18 k m) : 0<2^k*m :=
  Nat.mul_pos (by positivity) h.pos

theorem Hit18.fm {k m : ℕ} (h : Hit18 k m) : f17 (2^k)*f17 m<2 := by
  have ht:=f17_solution h.full h.eq
  rw [f17_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _)] at ht
  exact ht

theorem Hit18.im {k m : ℕ} (h : Hit18 k m) {r : ℕ} (hr : r≤k) :
    i17 m < (2/f17 (2^r))^2 := by
  have ht := (mul_le_mul_of_nonneg_right (f17_mono Nat.prime_two hr) (f17_pos h.pos).le).trans_lt h.fm
  have hz:=z17_min h.pos
  rw [z17,r17,one_le_div (pow_pos (i17_pos h.pos) _),pow_one] at hz
  rw [mul_comm] at ht
  exact hz.trans_lt (pow_lt_pow_left₀
    ((lt_div_iff₀ (f17_pos (by positivity))).mpr ht) (f17_pos h.pos).le (by decide))

theorem Hit18.small {k m : ℕ} (h : Hit18 k m) (hk : 2≤k) : i17 m<2 := by
  refine (h.im hk).trans_le ?_
  rw [f17_pp Nat.prime_two,F_two];norm_num

/-- Even after removing *all* twos, the odd part cannot be multiperfect. -/
theorem Hit18.missS {k m : ℕ} (h : Hit18 k m) : ¬m∣σ 1 m := by
  rcases Nat.eq_zero_or_pos k with h0|hk
  · subst k;exact nonintegral17 h.big (by simpa using h.eq)
  rintro ⟨z,hz⟩
  have hs : i17 m=(z:ℚ) := by
    rw [i17,S,hz,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    have := h.pos;field_simp
  have hl : 1<z := by exact_mod_cast ((strict_i17 h.big).trans_eq hs)
  rcases eq_or_lt_of_le (show 1≤k by omega) with ht|ht
  · subst k
    have hh:=h.im (le_refl 1)
    rw [hs,f17_pp Nat.prime_two,F_two] at hh
    have hl' : (z:ℚ)<3 := hh.trans_le (by norm_num)
    have hl2 : z<3 := by exact_mod_cast hl'
    have hsz : S m=(m:ℤ)*2 := by rw [S,hz,show z=2 by omega];push_cast;rfl
    apply no_triperfect17 h.full h.eq
    rw [S_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _),S_two,hsz]
    push_cast;ring
  · have := h.small ht
    rw [hs] at this
    have : z<2 := by exact_mod_cast this
    omega

theorem conjecture_odd_multiplicative18 (k : ℕ) {m : ℕ} (hm : Odd m)
    (hs : m∣σ 1 m) : a (2^k*m)=(σ 1 (2^k*m):ℤ) ↔ ∃ t : ℕ, 2^k*m=2^t := by
  refine ⟨fun ha => ?_,sufficiency⟩
  have he : m=1 := by
    by_contra! h
    have hh:=Nat.odd_iff.mp hm
    exact Hit18.missS (k:=k) ⟨hm,by omega,ha⟩ hs
  exact ⟨k,by rw [he,mul_one]⟩
#print axioms Hit18.pos
#print axioms Hit18.full
#print axioms Hit18.fm
#print axioms Hit18.im
#print axioms Hit18.small
#print axioms Hit18.missS
#print axioms conjecture_odd_multiplicative18
end OeisA245212
