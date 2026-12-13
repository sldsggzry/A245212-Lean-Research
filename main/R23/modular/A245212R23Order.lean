import A245212Radical22
import A245212R23Divisor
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


variable {p H t x:ℕ}

theorem Resonance23.values (v:Resonance23 p H t x) :
    0<a x ∧ (t:ℤ)*a x<S x ∧ S x<4*(x:ℤ) ∧ (p:ℤ)≤S x ∧ (H:ℤ)<2*S x := by
  obtain ⟨w,d,hw,hd,hwe,_,he,_,_,hb⟩:=v.algebra
  have hu:a x=u23 x:=by rw [all_divisors v.xpos,mul_assoc];rfl
  have hp:=v.tp;have ht:=v.far
  have h0:2≤b22 p:=by unfold b22;omega
  have h1:b22 p≤(w:ℤ)*b22 p:=le_mul_of_one_le_left v.bp.le (by omega)
  have h2:(w:ℤ)*b22 p≤(w:ℤ)*b22 p*d:=
    le_mul_of_one_le_right (by omega) (by omega)
  have h3:=mul_pos (show 0<(w:ℤ)*b22 p-1 by omega) (Int.natCast_pos.mpr hd)
  have hf:F x<2*P x:=sub_pos.mp v.U.1
  have hs:S x<4*(x:ℤ):=by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (P x))
    have h4:=pow_lt_pow_left₀ hf (f5_pos v.xpos).le (by decide:2≠0)
    have h5:=mul_lt_mul_of_pos_left h4 (Int.natCast_pos.mpr v.xpos)
    linarith only [h5,abundancy_square5 v.xpos]
  have h4:1≤b22 p:=by omega
  have h5:=le_mul_of_one_le_right (Int.natCast_nonneg w) h4
  rw [hu,hwe,Nat.cast_mul]
  refine ⟨v.U.1,by linarith only [he,h3],hs,?_,?_⟩
  · unfold b22 at *;omega
  · unfold b22 at *;linarith only [h5,h2,hb]

theorem Resonance23.low (v:Resonance23 p H t x) : a x<S x ∧ 1<x := by
  have h:=v.values
  have h1:=le_mul_of_one_le_left h.1.le (show 1≤(t:ℤ) by have:=v.far;omega)
  have h2:=h1.trans_lt h.2.1
  refine ⟨h2,?_⟩
  by_contra! hx
  have hx1:x=1:=by have:=v.xpos;omega
  rw [hx1] at h2
  exact h2.ne (power_of_two 0)

theorem Resonance23.support (v:Resonance23 p H t x) : 2≤x.primeFactors.card := by
  by_contra! hn
  obtain ⟨q,b,hq,hx⟩:=one_block6 v.low.2 (by omega)
  have hh:=v.low.1
  rw [hx] at hh
  by_cases h:q=2
  · subst q;exact hh.ne (power_of_two (b+1))
  exact hh.not_ge (odd_prime_power_strict hq (hq.odd_of_ne_two h) (Nat.succ_pos b)).le

theorem Resonance23.abundant (v:Resonance23 p H t x) : 2*(x:ℤ)<S x := by
  have hc:2≤2^(x.primeFactors.card-1):=(show 2^1≤2^(x.primeFactors.card-1) by
    exact Nat.pow_le_pow_right (by decide) (by have:=v.support;omega))
  have ht:2^(x.primeFactors.card-1)≤x.divisors.card:=
    (Nat.pow_le_pow_right (by decide:0<2) (Nat.sub_le _ 1)).trans (tau_floor6 v.xpos)
  have hd:D x<0:=sub_neg.mpr v.low.1
  have hw:=support_cut6 v.low.2 v.support
  dsimp only at hw
  by_contra! hn
  have h1:=mul_nonneg (show 0≤(x.divisors.card:ℤ)-↑(2^(x.primeFactors.card-1):ℕ)+1 by omega)
    (sub_nonneg.mpr hn)
  have h2:=mul_nonneg (show 0≤(↑(2^(x.primeFactors.card-1):ℕ):ℤ)-2 by omega) (Int.natCast_nonneg x)
  push_cast at h1 h2
  linarith only [h1,h2,hw,hd]

#print axioms Resonance23.values
#print axioms Resonance23.low
#print axioms Resonance23.support
#print axioms Resonance23.abundant
end OeisA245212
