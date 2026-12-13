import A245212Denominator18
import A245212R19Core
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

theorem ef19 {m : ℕ} (hm : 0<m) : f17 m≤ i17 m := by
  have hd : F m≤(m.divisors.card:ℤ)*S m := by
    rw [F,S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hl:=Finset.card_le_card (Nat.divisors_subset_of_dvd hm.ne' (Nat.dvd_of_mem_divisors hi))
    rw [P,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (Int.natCast_nonneg _)
  have hh : (F m:ℚ)≤(m.divisors.card:ℚ)*S m:=by exact_mod_cast hd
  rw [f17,i17,div_le_div_iff₀ (by exact_mod_cast p5_pos hm) (by positivity),P]
  unfold S at hh ⊢
  push_cast at hh ⊢
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg m)]

theorem Six19.f8 {m : ℕ} (h : Six19 m) (ht : 8≤m.divisors.card) :
    876/769 ≤ f17 m := by
  have hv:=h.formula
  have hm:=h.toHit18.pos
  have hi : (876:ℤ)*P m≤769*F m:=by
    rw [hv,P]
    linarith only [mul_le_mul_of_nonneg_right (show (8:ℤ)≤m.divisors.card by exact_mod_cast ht)
      (Int.natCast_nonneg m)]
  rw [f17,div_le_div_iff₀ (by norm_num) (by exact_mod_cast p5_pos hm),mul_comm (F m:ℚ)]
  exact_mod_cast hi

theorem p13_19 : Nat.Prime 13:=by decide
theorem p127_19 : Nat.Prime 127:=by decide

theorem Six19.no13 {m : ℕ} (h : Six19 m) : ¬Part17 m (13^1) := by
  rintro ⟨x,hx,he⟩
  have hs:=h.sm
  have h0:=h.toHit18.pos
  have hx0 : 0<x:=by norm_num at he;omega
  rw [he,S_mul hx,pponeS17 p13_19] at hs
  norm_num at hs
  have hx7 : 7∣x:=by omega
  have hu:=h.has127
  have hx127 : 127∣x:=by norm_num at he;omega
  obtain ⟨b,t,hy⟩:=split17 hx0 ep7
  have hb:=hy.powpos hx7
  have ht127:=hy.from_prime p127_19 (by decide) hx127
  have hi:=h.ival
  rw [he,i17_mul hx,hy.i] at hi
  have hb1 : b=1:=by
    by_contra! hh
    have hu:=mul_le_mul (i17_mono ep7 (show 2≤b by omega))
      (pmin17 hy.pos p127_19 ht127) (i17_pos (Nat.pow_pos p127_19.pos)).le (i17_pos (Nat.pow_pos ep7.pos)).le
    rw [i17_pp,i17_pp,ep7_2.1,pponeS17 p127_19] at hu
    rw [i17_pp,pponeS17 p13_19] at hi
    norm_num at hu hi;linarith
  subst b
  have hτ : 8≤m.divisors.card:=by
    rw [he,hx.card_divisors_mul,hy.eq,(hy.cop.pow_left _).card_divisors_mul,
      Nat.divisors_prime_pow ep7,Nat.divisors_prime_pow p13_19,
      Finset.card_map,Finset.card_map,Finset.card_range]
    have ht : 2≤t.divisors.card:=
      (show 2≤(2:ℕ)^1 by decide).trans ((Nat.pow_le_pow_right (by decide) (Finset.card_pos.mpr
        ⟨127,Nat.mem_primeFactors.mpr ⟨p127_19,ht127,hy.pos.ne'⟩⟩)).trans (tau_floor6 hy.pos))
    omega
  have hf:=h.f8 hτ
  rw [he,f17_mul hx,hy.eq,f17_mul (hy.cop.pow_left _),f17_pp p13_19,f17_pp ep7,
    pponeF17 p13_19,ep7_1.2] at hf
  rw [i17_pp,i17_pp,pponeS17 p13_19,ep7_1.1] at hi
  norm_num at hf hi;linarith only [hf,hi,ef19 hy.pos]
#print axioms ef19
#print axioms Six19.f8
#print axioms p13_19
#print axioms p127_19
#print axioms Six19.no13
end OeisA245212
