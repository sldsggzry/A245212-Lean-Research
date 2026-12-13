import A245212Clocks20
import A245212R21Pair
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


theorem local_step21 {p e:ℕ} (hp:p.Prime) (he:1≤e) :
    2*F (p^(e+1))≤(2+3*(p:ℤ))*F (p^e) := by
  have hh:=P_le_F (Nat.pow_pos hp.pos (n:=e))
  rw [P_pp hp] at hh
  rw [F_step hp,P_pp hp,pow_succ]
  push_cast
  have hp0:0<(p:ℤ):=Int.natCast_pos.mpr hp.pos
  linarith only [mul_le_mul_of_nonneg_left hh hp0.le,mul_le_mul_of_nonneg_left
    (show (1:ℤ)≤e by exact_mod_cast he) (show 0≤(p:ℤ)^e*p by positivity)]

theorem local_five21 {p e:ℕ} (hp:p.Prime) (h5:5≤p) :
    F (p^e)^2 ≤ (p:ℤ)^(3*e) := by
  have h5' : (5:ℤ)≤p:=by exact_mod_cast h5
  have h0:0≤(p:ℤ)-5:=by omega
  induction e with
  | zero => simp [F,P]
  | succ e ih =>
    by_cases h1:e=0
    · subst e
      rw [pponeF17 hp]
      norm_num
      linarith only [h0,sq_nonneg ((p:ℤ)-5),show 0≤((p:ℤ)-5)^3 by positivity]
    have h2 : (2+3*(p:ℤ))^2≤4*(p:ℤ)^3:=by
      linarith only [h0,sq_nonneg ((p:ℤ)-5),show 0≤((p:ℤ)-5)^3 by positivity]
    have hs:=pow_le_pow_left₀
      (show 0≤2*F (p^(e+1)) by have:=f5_pos (Nat.pow_pos hp.pos (n:=e+1));positivity)
      (local_step21 hp (by omega:1≤e)) 2
    have ht:=mul_le_mul_of_nonneg_right h2 (sq_nonneg (F (p^e)))
    have hu:=mul_le_mul_of_nonneg_left ih (show 0≤4*(p:ℤ)^3 by positivity)
    rw [Nat.mul_succ,pow_add _ (3*e)]
    linarith only [hs,ht,hu]

theorem local_three21 (e:ℕ) : 27*F (3^e)^2 ≤ 49*(3:ℤ)^(3*e) := by
  induction e with
  | zero => norm_num [F,P]
  | succ e ih =>
    by_cases h1:e≤1
    · rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
      · rw [ep3_1.2];norm_num
      · rw [ep3_2.2];norm_num
    have hh:=P_le_F (Nat.pow_pos ep3.pos (n:=e))
    rw [P_pp ep3] at hh
    have hl : F (3^(e+1))≤5*F (3^e):=by
      rw [F_step ep3,P_pp ep3,pow_succ]
      push_cast at hh ⊢
      linarith only [hh,mul_le_mul_of_nonneg_left (show (2:ℤ)≤e by omega)
        (show 0≤(3:ℤ)^e by positivity)]
    have hv:=pow_le_pow_left₀ (f5_pos (Nat.pow_pos ep3.pos)).le hl 2
    rw [Nat.mul_succ,pow_add _ (3*e)]
    linarith only [ih,hv,sq_nonneg (F (3^e))]

theorem local_two21 (e:ℕ) : 512*F (2^e)^2 ≤ 2401*(2:ℤ)^(3*e) := by
  induction e with
  | zero => norm_num [F,P]
  | succ e ih =>
    by_cases h1:e≤2
    · rw [F_two]
      rcases (show e=0 ∨ e=1 ∨ e=2 by omega) with rfl|rfl|rfl <;> norm_num
    have hl : 3*F (2^(e+1)) ≤ 8*F (2^e):=by
      rw [F_two,F_two,pow_succ 2 (e+1)]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left (show (3:ℤ)≤e by omega)
        (show 0≤(2:ℤ)^(e+1) by positivity)]
    have hv:=pow_le_pow_left₀ (mul_nonneg (by norm_num) (f5_pos (Nat.pow_pos Nat.prime_two.pos)).le) hl 2
    rw [Nat.mul_succ,pow_add _ (3*e)]
    linarith only [ih,hv,sq_nonneg (F (2^e))]

#print axioms local_step21
#print axioms local_five21
#print axioms local_three21
#print axioms local_two21
end OeisA245212
