import A245212Round7
import A245212R17Basic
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

structure Eq17 (k m : ℕ) : Prop where
  odd : Odd m
  solve : a (2^k*m)=(σ 1 (2^k*m):ℤ)
  triple : S (2^k*m) = 3*((2^k*m:ℕ):ℤ)

theorem Eq17.pos {k m : ℕ} (h : Eq17 k m) : 0<m := by
  have h':=Nat.odd_iff.mp h.odd;omega

theorem Eq17.sm {k m : ℕ} (h : Eq17 k m) :
    (2^(k+1)-1)*S m = 3*2^k*(m:ℤ) := by
  have hx:=h.triple
  rw [S_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _),S_two] at hx
  push_cast at hx
  linarith only [hx]

theorem Eq17.fm {k m : ℕ} (h : Eq17 k m) :
    (((k:ℤ)+1)*2^(k+1)-(2^(k+1)-1))*F m =
      2^k*(m:ℤ)*(2*((k:ℤ)+1)*m.divisors.card-3) := by
  have hx : D (2^k*m)=0:=sub_eq_zero.mpr h.solve
  have hc:=(Nat.coprime_two_left.mpr h.odd).pow_left k
  rw [D_eq (Nat.mul_pos (by positivity) h.pos),h.triple,P_mul hc,F_mul hc,P_pp Nat.prime_two,
    F_two,P] at hx
  push_cast at hx
  rw [pow_succ] at *
  linarith only [hx]

theorem Eq17.im {k m : ℕ} (h : Eq17 k m) :
    i17 m=3*2^k/(2^(k+1)-1) := by
  have hq : (2^(k+1)-1:ℚ)*S m=3*2^k*(m:ℚ) := by exact_mod_cast h.sm
  have hm:=h.pos
  have hp : (1:ℚ)<2^(k+1) := one_lt_pow₀ (by norm_num) (by omega)
  rw [i17,div_eq_div_iff (by positivity) (by linarith)]
  linarith only [hq]

theorem Eq17.ratio {k m : ℕ} (h : Eq17 k m) {u : ℕ} (hu : 0<u) (v : ℕ) :
    r17 u v m < (2/f17 (2^k))^u/(3*2^k/(2^(k+1)-1))^v := by
  have hh:=f17_solution (Nat.mul_pos (by positivity) h.pos) h.solve
  rw [f17_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _),mul_comm] at hh
  have hl:=(lt_div_iff₀ (f17_pos (Nat.pow_pos Nat.prime_two.pos (n:=k)))).mpr hh
  rw [r17,←h.im]
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hl (f17_pos h.pos).le hu.ne') (pow_pos (i17_pos h.pos) _)

theorem Eq17.r0 {m : ℕ} (h : Eq17 0 m) : d17 m < 16/27 := by
  have hh:=h.ratio (by decide : 0<4) 3
  rw [f17_pp Nat.prime_two,F_two] at hh
  norm_num at hh
  exact hh

theorem Eq17.r1 {m : ℕ} (h : Eq17 1 m) : d17 m < 8192/10000 := by
  have hh:=h.ratio (by decide : 0<4) 3
  rw [f17_pp Nat.prime_two,F_two] at hh
  refine hh.trans_le ?_
  norm_num

theorem Eq17.g1 {m : ℕ} (h : Eq17 1 m) : g17 m < 5243/10000 := by
  have hh:=h.ratio (by decide : 0<6) 5
  rw [f17_pp Nat.prime_two,F_two] at hh
  refine hh.trans_le ?_
  norm_num

theorem Eq17.r2 {m : ℕ} (h : Eq17 2 m) : d17 m < 7885/10000 := by
  have hh:=h.ratio (by decide : 0<4) 3
  rw [f17_pp Nat.prime_two,F_two] at hh
  refine hh.trans_le ?_
  norm_num

theorem Eq17.z3 {m : ℕ} (h : Eq17 3 m) : z17 m < 10663/10000 := by
  have hh:=h.ratio (by decide : 0<2) 1
  rw [f17_pp Nat.prime_two,F_two] at hh
  refine hh.trans_le ?_
  norm_num

theorem Eq17.kmax {k m : ℕ} (h : Eq17 k m) : k<4 := by
  by_contra! hh
  rcases eq_or_lt_of_le hh with he|he
  · subst k
    have h4:=h.ratio (by decide : 0<2) 1
    rw [f17_pp Nat.prime_two,F_two] at h4
    exact (z17_min h.pos).not_gt (h4.trans_le (by norm_num))
  have hf : 5/3 ≤ f17 (2^k) := by
    apply le_trans _ (f17_mono Nat.prime_two (show 5≤k by omega))
    rw [f17_pp Nat.prime_two,F_two];norm_num
  have h2 : (1:ℚ)<2^(k+1) := one_lt_pow₀ (by norm_num) (by omega)
  have hi : 3/2 ≤ i17 m := by
    rw [h.im,le_div_iff₀ (by linarith),pow_succ]
    linarith
  have hs:=f17_solution (Nat.mul_pos (by positivity) h.pos) h.solve
  have hm:=f17_pos h.pos
  rw [f17_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _)] at hs
  have hf': f17 m<6/5 := by linarith only [hs,mul_le_mul_of_nonneg_right hf hm.le]
  have hz:=z17_min h.pos
  rw [z17,r17,one_le_div (pow_pos (i17_pos h.pos) _),pow_one] at hz
  have hl := pow_lt_pow_left₀ hf' hm.le (by decide : 2≠0)
  linarith only [hi,hz,hl]
#print axioms Eq17.pos
#print axioms Eq17.sm
#print axioms Eq17.fm
#print axioms Eq17.im
#print axioms Eq17.ratio
#print axioms Eq17.r0
#print axioms Eq17.r1
#print axioms Eq17.g1
#print axioms Eq17.r2
#print axioms Eq17.z3
#print axioms Eq17.kmax
end OeisA245212
