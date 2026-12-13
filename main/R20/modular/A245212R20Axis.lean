import A245212Supply19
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

/-- Coefficient of the prime-direction correction term; independent of the exponent. -/
def axisC20 (p b : ℕ) : ℤ := F b - ((p:ℤ)-1)*S b

theorem prime_ray20 {p b : ℕ} (hp : p.Prime) (hb : 0 < b) (hc : p.Coprime b) (e : ℕ) :
    D (p^e*b) = P (p^e)*D b - H (p^e)*axisC20 p b := by
  have cop := hc.pow_left e
  have h := L_pp hp e
  unfold L H at h
  rw [D_eq (mul_pos (Nat.pow_pos hp.pos) hb), D_eq hb, P_mul cop, F_mul cop, S_mul cop]
  unfold axisC20 H
  linarith only [congrArg (fun t : ℤ => t * S b) h]
theorem S_pp_lower20 {p : ℕ} (hp : p.Prime) (e : ℕ) : (e:ℤ)+1 ≤ S (p^e) := by
  induction e with
  | zero => simp [S]
  | succ e ih =>
    rw [S_step hp]
    have hp' : 1 ≤ (p:ℤ) := by exact_mod_cast hp.one_le
    have h1 := one_le_pow₀ hp' (n := e+1)
    push_cast
    linarith only [ih, h1]

/-- Positivity of the consecutive determinant means that H(p^e)/P(p^e)
    strictly increases with e. -/
theorem det_step20 {p : ℕ} (hp : p.Prime) (e : ℕ) :
    P (p^(e+1))*H (p^e) < P (p^e)*H (p^(e+1)) := by
  have hp1 : 1 < (p:ℤ) := by exact_mod_cast hp.one_lt
  have hS := S_pp_lower20 hp e
  have hS' : S (p^(e+1)) = 1 + (p:ℤ)*S (p^e) := by
    rw [S_step hp]
    linarith only [S_geom hp e]
  have base : 0 < (p:ℤ)*S (p^e) - ((e:ℤ)+1) :=
    sub_pos.mpr (hS.trans_lt (lt_mul_of_one_lt_left (by omega) hp1))
  have hdet : P (p^e)*S (p^(e+1)) < P (p^(e+1))*S (p^e) := by
    rw [hS', P_pp hp, P_pp hp, pow_succ]
    push_cast
    have hpos : 0 < (p:ℤ)^e := by positivity
    linarith only [mul_pos hpos base]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hp1.le)
  linarith only [hdet, congrArg (fun t : ℤ => P (p^e)*t) (H_coeff hp (e+1)),
    congrArg (fun t : ℤ => P (p^(e+1))*t) (H_coeff hp e)]

theorem det_pos20 {p i j : ℕ} (hp : p.Prime) (h : i < j) :
    P (p^j)*H (p^i) < P (p^i)*H (p^j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.le_of_lt_succ h).eq_or_lt with he | hl
    · subst j
      exact det_step20 hp i
    · apply lt_of_mul_lt_mul_left _ (P_pp_pos hp j).le
      linarith only [mul_lt_mul_of_pos_left (det_step20 hp j) (P_pp_pos hp i),
        mul_lt_mul_of_pos_left (ih hl) (P_pp_pos hp (j+1))]

/-- If two exponents solve the equation on one prime ray, then all do,
    including the base exponent zero. The two necessary vanishing conditions
    are recorded explicitly. -/
theorem two_implies_all20 {p b i j : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hc : p.Coprime b) (hij : i < j)
    (hi : a (p^i*b) = (σ 1 (p^i*b) : ℤ)) (hj : a (p^j*b) = (σ 1 (p^j*b) : ℤ)) :
    axisC20 p b = 0 ∧ a b = (σ 1 b : ℤ) ∧ ∀ e : ℕ, a (p^e*b) = (σ 1 (p^e*b) : ℤ) := by
  have di : D (p^i*b) = 0 := sub_eq_zero.mpr hi
  have dj : D (p^j*b) = 0 := sub_eq_zero.mpr hj
  rw [prime_ray20 hp hb hc] at di dj
  have hz : (P (p^i)*H (p^j) - P (p^j)*H (p^i))*axisC20 p b = 0 := by
    linarith only [congrArg (fun t : ℤ => t*P (p^j)) di, congrArg (fun t : ℤ => t*P (p^i)) dj]
  have hC := (mul_eq_zero.mp hz).resolve_left (sub_pos.mpr (det_pos20 hp hij)).ne'
  rw [hC, mul_zero, sub_zero] at di
  have hD := (mul_eq_zero.mp di).resolve_left (P_pp_pos hp i).ne'
  refine ⟨hC, sub_eq_zero.mp hD, fun e => ?_⟩
  apply sub_eq_zero.mp
  change D (p^e*b) = 0
  rw [prime_ray20 hp hb hc, hC, hD]
  ring
theorem fp5_exponent20 {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (e:ℤ) * S (q^e) < F (q^e) := by
  induction e with
  | zero => simp [F,P]
  | succ e ih =>
    have hs := s5_pos (Nat.pow_pos hq.pos (n:=e))
    have hg : S (q^e) < (q:ℤ)^(e+1) := by
      have hq2 : 2≤(q:ℤ) := by exact_mod_cast hq.two_le
      nlinarith only [hs,hq2,S_geom hq e]
    rw [S_step hq, F_step hq, P_pp hq]
    push_cast
    linarith only [ih,hg]

/-- If a prime divides the number of divisors, a prime-power block has
exponent at least p-1. The weighted mean F/S detects that block. -/
theorem tau_prime_forces_ratio20 {p b : ℕ} (hp : p.Prime) (hb : 0<b)
    (ht : p ∣ b.divisors.card) :
    ((p:ℤ)-1)*S b < F b := by
  induction b using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    have : p ∣ 1 := by simpa using ht
    exact (hp.not_dvd_one this).elim
  | prime_pow q e hq he =>
    rw [← ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow hq] at ht
    have hle : p ≤ e+1 := Nat.le_of_dvd (by omega) ht
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega : (p:ℤ)-1 ≤ e)
      (s5_pos hb).le) (fp5_exponent20 hq e)
  | coprime x y hx hy hxy ix iy =>
    have hxp : 0<x := by omega
    have hyp : 0<y := by omega
    rw [hxy.card_divisors_mul,hp.dvd_mul] at ht
    rw [S_mul hxy,F_mul hxy]
    rcases ht with hx'|hy'
    · rw [← mul_assoc]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (ix hxp hx') (s5_pos hyp))
        (mul_le_mul_of_nonneg_left (fs5 hyp) (f5_pos hxp).le)
    · rw [← mul_assoc, mul_right_comm]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (iy hyp hy') (s5_pos hxp))
        (by rw [mul_comm (F y)];exact mul_le_mul_of_nonneg_right (fs5 hxp) (f5_pos hyp).le)

theorem tau5_extract20 {p b t r : ℕ} {x : ℤ} (hp : p.Prime) (h2 : p ≠ 2) (hc : p.Coprime b)
    (hd : p ∣ r) (hnt : ¬ p ∣ t)
    (he : (r:ℤ) * x = 2 * (t:ℤ) * P b) : p ∣ b.divisors.card := by
  have hi : (p:ℤ) ∣ 2 * (t:ℤ) * (b * (b.divisors.card:ℤ)) := by
    rw [← show P b=(b:ℤ)*b.divisors.card by rfl,← he]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hd) _
  have hn : p ∣ 2 * t * (b * b.divisors.card) := by exact_mod_cast hi
  have hn2 : ¬ p ∣ 2 := by
    intro hh
    exact h2 (Nat.dvd_prime prime_two |>.mp hh |>.resolve_left hp.ne_one)
  exact hc.dvd_of_dvd_mul_left ((hp.dvd_mul.mp hn).resolve_left
    (fun hh => hnt ((hp.dvd_mul.mp hh).resolve_left hn2)))

/-- Two different solutions on one prime direction occur only on the
trivial family 2^k. In particular every odd direction is injective at zero. -/
theorem two_solutions_only_dyadic20 {p b i j : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hc : p.Coprime b) (hij : i < j)
    (hi : a (p^i*b) = (σ 1 (p^i*b) : ℤ)) (hj : a (p^j*b) = (σ 1 (p^j*b) : ℤ)) :
    p = 2 ∧ b = 1 := by
  obtain ⟨hz,ha,_⟩ := two_implies_all20 hp hb hc hij hi hj
  unfold axisC20 at hz
  by_cases he : p=2
  · subst p
    norm_num at hz
    refine ⟨rfl,?_⟩
    by_contra hn
    exact (L_pos (by omega : 1<b)).ne' hz
  · have hd : D b=0 := sub_eq_zero.mpr ha
    rw [D_eq hb] at hd
    have ht : p ∣ b.divisors.card :=
      tau5_extract20 (r:=p) (t:=1) (x:=S b) hp he hc (dvd_refl _) hp.not_dvd_one
        (by push_cast; linarith only [hd,hz])
    linarith only [tau_prime_forces_ratio20 hp hb ht,hz]

#print axioms prime_ray20
#print axioms S_pp_lower20
#print axioms det_step20
#print axioms det_pos20
#print axioms two_implies_all20
#print axioms fp5_exponent20
#print axioms tau_prime_forces_ratio20
#print axioms tau5_extract20
#print axioms two_solutions_only_dyadic20
end OeisA245212
