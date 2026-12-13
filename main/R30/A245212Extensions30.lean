/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.ComputeDegree
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-!
# OEIS A245212 — structural partial results, not a solution of the conjecture

The definition `a` below is copied verbatim from the Google Formal Conjectures
file FormalConjectures/OEIS/245212.lean, commit
e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322. The imports, notation, and results
below are standalone Mathlib code. No dependency on the upstream open theorem.
The OEIS all-divisor formula is proved in `all_divisors`.
Data source for `first_twenty`: https://oeis.org/A245212/b245212.txt (1–20).
-/

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma

/-- $a(n) = n \tau(n) - \sum_{d \mid n, d < n} d \tau(d)$, where $\tau(n)$
is the number of divisors of $n$. -/
def a (n : ℕ) : ℤ :=
  (n : ℤ) * (n.divisors.card : ℤ) - ∑ d ∈ n.properDivisors, (d : ℤ) * (d.divisors.card : ℤ)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-! ## A uniform bound of 47 prime-power extensions per fixed cofactor x > 1,
allowing p and e to vary simultaneously; see primePowerExtensions30 at the end.
This is not a proof of the unrestricted conjecture.
Original target quoted for comparison only:
theorem conjecture (n : ℕ) (h : 0 < n) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k
-/
set_option Elab.async false

theorem first_twenty :
    (List.range 20).map (fun i => a (i+1)) =
    [1, 3, 5, 7, 9, 13, 13, 15, 20, 25, 21, 25, 25, 37, 43, 31, 33, 46, 37, 53] := by
  rfl

def P (n : ℕ) : ℤ := (n : ℤ) * (n.divisors.card : ℤ)

def F (n : ℕ) : ℤ := ∑ d ∈ n.divisors, P d

abbrev S (n : ℕ) : ℤ := (σ 1 n : ℤ)

def H (n : ℕ) : ℤ := F n - P n

def L (n : ℕ) : ℤ := F n - S n

def D (n : ℕ) : ℤ := a n - S n

theorem F_decompose {n : ℕ} (hn : 0 < n) :
    F n = P n + ∑ d ∈ n.properDivisors, P d := by
  unfold F
  rw [← Nat.cons_self_properDivisors hn.ne', sum_cons]

theorem all_divisors {n : ℕ} (hn : 0 < n) :
    a n = 2 * (n : ℤ) * (n.divisors.card : ℤ) -
          ∑ d ∈ n.divisors, (d : ℤ) * (d.divisors.card : ℤ) := by
  change P n - (∑ d ∈ n.properDivisors, P d) = _ - F n
  rw [F_decompose hn]
  unfold P
  ring

theorem D_eq {n : ℕ} (hn : 0 < n) :
    D n = 2 * P n - F n - S n := by
  unfold D
  rw [all_divisors hn, mul_assoc]
  rfl

theorem H_pos {n : ℕ} (hn : 1 < n) : 0 < H n := by
  unfold H
  rw [F_decompose (by omega), add_sub_cancel_left]
  apply Finset.sum_pos'
  · intro i _
    unfold P
    positivity
  · exact ⟨1, Nat.mem_properDivisors.mpr ⟨one_dvd _, hn⟩, by simp [P]⟩

theorem P_mul {m n : ℕ} (h : m.Coprime n) : P (m*n) = P m * P n := by
  simp only [P, h.card_divisors_mul, Nat.cast_mul]
  ring

theorem S_mul {m n : ℕ} (h : m.Coprime n) : S (m*n) = S m * S n := by
  simp only [S, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul]

open scoped ArithmeticFunction.zeta in

theorem F_mul {m n : ℕ} (h : m.Coprime n) : F (m*n) = F m * F n := by
  have hf := (ArithmeticFunction.isMultiplicative_zeta.mul
      (ArithmeticFunction.isMultiplicative_id.pmul
        (ArithmeticFunction.isMultiplicative_sigma (k := 0)))).map_mul_of_coprime h
  simpa only [ArithmeticFunction.zeta_mul_apply, ArithmeticFunction.pmul_apply,
    ArithmeticFunction.id_apply, ArithmeticFunction.sigma_zero_apply, Nat.cast_sum,
    Nat.cast_mul, F, P] using congrArg (fun t : ℕ => (t : ℤ)) hf

theorem P_pp {p : ℕ} (hp : p.Prime) (e : ℕ) :
    P (p^e) = (p : ℤ)^e * (e+1 : ℤ) := by
  simp only [P, ← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow hp, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

theorem S_step {p : ℕ} (hp : p.Prime) (e : ℕ) :
    S (p^(e+1)) = S (p^e) + (p : ℤ)^(e+1) := by
  simp only [S, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_pow]

theorem F_step {p : ℕ} (hp : p.Prime) (e : ℕ) :
    F (p^(e+1)) = F (p^e) + P (p^(e+1)) := by
  simp only [F, Nat.sum_divisors_prime_pow hp]
  rw [Finset.sum_range_succ]

theorem L_pp {p : ℕ} (hp : p.Prime) (e : ℕ) :
    L (p^e) = (p : ℤ) * H (p^e) := by
  induction e with
  | zero => simp [L, H, F, P, S]
  | succ e ih =>
    unfold L H at *
    rw [F_step hp, S_step hp, P_pp hp]
    rw [P_pp hp] at ih
    push_cast
    rw [pow_succ]
    linarith only [ih]

theorem S_le_P (n : ℕ) : S n ≤ P n := by
  unfold S P
  rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  calc
    _ ≤ ∑ _d ∈ n.divisors, (n:ℤ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
        (Nat.mem_divisors.mp hd).1
    _ = _ := by simp [mul_comm]

theorem L_pos {m : ℕ} (hm : 1 < m) : 0 < L m := by
  have hh := H_pos hm
  unfold H at hh
  unfold L
  linarith only [hh, S_le_P m]

theorem S_geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℤ)-1)*S (p^e) = (p:ℤ)^(e+1)-1 := by
  induction e with
  | zero => simp [S]
  | succ e ih =>
    rw [S_step hp, pow_succ (p:ℤ) (e+1)]
    linarith only [ih]

theorem H_coeff {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℤ)-1)*H (p^e) = P (p^e) - S (p^e) := by
  have h := L_pp hp e
  unfold L H at *
  linarith only [h]

theorem P_le_F {n : ℕ} (hn : 0 < n) : P n ≤ F n := by
  rw [F_decompose hn]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => by unfold P; positivity))

theorem s5_pos {b : ℕ} (hb : 0<b) : 0<S b := by
  unfold S
  exact_mod_cast ArithmeticFunction.sigma_pos 1 b hb.ne'

theorem fs5 {b : ℕ} (hb : 0<b) : S b ≤ F b :=
  (S_le_P b).trans (P_le_F hb)

theorem f5_pos {b : ℕ} (hb : 0<b) : 0<F b :=
  lt_of_lt_of_le (s5_pos hb) (fs5 hb)

theorem P_pp_pos {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 < P (p^e) := by
  rw [P_pp hp]
  have := hp.pos
  positivity

theorem sigma_base6 {n : ℕ} (hn : 0<n) : (n:ℤ) ≤ S n := by
  rw [S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum]
  exact Finset.single_le_sum (f:=fun i : ℕ => (i:ℤ)) (fun i _ => Int.natCast_nonneg i)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩)

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 300000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

theorem equation19 {n : ℕ} (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) :
    2*P n=F n+S n := by
  have h:=D_eq hn
  rw [D,ha] at h;linarith

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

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

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

section

set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}

def gap23 (y t:ℕ) := 2*P y*t - F y*t - S y

theorem gap_eq23 {y z:ℕ} (hy:0<y) (hz:0<z) (hc:y.Coprime z)
    (ha:a (y*z)=(σ 1 (y*z):ℤ)) (ht:z.divisors.card=t) :
    (z:ℤ)*gap23 y t=F y*(F z-P z)+S y*(S z-z) := by
  have h:=equation19 (Nat.mul_pos hy hz) ha
  rw [F_mul hc,S_mul hc,P_mul hc] at h
  subst t;unfold gap23 P at *
  linarith only [h]

end

section

set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}

variable {H:ℕ}

end

section

set_option maxHeartbeats 3200000

set_option maxHeartbeats 0

end


section
variable {x q j:ℕ}

theorem recover29 (hx:0<x) (hq:q.Prime) (hj:0<j)
    (hc:x.Coprime (q^j)) (ha:a (x*q^j)=(σ 1 (x*q^j):ℤ)) :
    0<gap23 x (j+1) ∧
    ((q:ℤ)-1)*gap23 x (j+1)<j*F x+S x ∧
    j*F x+S x≤q*gap23 x (j+1) := by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hj.ne'
  have h:=gap_eq23 hx (Nat.pow_pos hq.pos) hc ha
    (show (q^(b+1)).divisors.card=b+1+1 by
      rw [←ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow hq])
  rw [Nat.cast_pow,F_step hq,S_step hq,add_sub_cancel_right,add_sub_cancel_right] at h
  have hf:=f5_pos hx;have hs:=s5_pos hx
  have h0:=Nat.pow_pos hq.pos (n:=b)
  have h1:=P_le_F h0
  rw [P_pp hq] at h1
  have h2:=sigma_base6 h0
  rw [Nat.cast_pow] at h2
  have h3:=s5_pos h0
  have hq1:(0:ℤ)<q:=Int.natCast_pos.mpr hq.pos
  have hm :=mul_pos hf (f5_pos h0)
  have hv:=mul_pos hs h3
  refine ⟨pos_of_mul_pos_right (by rw [h];exact add_pos hm hv :
    0<(q:ℤ)^(b+1)*gap23 x (b+1+1)) (by positivity),?_,?_⟩
  · have hw:=L_pp hq b
    unfold H L at hw
    rw [P_pp hq] at hw
    have hz:=S_geom hq b
    apply lt_of_mul_lt_mul_left _ (show 0<(q:ℤ)^(b+1) by positivity).le
    rw [mul_left_comm,h,Nat.cast_succ]
    rw [pow_succ] at hz ⊢
    linarith only [congrArg (fun t:ℤ=>F x*t) hw,congrArg (fun t:ℤ=>S x*t) hz,
      hs,mul_pos hf h3]
  · rw [pow_succ,mul_assoc] at h
    apply le_of_mul_le_mul_left _ (show 0<(q:ℤ)^b by positivity)
    rw [h,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left h1 hf.le,mul_le_mul_of_nonneg_left h2 hs.le]


end

/-! ### Rolle -/
section
set_option maxHeartbeats 3200000

theorem rolle30 {f g:ℝ→ℝ} {J:Set ℝ} (hJ:J.OrdConnected)
    (hd:∀t∈J, HasDerivAt f (g t) t) {T:Finset ℝ}
    (hT:∀x∈T, x∈J ∧ f x=0) :
    ∃U:Finset ℝ, T.card≤U.card+1 ∧ ∀x∈U,x∈J ∧ g x=0 := by
  classical
  by_cases ht:T.Nonempty
  · obtain ⟨a,ha,hmin⟩:=T.exists_min_image (fun z=>z) ht
    have hR:∀ y∈T.erase a, ∃z:ℝ, z∈J ∧ g z=0 ∧ z<y ∧ ∀x∈T,x<y → x<z := by
      intro y hy
      obtain ⟨hne,hyt⟩:=mem_erase.mp hy
      have hy0:a<y:=lt_of_le_of_ne (hmin y hyt) (Ne.symm hne)
      let S:=T.filter (·<y)
      obtain ⟨b,hb,hmax⟩:=S.exists_max_image (fun z=>z) ⟨a,mem_filter.mpr ⟨ha,hy0⟩⟩
      obtain ⟨hbt,hby⟩:=mem_filter.mp hb
      have hsub:=hJ.out (hT b hbt).1 (hT y hyt).1
      have hcont:ContinuousOn f (Set.Icc b y):=
        fun z hz=>(hd z (hsub hz)).continuousAt.continuousWithinAt
      obtain ⟨z,hz,hr⟩:=exists_hasDerivAt_eq_zero (f':=g) hby hcont
        ((hT b hbt).2.trans (hT y hyt).2.symm)
        (fun z hz=>hd z (hsub (Set.Ioo_subset_Icc_self hz)))
      exact ⟨z,hsub (Set.Ioo_subset_Icc_self hz),hr,hz.2,fun x hx hxy=>
        lt_of_le_of_lt (hmax x (mem_filter.mpr ⟨hx,hxy⟩)) hz.1⟩
    choose! z h using hR
    have hi:Set.InjOn z ↑(T.erase a):=by
      intro x hx y hy he
      rcases lt_trichotomy x y with hxy|hxy|hxy
      · exact False.elim ((h x hx).2.2.1.not_ge (he.symm ▸
          (h y hy).2.2.2 x (mem_erase.mp hx).2 hxy).le)
      · exact hxy
      · have hw: y<z x:=(h x hx).2.2.2 y (mem_erase.mp hy).2 hxy
        rw [he] at hw
        exact False.elim (hw.not_ge (h y hy).2.2.1.le)
    refine ⟨(T.erase a).image z,?_,?_⟩
    · rw [Finset.card_image_of_injOn hi,card_erase_add_one ha]
    · intro t ht
      obtain ⟨y,hy,rfl⟩:=mem_image.mp ht
      exact ⟨(h y hy).1,(h y hy).2.1⟩
  · rw [not_nonempty_iff_eq_empty.mp ht]
    exact ⟨∅,by simp,by simp⟩


end

/-! ### Log -/
section
set_option maxHeartbeats 3200000

open Polynomial

noncomputable def polyLog30 (A B:ℝ[X]) (t:ℝ) := A.eval t * Real.log t + B.eval t

theorem rollLog30 {A B:ℝ[X]} {T:Finset ℝ}
    (hT:∀t∈T, t∈Set.Ioi (0:ℝ) ∧ polyLog30 A B t=0) :
    ∃U:Finset ℝ, T.card≤U.card+1 ∧
      ∀t∈U, t∈Set.Ioi (0:ℝ) ∧ polyLog30 (X*A.derivative) (A+X*B.derivative) t=0 := by
  let g:=fun t:ℝ=>A.derivative.eval t*Real.log t + A.eval t * t⁻¹+B.derivative.eval t
  have hd:∀t∈Set.Ioi (0:ℝ),HasDerivAt (polyLog30 A B) (g t) t:=by
    intro t ht
    exact ((A.hasDerivAt t).mul (Real.hasDerivAt_log (ne_of_gt ht))).add (B.hasDerivAt t)
  obtain ⟨U,hu,hh⟩:=rolle30 Set.ordConnected_Ioi hd hT
  refine ⟨U,hu,?_⟩
  intro t ht
  obtain ⟨hp,he⟩:=hh t ht
  refine ⟨hp,?_⟩
  have hp' : t ≠ 0 := ne_of_gt hp
  unfold polyLog30
  simp only [eval_mul,eval_X,eval_add]
  dsimp [g] at he
  field_simp at he
  linarith only [he]

theorem rollLogAgain30 {A B:ℝ[X]} {T:Finset ℝ}
    (hT:∀t∈T, t∈Set.Ioi (0:ℝ) ∧ polyLog30 (X*A) B t=0) :
    ∃U:Finset ℝ, T.card≤U.card+1 ∧
      ∀t∈U, t∈Set.Ioi (0:ℝ) ∧ polyLog30 (X*A).derivative (A+B.derivative) t=0 := by
  let g:=fun t:ℝ=>(X*A).derivative.eval t*Real.log t + (X*A).eval t * t⁻¹+B.derivative.eval t
  have hd:∀t∈Set.Ioi (0:ℝ),HasDerivAt (polyLog30 (X*A) B) (g t) t:=by
    intro t ht
    exact (((X*A).hasDerivAt t).mul (Real.hasDerivAt_log (ne_of_gt ht))).add (B.hasDerivAt t)
  obtain ⟨U,hu,hh⟩:=rolle30 Set.ordConnected_Ioi hd hT
  refine ⟨U,hu,?_⟩
  intro t ht
  obtain ⟨hp,he⟩:=hh t ht
  refine ⟨hp,?_⟩
  have hp' : t ≠ 0 := ne_of_gt hp
  unfold polyLog30
  simp only [eval_add]
  dsimp [g] at he
  rw [eval_mul,eval_X,mul_comm t,mul_assoc,mul_inv_cancel₀ hp',mul_one] at he
  linarith only [he]

theorem polyLogBound30 {d:ℕ} {A B:ℝ[X]} (ha:A.natDegree≤d) (hb:B.natDegree≤d)
    (hn:A≠0) {T:Finset ℝ} (hT:∀t∈T, t∈Set.Ioi (0:ℝ) ∧ polyLog30 A B t=0) :
    T.card≤2*d+1:=by
  induction d using Nat.strong_induction_on generalizing T A B with
  | h d ih =>
    obtain ⟨U,hu,hu0⟩:=rollLog30 hT
    have hterm:(X*B.derivative).natDegree≤d:=by
      by_cases hb0:B.natDegree=0
      · simp [derivative_of_natDegree_zero hb0]
      · apply natDegree_mul_le.trans
        rw [natDegree_X]
        have h:=natDegree_derivative_le B
        omega
    have hdeg: (A+X*B.derivative).natDegree≤d:=
      (natDegree_add_le _ _).trans (max_le ha hterm)
    by_cases hA:A.derivative=0
    · have hne:A+X*B.derivative≠0:=by
        intro z
        have h1:=congrArg (fun p:ℝ[X]=>p.eval 0) z
        simp only [eval_add,eval_mul,eval_X,zero_mul,add_zero,eval_zero] at h1
        have h2:=eq_C_of_derivative_eq_zero hA
        rw [h2,eval_C] at h1
        exact hn (h2.trans (by rw [h1,map_zero]))
      have ht:U.card ≤ (A+X*B.derivative).natDegree:=by
        apply Polynomial.card_le_degree_of_subset_roots
        intro y hy
        have h0:=(hu0 y (Finset.mem_def.mpr hy)).2
        rw [hA,mul_zero] at h0
        simp only [polyLog30,eval_zero,zero_mul,zero_add] at h0
        exact (Polynomial.mem_roots hne).mpr h0
      omega
    · have hd:=derivative_ne_zero.mp hA
      have hn':(X*A.derivative).derivative≠0:=by
        intro haz
        have he:=eq_C_of_derivative_eq_zero haz
        rw [coeff_X_mul_zero,map_zero] at he
        exact mul_ne_zero X_ne_zero hA he
      obtain ⟨V,hv,hv0⟩:=rollLogAgain30 hu0
      have ha':(X*A.derivative).derivative.natDegree≤d-1:=by
        apply (natDegree_derivative_le _).trans
        have hw := natDegree_mul_le (p:=X) (q:=A.derivative)
        rw [natDegree_X] at hw
        have hw':=natDegree_derivative_le A
        omega
      have hb':(A.derivative+(A+X*B.derivative).derivative).natDegree≤d-1:=by
        apply (natDegree_add_le _ _).trans
        exact max_le ((natDegree_derivative_le _).trans (Nat.sub_le_sub_right ha _))
          ((natDegree_derivative_le _).trans (Nat.sub_le_sub_right hdeg _))
      have h:=ih (d-1) (by omega) ha' hb' hn' hv0
      omega


end

/-! ### Curve -/
section
set_option maxHeartbeats 3200000

open Polynomial

noncomputable def line30 (a b t:ℝ) := a*t+b
noncomputable def domain30 (a b c d:ℝ) : Set ℝ :=
  {t| 1<t ∧ 0<line30 c d t ∧ line30 c d t<line30 a b t}

theorem affine30 {a b x y t:ℝ} (hx:0<line30 a b x) (hy:0<line30 a b y)
    (ht:t∈Set.Icc x y) : 0<line30 a b t := by
  unfold line30 at *
  rcases le_total 0 a with hp|hp
  · exact hx.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left ht.1 hp) b)
  · exact hy.trans_le (add_le_add_left (mul_le_mul_of_nonpos_left ht.2 hp) b)

theorem connected30 (a b c d:ℝ) : (domain30 a b c d).OrdConnected:=by
  constructor
  intro x hx y hy t ht
  have e:∀u:ℝ,line30 (a-c) (b-d) u=line30 a b u-line30 c d u:=by
    intro u; unfold line30;ring
  refine ⟨hx.1.trans_le ht.1,affine30 hx.2.1 hy.2.1 ht,?_⟩
  apply sub_pos.mp
  rw [←e]
  exact affine30 (by rw [e];exact sub_pos.mpr hx.2.2)
    (by rw [e];exact sub_pos.mpr hy.2.2) ht

noncomputable def curve30 (a b c d t:ℝ) : ℝ :=
  (t/(t-1)+t/line30 a b t)*Real.log t - Real.log (line30 c d t + t - 1) -
    Real.log (line30 a b t) + Real.log (line30 a b t-line30 c d t) + Real.log (t-1)

noncomputable def rate30 (a b c d t:ℝ) : ℝ :=
  ((1*(t-1)-t*1)/(t-1)^2+(1*line30 a b t-t*a)/line30 a b t^2)*Real.log t +
  (t/(t-1)+t/line30 a b t)*t⁻¹ - (c+1)/(line30 c d t + t - 1) -
    a/line30 a b t + (a-c)/(line30 a b t-line30 c d t) + 1/(t-1)

theorem derLine30 (a b t:ℝ) : HasDerivAt (line30 a b) a t:=by
  have h:=((hasDerivAt_id' t).const_mul a).add_const b
  rw [mul_one] at h
  exact h

theorem derCurve30 {a b c d t:ℝ} (ht:t∈domain30 a b c d) :
    HasDerivAt (curve30 a b c d) (rate30 a b c d t) t:=by
  obtain ⟨h1,h2,h3⟩:=ht
  have h4:0<line30 a b t:=h2.trans h3
  have hu:=hasDerivAt_id' t
  have hq:=hu.sub_const (1:ℝ)
  have hv:=derLine30 a b t
  have hw:=derLine30 c d t
  have hf:=((hu.div hq (show t-1≠0 by linarith)).add
    (hu.div hv h4.ne')).mul (Real.hasDerivAt_log (show t≠0 by linarith))
  have hr:=(((hw.add hu).sub_const (1:ℝ)).log
    (show line30 c d t+t-1≠0 by linarith))
  have hs:=(hv.sub hw).log (show line30 a b t-line30 c d t≠0 by linarith)
  exact (((hf.sub hr).sub (hv.log h4.ne')).add hs).add
    (hq.log (show t-1≠0 by linarith))

noncomputable def polA30 (a b c d:ℝ) : ℝ[X] :=
  (C b*(X-1)^2-(C a*X+C b)^2) * (C c*X+C d+X-1) * ((C a*X+C b)-(C c*X+C d))

noncomputable def polB30 (a b c d:ℝ) : ℝ[X] :=
  let V:=C a*X+C b
  let W:=C c*X+C d
  let R:=W+X-1
  let Y:=V-W
  2*(X-1)*V^2*R*Y + (1-C a)*(X-1)^2*V*R*Y -
    (C c+1)*(X-1)^2*V^2*Y + (C a-C c)*(X-1)^2*V^2*R

theorem degreeA30 (a b c d:ℝ) : (polA30 a b c d).natDegree≤5 := by
  unfold polA30
  compute_degree!

theorem degreeB30 (a b c d:ℝ) : (polB30 a b c d).natDegree≤5 := by
  unfold polB30
  dsimp only
  compute_degree!

theorem nonzeroA30 {a b c d t:ℝ} (ht:t∈domain30 a b c d) : polA30 a b c d≠0:=by
  obtain ⟨h1,h2,h3⟩:=ht
  unfold line30 at *
  unfold polA30
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · intro he
    have h:=congrArg (fun p:ℝ[X]=>p.eval 1) he
    simp only [eval_sub,eval_mul,eval_C,eval_X,eval_one,eval_add,eval_pow,eval_zero] at h
    have hz:a+b=0:=by nlinarith [sq_nonneg (a+b)]
    have ha:0<a:=by nlinarith
    have ht1:=congrArg (fun p:ℝ[X]=>p.eval 0) he
    simp only [eval_sub,eval_mul,eval_C,eval_X,eval_one,eval_add,eval_pow,eval_zero] at ht1
    nlinarith
  · intro he
    have h:=congrArg (fun p:ℝ[X]=>p.eval t) he
    simp only [eval_sub,eval_mul,eval_C,eval_X,eval_one,eval_add,eval_zero] at h
    linarith
  · intro he
    have h:=congrArg (fun p:ℝ[X]=>p.eval t) he
    simp only [eval_sub,eval_mul,eval_C,eval_X,eval_add,eval_zero] at h
    linarith

theorem ratePoly30 {a b c d t:ℝ} (ht:t∈domain30 a b c d)
    (he:rate30 a b c d t=0) : polyLog30 (polA30 a b c d) (polB30 a b c d) t=0:=by
  obtain ⟨h1,h2,h3⟩:=ht
  unfold polyLog30 polA30 polB30
  dsimp only
  simp only [eval_mul,eval_sub,eval_add,eval_pow,eval_X,eval_C,eval_one,eval_ofNat]
  unfold rate30 at he
  change (b*(t-1)^2-(line30 a b t)^2)*(line30 c d t+t-1)*
    (line30 a b t-line30 c d t)*Real.log t+_ = 0
  generalize hv:line30 a b t=v at *
  generalize hw:line30 c d t=w at *
  unfold line30 at hv hw
  rw [hv,hw]
  have h4:0<v:=h2.trans h3
  have h5:0<t-1:=by linarith
  have h6:0<w+t-1:=by linarith
  have h7:0<v-w:=by linarith
  have h8:0<t:=by linarith
  have h9:1*v-t*a=b:=by linarith
  rw [h9] at he
  field_simp at he
  linarith only [he]

theorem curveBound30 {a b c d:ℝ} {T:Finset ℝ}
    (hT:∀t∈T, t∈domain30 a b c d ∧ curve30 a b c d t=0) :
    T.card≤12:=by
  by_cases ht:T.Nonempty
  · obtain ⟨x,hx⟩:=ht
    obtain ⟨U,hu,hh⟩:=rolle30 (connected30 a b c d) (fun _ h=>derCurve30 h) hT
    have h1:U.card≤2*5+1:=by
      apply polyLogBound30 (degreeA30 a b c d) (degreeB30 a b c d)
        (nonzeroA30 (hT x hx).1)
      intro t h
      exact ⟨lt_trans zero_lt_one (hh t h).1.1,ratePoly30 (hh t h).1 (hh t h).2⟩
    omega
  · rw [not_nonempty_iff_eq_empty.mp ht]
    simp


end

/-! ### Basis -/
section
set_option maxHeartbeats 3200000

structure Closure30 (x p e:ℕ) : Prop where
  hx:1<x
  hp:p.Prime
  he:0<e
  cop:p.Coprime x
  hit:a (x*p^e)=(σ 1 (x*p^e):ℤ)

noncomputable def Z30 (x:ℕ) : ℝ := 2*P x
noncomputable def U30 (x:ℕ) : ℝ := Z30 x - F x
noncomputable def W30 (p e:ℕ) : ℝ := S (p^e) / (H (p^e):ℝ)

variable {x p q e i:ℕ}

theorem Closure30.hx0 (v:Closure30 x p e) : 0 < x:=by have:=v.hx;omega

theorem Closure30.symm (v:Closure30 x p e) : a (p^e*x)=(σ 1 (p^e*x):ℤ):=by
  rw [mul_comm]
  exact v.hit

theorem Closure30.ne (v:Closure30 x p e) : (D x:ℝ)≠0:=by
  have hi:D x≠0:=by
    intro h
    have h0 : a (p^0*x)=(σ 1 (p^0*x):ℤ) := by
      rw [pow_zero,one_mul]
      exact sub_eq_zero.mp h
    exact v.hx.ne (two_solutions_only_dyadic20 v.hp v.hx0 v.cop v.he h0 v.symm).2.symm
  exact_mod_cast hi

theorem Closure30.uniqueE (v:Closure30 x p e) (w:Closure30 x p i) : e=i:=by
  rcases lt_trichotomy e i with h|h|h
  · exact (v.hx.ne (two_solutions_only_dyadic20 v.hp v.hx0 v.cop h v.symm w.symm).2.symm).elim
  · exact h
  · exact (v.hx.ne (two_solutions_only_dyadic20 v.hp v.hx0 v.cop h w.symm v.symm).2.symm).elim

theorem Closure30.box (v:Closure30 x p e) :
    0<gap23 x (e+1) ∧
    ((p:ℤ)-1)*gap23 x (e+1)<e*F x+S x ∧
    e*F x+S x≤p*gap23 x (e+1):=recover29 v.hx0 v.hp v.he
      (v.cop.symm.pow_right e) v.hit

theorem Closure30.uniqueP (v:Closure30 x p e) (w:Closure30 x q e) : p=q:=by
  have h1: (p:ℤ)-1<q:=lt_of_mul_lt_mul_right (v.box.2.1.trans_le w.box.2.2) v.box.1.le
  have h2: (q:ℤ)-1<p:=lt_of_mul_lt_mul_right (w.box.2.1.trans_le v.box.2.2) v.box.1.le
  omega

theorem Closure30.right (v:Closure30 x p e) :
    (S x:ℝ) < (e+1:ℝ)*U30 x ∧
    ((p:ℝ)-1)*((e+1:ℝ)*U30 x-S x)<e*(F x:ℝ)+S x:=by
  have h0 : (gap23 x (e+1):ℝ) = (e+1:ℝ)*U30 x-S x:=by
    unfold gap23 U30 Z30
    push_cast;ring
  constructor
  · apply sub_pos.mp
    rw [←h0]
    exact_mod_cast v.box.1
  · rw [←h0]
    exact_mod_cast v.box.2.1

theorem Closure30.up (v:Closure30 x p e) : 0 < U30 x:=
  pos_of_mul_pos_right (lt_trans (by exact_mod_cast s5_pos v.hx0) v.right.1) (by positivity)

theorem Closure30.bounds (v:Closure30 x p e) :
    |(D x:ℝ)|≤Z30 x ∧ (D x:ℝ)≤U30 x ∧ (F x:ℝ)≤Z30 x ∧ (S x:ℝ)≤Z30 x:=by
  have hu:=v.up
  have h:D x = 2*P x-F x-S x:=D_eq v.hx0
  have hh : (D x:ℝ)=U30 x-S x:=by unfold U30 Z30;exact_mod_cast h
  have hs:(S x:ℝ)≤P x:=by exact_mod_cast S_le_P x
  have hp:0<(S x:ℝ):=by exact_mod_cast s5_pos v.hx0
  have hf:0<(F x:ℝ):=by exact_mod_cast f5_pos v.hx0
  unfold U30 Z30 at *
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith,by linarith,by linarith⟩

theorem Closure30.hpH (v:Closure30 x p e) : 0<(H (p^e):ℝ):=by
  exact_mod_cast H_pos (one_lt_pow₀ v.hp.one_lt v.he.ne')

theorem Closure30.wp (v:Closure30 x p e) : 0<W30 p e:=
  div_pos (by exact_mod_cast s5_pos (Nat.pow_pos v.hp.pos)) v.hpH

theorem Closure30.line (v:Closure30 x p e) :
    (p:ℝ)*U30 x + (D x:ℝ)*W30 p e=Z30 x:=by
  have h:D (p^e*x)=0:=sub_eq_zero.mpr v.symm
  rw [prime_ray20 v.hp v.hx0 v.cop] at h
  unfold axisC20 at h
  have hi : (p:ℤ)*(2*P x-F x)*H (p^e) + D x*S (p^e)=2*P x*H (p^e):=by
    linarith only [h,congrArg (fun t:ℤ=>t*D x) (H_coeff v.hp e),
      congrArg (fun t:ℤ=>t*((p:ℤ)-1)*H (p^e)) (D_eq v.hx0)]
  apply mul_right_cancel₀ v.hpH.ne'
  unfold W30 U30 Z30
  rw [add_mul,mul_assoc (D x:ℝ),div_mul_cancel₀ _ v.hpH.ne']
  exact_mod_cast hi


end

/-! ### Tail -/
section
set_option maxHeartbeats 3200000

def den30 (p e:ℕ) : ℤ := (e:ℤ)*(p-1)-1
noncomputable def V30 (p e:ℕ) : ℝ := (p:ℝ)*(p-1)/den30 p e

structure Tall30 (x p e:ℕ) : Prop extends Closure30 x p e where
  large:11≤p
  high:30≤e

variable {x p e m:ℕ}

theorem tip30 (hp:p.Prime) (e:ℕ) :
    den30 p e*S (p^e)+((e:ℤ)+1)=(p:ℤ)*(p-1)*H (p^e):=by
  have h:=H_coeff hp e
  rw [P_pp hp] at h
  have h2:=S_geom hp e
  rw [pow_succ] at h2
  unfold den30
  linarith only [congrArg (fun t:ℤ=>(p:ℤ)*t) h,
    congrArg (fun t:ℤ=>((e:ℤ)+1)*t) h2]

theorem Tall30.dpos (v:Tall30 x p e) : 1≤(den30 p e:ℝ) := by
  have he:(30:ℝ)≤e:=by exact_mod_cast v.high
  have hp:(11:ℝ)≤p:=by exact_mod_cast v.large
  unfold den30
  push_cast
  nlinarith

theorem Tall30.dp (v:Tall30 x p e) : 0<(den30 p e:ℝ):=
  lt_of_lt_of_le zero_lt_one v.dpos

theorem Tall30.error (v:Tall30 x p e) :
    (V30 p e-W30 p e)*((den30 p e:ℝ)*H (p^e))=e+1:=by
  have hd:=v.dp
  have hh:=v.hpH
  have ht : (den30 p e:ℝ)*S (p^e)+((e:ℝ)+1)=(p:ℝ)*(p-1)*H (p^e):=by
    exact_mod_cast tip30 v.hp e
  unfold V30 W30
  field_simp
  linarith only [ht]

theorem Tall30.small (v:Tall30 x p e) : W30 p e < V30 p e := by
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (mul_pos v.dp v.hpH).le
  rw [v.error];positivity

theorem Tall30.width (v:Tall30 x p e) : (e:ℝ)*W30 p e≤2*p := by
  have he:(30:ℝ)≤e:=by exact_mod_cast v.high
  have hp:(11:ℝ)≤p:=by exact_mod_cast v.large
  apply le_trans (mul_le_mul_of_nonneg_left v.small.le (by positivity))
  unfold V30
  rw [←mul_div_assoc]
  apply (div_le_iff₀ v.dp).mpr
  have hd:(e:ℝ)*(p-1)≤2*den30 p e:=by
    unfold den30;push_cast;nlinarith
  linarith only [mul_le_mul_of_nonneg_left hd (show 0≤(p:ℝ) by positivity)]

theorem Tall30.tail (v:Tall30 x p e) (hm:m≤p) :
    (V30 p e-W30 p e)*(m:ℝ)^29 ≤ 2 :=by
  have he:=v.high
  have hs:(e:ℝ)*(m:ℝ)^29≤(H (p^e):ℝ):=by
    obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero v.he.ne'
    have hh:=P_le_F (Nat.pow_pos v.hp.pos (n:=b))
    rw [P_pp v.hp] at hh
    rw [H,F_step v.hp,add_sub_cancel_right]
    have ht:(m:ℝ)^29≤(p:ℝ)^b:=
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) 29).trans
      (pow_le_pow_right₀ (by exact_mod_cast v.hp.one_le) (by omega))
    apply (mul_le_mul_of_nonneg_left ht (show 0≤((b+1:ℕ):ℝ) by positivity)).trans
    rw [mul_comm]
    push_cast
    exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (show 0<(e:ℝ) by exact_mod_cast v.he)
  have h1:=hs.trans (le_mul_of_one_le_left v.hpH.le v.dpos)
  have h2:=mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr v.small.le)
  rw [v.error] at h2
  have h3:(1:ℝ)≤e:=by exact_mod_cast v.he
  linarith only [h2,h3]

theorem Tall30.scale (v:Tall30 x p e) :
    Z30 x≤2*(p:ℝ)*U30 x:=by
  have h1:=mul_le_mul_of_nonneg_right v.bounds.2.1 v.wp.le
  have h2:(e:ℝ)≥2:=by exact_mod_cast (show 2≤e from le_trans (by decide) v.high)
  have hw:W30 p e≤p:=by linarith only [v.width,mul_le_mul_of_nonneg_right h2 v.wp.le]
  linarith only [v.line,h1,mul_le_mul_of_nonneg_left hw v.up.le]

theorem Tall30.equation (v:Tall30 x p e) :
    ((p:ℝ)^(e+1))*(V30 p e-W30 p e)*(p-1)=(W30 p e+p-1)*V30 p e:=by
  have h0:(p:ℝ)^(e+1)=(p-1:ℝ)*S (p^e)+1:=by
    have t : ((p:ℝ)-1)*S (p^e)=(p:ℝ)^(e+1)-1:=by exact_mod_cast S_geom v.hp e
    linarith only [t]
  have h1:W30 p e*H (p^e)=(S (p^e):ℝ):=div_mul_cancel₀ _ v.hpH.ne'
  have h2:V30 p e*den30 p e=(p:ℝ)*(p-1):=div_mul_cancel₀ _ v.dp.ne'
  have h3:((e:ℝ)+1)*(p-1)=(den30 p e:ℝ)+p:=by unfold den30;push_cast;ring
  rw [h0,←h1]
  apply mul_right_cancel₀ v.dp.ne'
  linarith only [congrArg (fun t:ℝ=>W30 p e*(p-1)^2*t) v.error,
    congrArg (fun t:ℝ=>W30 p e*t) h2,congrArg (fun t:ℝ=>W30 p e*(p-1)*t) h3]

theorem Tall30.exponent (v:Tall30 x p e) :
    (p:ℝ)/(p-1)+p/V30 p e=(e:ℝ)+1:=by
  have hp:(11:ℝ)≤p:=by exact_mod_cast v.large
  have hp1:0<(p:ℝ)-1:=by linarith
  have hp0:0<(p:ℝ):=by linarith
  have hd:=v.dp
  unfold V30
  field_simp
  unfold den30
  push_cast
  ring


end

/-! ### Scale -/
section
set_option maxHeartbeats 3200000

variable {x p q e j m:ℕ}

theorem Tall30.maxprime (v:Tall30 x p e) (hm:11≤m)
    (hz:Z30 x≤2*(m:ℝ)*U30 x) (h:S x≤(e:ℝ)*U30 x) : p≤m^3:=by
  have h1:=v.bounds
  have hu:=v.up
  have hm':(11:ℝ)≤m:=by exact_mod_cast hm
  have hp:(11:ℝ)≤p:=by exact_mod_cast v.large
  have hN:(10:ℝ)*m^2+2*m+1≤(m:ℝ)^3:=by
    have h2:=mul_le_mul_of_nonneg_left hm' (show (0:ℝ)≤(m:ℝ)^2 by positivity)
    nlinarith
  suffices hh:(p:ℝ)≤(m:ℝ)^3 by exact_mod_cast hh
  by_cases he:(e:ℝ)≤5*(m:ℝ)
  · have h2:=mul_le_mul_of_nonneg_left
      (show U30 x≤((e:ℝ)+1)*U30 x-S x by linarith only [h])
      (show 0≤(p:ℝ)-1 by linarith)
    have h4:=(h2.trans_lt v.right.2)
    apply le_of_mul_le_mul_right _ hu
    have h5:=mul_le_mul_of_nonneg_right hN hu.le
    have h6:=mul_le_mul_of_nonneg_left (h1.2.2.1.trans hz) (show 0≤(e:ℝ) by positivity)
    have h7:=h1.2.2.2.trans hz
    have h8:=mul_le_mul_of_nonneg_right he (show 0≤2*(m:ℝ)*U30 x by positivity)
    linarith only [h4,h5,h6,h7,h8]
  · have hw: (5:ℝ)*m*W30 p e ≤ 2*p :=
      (mul_le_mul_of_nonneg_right (le_of_not_ge he) v.wp.le).trans v.width
    have h2 : -(Z30 x)≤(D x:ℝ):=(abs_le.mp h1.1).1
    have h3:=mul_le_mul_of_nonneg_right (neg_le_neg hz |>.trans h2) v.wp.le
    have h4:=mul_le_mul_of_nonneg_right hw hu.le
    have h5:(p:ℝ)*U30 x≤10*m*U30 x:=by linarith only [v.line,h3,h4,hz]
    have h6:(p:ℝ)≤10*m:=le_of_mul_le_mul_right h5 hu
    nlinarith only [h6,hm',hN]

theorem Tall30.near (v:Tall30 x p e) (hm:11≤m)
    (hz:Z30 x≤2*(m:ℝ)*U30 x) (hp:p≤m^3) (he:m^5<e) :
    2*|(p:ℝ)*U30 x-Z30 x|<U30 x:=by
  have hm':(11:ℝ)≤m:=by exact_mod_cast hm
  have hp':(p:ℝ)≤(m:ℝ)^3:=by exact_mod_cast hp
  have he':(m:ℝ)^5<e:=by exact_mod_cast he
  have h2: |(D x:ℝ)| ≤ 2*(m:ℝ)*U30 x:=v.bounds.1.trans hz
  have h3: (p:ℝ)*U30 x-Z30 x= -(D x:ℝ)*W30 p e:=by linarith only [v.line]
  rw [h3,abs_mul,abs_neg,abs_of_pos v.wp]
  have h4:=mul_le_mul_of_nonneg_right h2 v.wp.le
  have hu:=v.up
  have h5:=v.width.trans (mul_le_mul_of_nonneg_left hp' (show (0:ℝ)≤2 by norm_num))
  have h6:8*(m:ℝ)^4<e:=by
    have h7:(8:ℝ)<m:=by linarith only [hm']
    have h8:=mul_lt_mul_of_pos_right h7 (show (0:ℝ)<(m:ℝ)^4 by positivity)
    linarith only [he',h8]
  have h7:4*(m:ℝ)*W30 p e<1:=by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ)≤e by positivity)
    linarith only [h6,mul_le_mul_of_nonneg_left h5 (show (0:ℝ)≤(m:ℝ) by positivity)]
  linarith only [h4,mul_lt_mul_of_pos_right h7 hu]

theorem nearunique30 {u z:ℝ} (hu:0<u) (h1:2*|(p:ℝ)*u-z|<u) (h2:2*|(q:ℝ)*u-z|<u) :
    p=q:=by
  have h3:=le_abs_self ((p:ℝ)*u-z)
  have h4:=neg_le_abs ((p:ℝ)*u-z)
  have h5:=le_abs_self ((q:ℝ)*u-z)
  have h6:=neg_le_abs ((q:ℝ)*u-z)
  rcases lt_trichotomy p q with h|h|h
  · have hh:(p:ℝ)+1≤q:=by exact_mod_cast h
    linarith only [h1,h2,h4,h5,mul_le_mul_of_nonneg_right hh hu.le]
  · exact h
  · have hh:(q:ℝ)+1≤p:=by exact_mod_cast h
    linarith only [h1,h2,h3,h6,mul_le_mul_of_nonneg_right hh hu.le]


end

/-! ### Det -/
section
set_option maxHeartbeats 3200000

def num30 (p:ℕ) : ℤ := (p:ℤ)*(p-1)
noncomputable def determinant30 (a b c A B C:ℝ) := (b-c)*A+(c-a)*B+(a-b)*C

structure Core30 (x m p e:ℕ) : Prop extends Tall30 x p e where
  hm : 11≤m
  low : m≤p
  boundp : p≤m^3
  bounde : e≤m^5

variable {x m p q r e f g:ℕ}

theorem Core30.block (v:Core30 x m p e) : (den30 p e:ℝ)≤(m:ℝ)^8:=by
  have h1:(e:ℝ)≤(m:ℝ)^5:=by exact_mod_cast v.bounde
  have h2:(p:ℝ)≤(m:ℝ)^3:=by exact_mod_cast v.boundp
  have h3:=mul_le_mul h1 h2 (by positivity) (by positivity)
  unfold den30
  push_cast
  have he:0≤(e:ℝ):=by positivity
  linarith only [h3,he]

theorem Core30.delta (v:Core30 x m p e) (w:Core30 x m q f) :
    |(p:ℝ)-q| ≤ (m:ℝ)^3 :=by
  have hp:(p:ℝ)≤(m:ℝ)^3:=by exact_mod_cast v.boundp
  have hq:(q:ℝ)≤(m:ℝ)^3:=by exact_mod_cast w.boundp
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans hp,
    (sub_le_self _ (by positivity)).trans hq⟩

theorem Core30.errbound (v:Core30 x m p e) (w:Core30 x m q f) (u:Core30 x m r g) :
    |((q:ℝ)-r)*(V30 p e-W30 p e)| *(m:ℝ)^26≤2:=by
  have hm:(11:ℝ)≤m:=by exact_mod_cast v.hm
  rw [abs_mul,abs_of_pos (sub_pos.mpr v.small)]
  apply le_trans _ (v.tail v.low)
  have h1:=mul_le_mul_of_nonneg_right (w.delta u) (sub_pos.mpr v.small).le
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0≤(m:ℝ)^26 by positivity)]

theorem Core30.zero (v:Core30 x m p e) (w:Core30 x m q f) (u:Core30 x m r g) :
    determinant30 p q r (W30 p e) (W30 q f) (W30 r g)=0:=by
  unfold determinant30
  apply mul_left_cancel₀ v.ne
  linarith only [congrArg (fun z:ℝ=>((q:ℝ)-r)*z) v.line,
    congrArg (fun z:ℝ=>((r:ℝ)-p)*z) w.line,
    congrArg (fun z:ℝ=>((p:ℝ)-q)*z) u.line]

theorem Core30.tiny (v:Core30 x m p e) (w:Core30 x m q f) (u:Core30 x m r g) :
    |determinant30 p q r (V30 p e) (V30 q f) (V30 r g)| *(m:ℝ)^26≤6:=by
  have h:determinant30 p q r (V30 p e) (V30 q f) (V30 r g) =
      ((q:ℝ)-r)*(V30 p e-W30 p e)+((r:ℝ)-p)*(V30 q f-W30 q f)+
      ((p:ℝ)-q)*(V30 r g-W30 r g):=by
    have h1:=v.zero w u
    unfold determinant30 at *
    linarith only [h1]
  rw [h]
  have h2:∀a b c:ℝ,|a+b+c|≤|a|+|b|+|c|:=by
    intro a b c
    exact (abs_add_le _ _).trans (by gcongr;exact abs_add_le _ _)
  apply (mul_le_mul_of_nonneg_right (h2 _ _ _) (by positivity)).trans
  rw [add_mul,add_mul]
  linarith only [v.errbound w u,w.errbound u v,u.errbound v w]

def detInt30 (p q r e f g:ℕ) : ℤ :=
   ((q:ℤ)-r)*num30 p*den30 q f*den30 r g+
   ((r:ℤ)-p)*num30 q*den30 r g*den30 p e+
   ((p:ℤ)-q)*num30 r*den30 p e*den30 q f

theorem numcancel30 (v:Core30 x m p e) : V30 p e*den30 p e=(num30 p:ℝ):=by
  unfold V30 num30
  rw [div_mul_cancel₀ _ v.dp.ne']
  push_cast; rfl

theorem Core30.integral (v:Core30 x m p e) (w:Core30 x m q f) (u:Core30 x m r g) :
    determinant30 p q r (V30 p e) (V30 q f) (V30 r g) *
      ((den30 p e:ℝ)*den30 q f*den30 r g) = detInt30 p q r e f g:=by
  unfold detInt30 determinant30
  push_cast
  rw [←numcancel30 v,←numcancel30 w,←numcancel30 u]
  ring

theorem Core30.collinear (v:Core30 x m p e) (w:Core30 x m q f) (u:Core30 x m r g) :
    determinant30 p q r (V30 p e) (V30 q f) (V30 r g)=0:=by
  have hd:=mul_pos (mul_pos v.dp w.dp) u.dp
  by_contra hn
  have hi:detInt30 p q r e f g≠0:=by
    intro he
    have h0:=v.integral w u
    rw [he,Int.cast_zero] at h0
    exact mul_ne_zero hn hd.ne' h0
  have h1:(1:ℝ)≤|(detInt30 p q r e f g:ℝ)|:=by
    exact_mod_cast (show (1:ℤ)≤|detInt30 p q r e f g| by have h:=abs_pos.mpr hi;omega)
  rw [←v.integral w u,abs_mul,abs_of_pos hd] at h1
  have h2: (den30 p e:ℝ)*den30 q f*den30 r g ≤ (m:ℝ)^24:=by
    have h3:=mul_le_mul (mul_le_mul v.block w.block w.dp.le (by positivity))
      u.block u.dp.le (by positivity)
    linarith only [h3]
  have h4:=h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have hm:(11:ℝ)≤m:=by exact_mod_cast v.hm
  have h5:6<(m:ℝ)^2:=by nlinarith
  linarith only [v.tiny w u,h5,mul_le_mul_of_nonneg_right h4 (show 0≤(m:ℝ)^2 by positivity)]


end

/-! ### On -/
section
set_option maxHeartbeats 3200000

variable {x p e:ℕ}

theorem Tall30.onCurve (v:Tall30 x p e) {a b c d:ℝ}
    (hv:line30 a b p=V30 p e) (hw:line30 c d p=W30 p e) :
    (p:ℝ)∈domain30 a b c d ∧ curve30 a b c d p=0:=by
  have hp:(1:ℝ)<p:=by exact_mod_cast v.hp.one_lt
  have hp1:=sub_pos.mpr hp
  have hp0:0<(p:ℝ):=by linarith
  have h1:=sub_pos.mpr v.small
  have h2:=v.wp
  have h3:0<W30 p e+p-1:=by linarith only [h2,hp]
  have h4:=v.wp.trans v.small
  refine ⟨⟨hp,by rw [hw];exact h2,by rw [hw,hv];exact v.small⟩,?_⟩
  have hlog:=congrArg Real.log v.equation
  rw [Real.log_mul (mul_pos (pow_pos hp0 _) h1).ne' hp1.ne',
      Real.log_mul (pow_pos hp0 _).ne' h1.ne',Real.log_mul h3.ne' h4.ne',
      Real.log_pow] at hlog
  unfold curve30
  rw [hv,hw,v.exponent]
  push_cast at hlog
  linarith only [hlog]

theorem fit30 {p q r P Q R:ℝ} (hpq:p≠q)
    (hh:(q-r)*P+(r-p)*Q+(p-q)*R=0) :
    line30 ((P-Q)/(p-q)) (P-((P-Q)/(p-q))*p) r=R := by
  have hn:=sub_ne_zero.mpr hpq
  unfold line30
  field_simp
  linarith only [hh]


end

/-! ### Count -/
section
set_option maxHeartbeats 3200000

variable {x m:ℕ} {E:ℕ→ℕ} {T:Finset ℕ}

theorem coreBound30 (ht:∀p∈T,Core30 x m p (E p)) : T.card≤12:=by
  classical
  by_cases hp:T.card≤1
  · omega
  have h0:1<T.card:=lt_of_not_ge hp
  obtain ⟨p,hp,q,hq,hn⟩:=Finset.one_lt_card.mp h0
  have hpq:(p:ℝ)≠(q:ℝ):=by exact_mod_cast hn
  let a:=(V30 p (E p)-V30 q (E q))/((p:ℝ)-q)
  let b:=V30 p (E p)-a*p
  let c:=(W30 p (E p)-W30 q (E q))/((p:ℝ)-q)
  let d:=W30 p (E p)-c*p
  have hI:Set.InjOn (fun p:ℕ=>(p:ℝ)) ↑T:=by
    intro a ha b hb h
    change (a:ℝ)=(b:ℝ) at h
    exact_mod_cast h
  rw [←Finset.card_image_of_injOn hI]
  apply curveBound30 (a:=a) (b:=b) (c:=c) (d:=d)
  intro t ht0
  obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp ht0
  exact (ht r hr).onCurve (fit30 hpq ((ht p hp).collinear (ht q hq) (ht r hr)))
    (fit30 hpq ((ht p hp).zero (ht q hq) (ht r hr)))

theorem split30 {α:Type} {T:Finset α} (Q:α→Prop) [DecidablePred Q] {m n:ℕ}
    (hT:(T.filter Q).card≤m) (hR:(T.filter fun t=>¬Q t).card≤n) :
    T.card≤m+n:=by
  have h:=Finset.card_filter_add_card_filter_not (s:=T) Q
  omega

theorem allTall30 (ht:∀p∈T, Tall30 x p (E p)) : T.card≤14:=by
  classical
  by_cases h:T.Nonempty
  · obtain ⟨m,hmt,hmin⟩:=T.exists_min_image (fun p=>p) h
    have hm:11≤m:=(ht m hmt).large
    have hz:Z30 x≤2*(m:ℝ)*U30 x:=(ht m hmt).scale
    let Q:=fun p:ℕ=>(E p:ℝ)*U30 x<S x
    apply split30 Q (m:=1) (n:=13)
    · apply Finset.card_le_one.mpr
      intro p hp q hq
      obtain ⟨h1,h2⟩:=mem_filter.mp hp
      obtain ⟨h3,h4⟩:=mem_filter.mp hq
      dsimp [Q] at h2 h4
      have ve:=ht p h1
      have vf:=ht q h3
      have h5:E p=E q:=by
        rcases lt_trichotomy (E p) (E q) with h|h|h
        · have hh:(E p:ℝ)+1≤E q:=by exact_mod_cast h
          linarith only [mul_le_mul_of_nonneg_right hh ve.up.le,ve.right.1,h4]
        · exact h
        · have hh:(E q:ℝ)+1≤E p:=by exact_mod_cast h
          linarith only [mul_le_mul_of_nonneg_right hh ve.up.le,vf.right.1,h2]
      rw [h5] at ve
      exact ve.uniqueP vf.toClosure30
    · let R:=fun p:ℕ=>m^5<E p
      apply split30 R (m:=1) (n:=12)
      · have ht1:∀p∈((T.filter fun t=>¬Q t).filter R),2*|(p:ℝ)*U30 x-Z30 x|<U30 x:=by
          intro p hp
          obtain ⟨h1,h2⟩:=mem_filter.mp hp
          obtain ⟨h3,h4⟩:=mem_filter.mp h1
          exact (ht p h3).near hm hz ((ht p h3).maxprime hm hz (le_of_not_gt h4)) h2
        exact Finset.card_le_one.mpr fun p hp q hq=>
          nearunique30 (ht m hmt).up (ht1 p hp) (ht1 q hq)
      · apply coreBound30 (m:=m) (x:=x) (E:=E)
        intro p hp
        obtain ⟨h1,h2⟩:=mem_filter.mp hp
        obtain ⟨h3,h4⟩:=mem_filter.mp h1
        exact ⟨ht p h3,hm,hmin p h3,(ht p h3).maxprime hm hz (le_of_not_gt h4),
          le_of_not_gt h2⟩
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem extensions30 (ht:∀p∈T, Closure30 x p (E p)) : T.card≤47:=by
  classical
  apply split30 (fun p=>p<11) (m:=4) (n:=43)
  · apply le_trans (Finset.card_le_card (t:={2,3,5,7}) ?_) (by decide)
    intro p hp
    obtain ⟨h1,h2⟩:=mem_filter.mp hp
    exact (show ∀p:ℕ,p<11→p.Prime→p∈({2,3,5,7}:Finset ℕ) by decide) p h2 (ht p h1).hp
  · apply split30 (fun p=>E p<30) (m:=29) (n:=14)
    · apply le_trans (Finset.card_le_card_of_injOn (t:=Finset.Icc 1 29) E ?_ ?_) (by decide)
      · intro p hp
        obtain ⟨h1,h2⟩:=mem_filter.mp hp
        have h3:=(ht p (mem_filter.mp h1).1).he
        exact Finset.mem_Icc.mpr ⟨h3,by omega⟩
      · intro p hp q hq he
        have h1:=(ht p (mem_filter.mp (mem_filter.mp hp).1).1)
        have h2:=(ht q (mem_filter.mp (mem_filter.mp hq).1).1)
        rw [he] at h1
        exact h1.uniqueP h2
    · apply allTall30 (x:=x) (E:=E)
      intro p hp
      obtain ⟨h1,h2⟩:=mem_filter.mp hp
      obtain ⟨h3,h4⟩:=mem_filter.mp h1
      exact ⟨ht p h3,le_of_not_gt h4,le_of_not_gt h2⟩

theorem pairBound30 {A:Finset (ℕ×ℕ)} (h:∀z∈A,Closure30 x z.1 z.2) :
    A.card≤47:=by
  classical
  have hi:Set.InjOn (Prod.fst : ℕ×ℕ → ℕ) (A : Set (ℕ×ℕ)):=by
    rintro ⟨p,e⟩ hp ⟨q,i⟩ hq he
    change p=q at he
    subst q
    have he':e=i:=(h (p,e) hp).uniqueE (h (p,i) hq)
    rw [he']
  have hg:∀p∈A.image Prod.fst, ∃e:ℕ,Closure30 x p e:=by
    intro p hp
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hp
    exact ⟨z.2,h z hz⟩
  choose! E he using hg
  rw [←Finset.card_image_of_injOn hi]
  exact extensions30 he

theorem primePowerExtensions30 (x:ℕ) (hx:1<x) :
    ∃A:Finset (ℕ×ℕ), A.card≤47 ∧ ∀p e:ℕ, (p,e)∈A ↔
      p.Prime ∧ 0<e ∧ p.Coprime x ∧ a (x*p^e)=(σ 1 (x*p^e):ℤ):=by
  classical
  let Z:Set (ℕ×ℕ):={z|Closure30 x z.1 z.2}
  have hf:Z.Finite:=by
    by_contra hn
    obtain ⟨T,ht,he⟩:=Set.Infinite.exists_subset_card_eq (show Z.Infinite from hn) 48
    have h1:=pairBound30 (A:=T) (x:=x) (fun z hz=>ht hz)
    omega
  refine ⟨hf.toFinset,pairBound30 (x:=x)
    (fun z hz=>hf.mem_toFinset.mp hz),?_⟩
  intro p e
  rw [hf.mem_toFinset]
  change Closure30 x p e ↔ _
  exact ⟨fun v=>⟨v.hp,v.he,v.cop,v.hit⟩,
      fun h=>⟨hx,h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩


end

/-! ## Dependency checks -/

#print axioms first_twenty
#print axioms F_decompose
#print axioms all_divisors
#print axioms D_eq
#print axioms H_pos
#print axioms P_mul
#print axioms S_mul
#print axioms F_mul
#print axioms P_pp
#print axioms S_step
#print axioms F_step
#print axioms L_pp
#print axioms S_le_P
#print axioms L_pos
#print axioms S_geom
#print axioms H_coeff
#print axioms P_le_F
#print axioms s5_pos
#print axioms fs5
#print axioms f5_pos
#print axioms P_pp_pos
#print axioms sigma_base6
#print axioms equation19
#print axioms prime_ray20
#print axioms S_pp_lower20
#print axioms det_step20
#print axioms det_pos20
#print axioms two_implies_all20
#print axioms fp5_exponent20
#print axioms tau_prime_forces_ratio20
#print axioms tau5_extract20
#print axioms two_solutions_only_dyadic20
#print axioms gap_eq23
#print axioms recover29
#print axioms rolle30
#print axioms rollLog30
#print axioms rollLogAgain30
#print axioms polyLogBound30
#print axioms affine30
#print axioms connected30
#print axioms derLine30
#print axioms derCurve30
#print axioms degreeA30
#print axioms degreeB30
#print axioms nonzeroA30
#print axioms ratePoly30
#print axioms curveBound30
#print axioms Closure30.hx0
#print axioms Closure30.symm
#print axioms Closure30.ne
#print axioms Closure30.uniqueE
#print axioms Closure30.box
#print axioms Closure30.uniqueP
#print axioms Closure30.right
#print axioms Closure30.up
#print axioms Closure30.bounds
#print axioms Closure30.hpH
#print axioms Closure30.wp
#print axioms Closure30.line
#print axioms tip30
#print axioms Tall30.dpos
#print axioms Tall30.dp
#print axioms Tall30.error
#print axioms Tall30.small
#print axioms Tall30.width
#print axioms Tall30.tail
#print axioms Tall30.scale
#print axioms Tall30.equation
#print axioms Tall30.exponent
#print axioms Tall30.maxprime
#print axioms Tall30.near
#print axioms nearunique30
#print axioms Core30.block
#print axioms Core30.delta
#print axioms Core30.errbound
#print axioms Core30.zero
#print axioms Core30.tiny
#print axioms numcancel30
#print axioms Core30.integral
#print axioms Core30.collinear
#print axioms Tall30.onCurve
#print axioms fit30
#print axioms coreBound30
#print axioms split30
#print axioms allTall30
#print axioms extensions30
#print axioms pairBound30
#print axioms primePowerExtensions30

end OeisA245212
