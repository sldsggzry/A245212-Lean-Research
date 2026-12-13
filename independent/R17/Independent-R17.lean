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

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# OEIS A245212 — structural partial results, not a solution of the conjecture

The definition `a` below is copied verbatim from the Google Formal Conjectures
file FormalConjectures/OEIS/245212.lean, commit
e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322. The imports, notation, and results
below are standalone Mathlib code. No dependency on the upstream open theorem.
For reference only, the original unrestricted statement remains open:
theorem conjecture (n : ℕ) (h : 0 < n) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k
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

set_option maxHeartbeats 1800000

/-- A kernel check of the first twenty OEIS entries, not a floating-point or VM test. -/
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

/-- A prime-power identity that does not require division or a geometric-series limit. -/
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

theorem S_two (k : ℕ) : S (2^k) = 2^(k+1) - 1 := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [S_step prime_two, ih]
    norm_num
    ring

theorem F_two (k : ℕ) : F (2^k) = (k+1 : ℤ)*2^(k+1) - (2^(k+1) - 1) := by
  have h := L_pp prime_two k
  unfold L H at h
  rw [S_two, P_pp prime_two] at h
  norm_num at h
  simp only [pow_succ] at h ⊢
  linarith only [h]

/-- Exact signed defect on a full 2-adic ray. -/
theorem ray (k : ℕ) {m : ℕ} (hm : Odd m) :
    D (2^k*m) = (2^(k+1)-1) * L m - (k+1 : ℤ)*2^(k+1) * H m := by
  have h := (Nat.coprime_two_left.mpr hm).pow_left k
  have mp : 0 < m := by rw [Nat.odd_iff] at hm; omega
  rw [D_eq (by positivity), P_mul h, F_mul h, S_mul h, S_two, F_two, P_pp prime_two]
  norm_num
  unfold L H
  ring

theorem power_of_two (k : ℕ) : a (2^k) = (σ 1 (2^k) : ℤ) := by
  have h := ray k (m := 1) (by decide)
  simpa [D, L, H, F, P, S, sub_eq_zero] using h

/-- The entire right-to-left implication of the Google problem. -/
theorem sufficiency {n : ℕ} (h : ∃ k : ℕ, n = 2^k) :
    a n = (σ 1 n : ℤ) := by
  obtain ⟨k, rfl⟩ := h
  exact power_of_two k


/- The following preliminary lemmas are retained from the R26 standalone handoff. -/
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

theorem S_geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℤ)-1)*S (p^e) = (p:ℤ)^(e+1)-1 := by
  induction e with
  | zero => simp [S]
  | succ e ih =>
    rw [S_step hp, pow_succ (p:ℤ) (e+1)]
    linarith only [ih]

theorem P_le_F {n : ℕ} (hn : 0 < n) : P n ≤ F n := by
  rw [F_decompose hn]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => by unfold P; positivity))

theorem support_pos {m p : ℕ} (hp : p ∈ m.primeFactors) : 0 < m.factorization p := by
  obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp hp
  apply Nat.pos_of_ne_zero
  intro h
  rw [Nat.factorization_eq_zero_iff] at h
  simp [pr,dv,ne] at h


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

theorem p5_pos {b : ℕ} (hb : 0<b) : 0 < P b := (s5_pos hb).trans_le (S_le_P b)

/-! ### An absolute bound for the abundancy of every solution -/

theorem fp5_average {p : ℕ} (hp : p.Prime) (e : ℕ) :
    P (p^e) + ((e:ℤ)+1)*S (p^e) ≤ 2*F (p^e) := by
  induction e with
  | zero => norm_num [S,F,P]
  | succ e ih =>
    rw [S_step hp,F_step hp,P_pp hp]
    push_cast
    linarith only [ih,S_le_P (p^e)]

/-- The weighted divisor average controls the ordinary divisor average.
The multiplicative form is valid on every positive integer, without
assuming the OEIS equality. -/
theorem abundancy_square5 {n : ℕ} (hn : 0<n) : S n * (P n)^2 ≤ (n:ℤ)*(F n)^2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [S,F,P]
  | prime_pow p e hp he =>
    have hi := mul_le_mul_of_nonneg_right (fp5_average hp e) (P_pp_pos hp e).le
    have hs : ((e:ℤ)+1)*S (p^e)*P (p^e) ≤ (F (p^e))^2 := by
      linarith only [hi,sq_nonneg (F (p^e)-P (p^e))]
    have hx : (0:ℤ)<p := by exact_mod_cast hp.pos
    have hz := mul_le_mul_of_nonneg_left hs (show 0≤(p:ℤ)^e by positivity)
    rw [P_pp hp] at hz ⊢
    push_cast
    linarith only [hz]
  | coprime x y hx hy hc ix iy =>
    have s := s5_pos (show 0<y by omega)
    have hi := mul_le_mul (ix (by omega)) (iy (by omega))
      (show 0 ≤ S y * P y^2 by positivity) (show 0 ≤ (x:ℤ)*F x^2 by positivity)
    rw [S_mul hc,P_mul hc,F_mul hc,Nat.cast_mul]
    linarith only [hi]

theorem solution_abundancy5 {n : ℕ} (hn : 0<n) (ha : a n = (σ 1 n : ℤ)) :
    S n < 4*(n:ℤ) := by
  have hd : D n = 0 := sub_eq_zero.mpr ha
  rw [D_eq hn] at hd
  have hs := s5_pos hn
  have hf := f5_pos hn
  have hp := p5_pos hn
  have hh : (F n)^2 < 4*(P n)^2 := by
    nlinarith only [hd,hs,hf,hp]
  have hi := (abundancy_square5 hn).trans_lt
    (mul_lt_mul_of_pos_left hh (show 0<(n:ℤ) by exact_mod_cast hn))
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (P n))
  linarith only [hi]


theorem sigma_base6 {n : ℕ} (hn : 0<n) : (n:ℤ) ≤ S n := by
  rw [S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum]
  exact Finset.single_le_sum (f:=fun i : ℕ => (i:ℤ)) (fun i _ => Int.natCast_nonneg i)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩)

/-! ### Support -/
set_option maxHeartbeats 3200000

def SupportSum19 (g : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ p ∈ m.primeFactors, g p (m.factorization p)

theorem SupportSum19.mul (g : ℕ → ℕ → ℕ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    SupportSum19 g (x*y) = SupportSum19 g x + SupportSum19 g y := by
  unfold SupportSum19
  rw [Nat.primeFactors_mul hx.ne' hy.ne', Finset.sum_union hc.disjoint_primeFactors]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ y from fun hd =>
          Finset.disjoint_left.mp hc.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hy.ne'⟩)), add_zero]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ x from fun hd =>
          Finset.disjoint_left.mp hc.symm.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hx.ne'⟩)), zero_add]

theorem SupportSum19.pp (g : ℕ → ℕ → ℕ) {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    SupportSum19 g (p^e) = g p e := by
  simp only [SupportSum19, Nat.primeFactors_prime_pow he.ne' hp,
    hp.factorization_pow, Finset.sum_singleton, Finsupp.single_eq_same]

namespace IndependentR17

/-! ### Weighted divisor deficit and short prime-power blocks -/
def T (n : ℕ) : ℤ := n.divisors.card
def K (n : ℕ) : ℤ := T n * S n - F n
def c (B n : ℕ) : ℕ := SupportSum19 (fun _ e => if e+1 ≤ B then 1 else 0) n
def r (n : ℕ) : ℕ := n.primeFactors.card
def sparse (B n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, n.factorization p + 1 ≤ B → B < p

theorem T_mul {x y : ℕ} (h : x.Coprime y) : T (x*y) = T x * T y := by
  simp only [T, h.card_divisors_mul, Nat.cast_mul]

theorem T_pp {p : ℕ} (hp : p.Prime) (e : ℕ) : T (p^e) = e + 1 := by
  simp only [T, ← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow hp, Nat.cast_add, Nat.cast_one]

theorem T_pos {n : ℕ} (hn : 0 < n) : 1 ≤ T n := by
  have hv : 0 < n.divisors.card := Finset.card_pos.mpr ⟨n,
    Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩
  unfold T
  omega

theorem P_T (n : ℕ) : P n = n * T n := rfl

theorem K_mul {x y : ℕ} (hc : x.Coprime y) :
    K (x*y) = K x * T y * S y + F x * K y := by
  unfold K
  rw [T_mul hc, S_mul hc, F_mul hc]
  ring

theorem K_pp {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℤ)-1)*K (p^e) = S (p^e) - (e+1:ℤ) := by
  have hl := L_pp hp e
  unfold L H at hl
  rw [P_pp hp] at hl
  have hg := congrArg (fun z : ℤ => (e+1:ℤ)*z) (S_geom hp e)
  simp only [pow_succ] at hg
  rw [K, T_pp hp]
  linarith only [hl, hg]

theorem K_pp_le {p : ℕ} (hp : p.Prime) (e : ℕ) :
    K (p^e) ≤ 2 * (S (p^e) - (↑(p^e : ℕ) : ℤ)) := by
  have hp' : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hg := S_geom hp e
  rw [pow_succ] at hg
  have h := sigma_base6 (show 0 < p^e by exact Nat.pow_pos hp.pos)
  push_cast at h ⊢
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℤ)-1 by omega)
  linarith only [K_pp hp e, hg, Int.natCast_nonneg e,
    mul_nonneg (show 0 ≤ (p:ℤ)-2 by omega) (sub_nonneg.mpr h)]

theorem K_pp_ge {p : ℕ} (hp : p.Prime) (e : ℕ) :
    S (p^e) - (↑(p^e : ℕ) : ℤ) ≤ K (p^e) := by
  induction e with
  | zero => norm_num [S,K,T,F,P]
  | succ e ih =>
    have hk : K (p^(e+1)) = K (p^e) + S (p^e) := by
      unfold K
      rw [T_pp hp,T_pp hp,S_step hp,F_step hp,P_pp hp]
      push_cast
      ring
    rw [hk,S_step hp]
    have h := sigma_base6 (show 0 < p^e by exact Nat.pow_pos hp.pos)
    push_cast at ih h ⊢
    linarith only [ih,h]

theorem K_ge {n : ℕ} (hn : 0 < n) : S n - n ≤ K n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [K,T,S,F,P]
  | prime_pow p e hp he => exact K_pp_ge hp e
  | coprime x y hx hy hc ix iy =>
    have x0 : 0 < x := by omega
    have y0 : 0 < y := by omega
    have h1 := mul_le_mul (ix x0) (T_pos y0) (by decide)
      ((sub_nonneg.mpr (sigma_base6 x0)).trans (ix x0))
    have h2 := mul_le_mul ((sigma_base6 x0).trans (fs5 x0)) (iy y0)
      (sub_nonneg.mpr (sigma_base6 y0)) (f5_pos x0).le
    rw [K_mul hc,S_mul hc,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right h1 (s5_pos y0).le, h2]

theorem K_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ K n :=
  (sub_nonneg.mpr (sigma_base6 hn)).trans (K_ge hn)

theorem strict_sigma {n : ℕ} (hn : 1 < n) : (n:ℤ) < S n := by
  rw [S, ArithmeticFunction.sigma_one_apply, Nat.cast_sum,
      ← Nat.cons_self_properDivisors (show 0 < n by omega).ne', sum_cons]
  exact lt_add_of_pos_right _ (Finset.sum_pos' (fun i _ => Int.natCast_nonneg i)
    ⟨1, Nat.mem_properDivisors.mpr ⟨one_dvd _, hn⟩, by norm_num⟩)


def U (z : ℕ) := S z-(z:ℤ)
def J (h : ℤ) (z : ℕ) := h*K z-T z*U z

theorem U_nonneg {z : ℕ} (hz : 0<z) : 0≤U z := sub_nonneg.mpr (sigma_base6 hz)
theorem U_pos {z : ℕ} (hz : 1<z) : 0<U z := sub_pos.mpr (strict_sigma hz)
theorem T_nonneg (z : ℕ) : 0≤T z := Int.natCast_nonneg _
theorem T_positive {z : ℕ} (hz : 0<z) : 0<T z := T_pos hz
theorem f_max {z : ℕ} (hz : 0<z) : F z ≤ T z*S z := sub_nonneg.mp (K_nonneg hz)

theorem J_mul {x y : ℕ} (hc : x.Coprime y) (h : ℤ) :
    J h (x*y)=J h x*T y*S y+F x*J h y+T y*H x*U y := by
  unfold J U H
  rw [K_mul hc,T_mul hc,S_mul hc,Nat.cast_mul,P_T x]
  ring

theorem J_mul_pos {x y : ℕ} (hx : 1<x) (hy : 1<y) (hc : x.Coprime y) (h : ℤ)
    (hx' : 0≤J h x) (hy' : 0≤J h y) : 0<J h (x*y) := by
  have hx₀ : 0<x := by omega
  have hy₀ : 0<y := by omega
  have hf := f5_pos hx₀
  have hs := s5_pos hy₀
  have hu := U_pos hy
  have hh := H_pos hx
  have ht := T_positive hy₀
  rw [J_mul hc]
  positivity

theorem J_mul_upper {x y : ℕ} (hx : 0<x) (hy : 0<y) (hc : x.Coprime y)
    (h : ℤ) (hy' : 0≤J h y)
    (ux : x*J h x≤T x*(U x)^2) (uy : y*J h y≤T y*(U y)^2) :
    (↑(x*y:ℕ):ℤ)*J h (x*y) ≤ T (x*y)*(U (x*y))^2 := by
  have htx:=T_positive hx
  have hty:=T_positive hy
  have hsx:=s5_pos hx
  have hsy:=s5_pos hy
  have hu:=U_nonneg hx
  have hv:=U_nonneg hy
  have hx' :=Int.natCast_nonneg x
  have hy₀ :=Int.natCast_nonneg y
  have hb : H x ≤ T x*U x := by
    rw [H,P_T,U]
    linarith only [f_max hx]
  have a₁ := mul_le_mul_of_nonneg_right ux (show 0≤(y:ℤ)*T y*S y by positivity)
  have a₂ := mul_le_mul_of_nonneg_left uy (show 0≤(x:ℤ)*T x*S x by positivity)
  have a₃ := mul_le_mul_of_nonneg_right (f_max hx) (show 0≤(x:ℤ)*y*J h y by positivity)
  have a₄ := mul_le_mul_of_nonneg_right hb (show 0≤(x:ℤ)*y*T y*U y by positivity)
  have a₅ : 0≤T x*T y*S x*S y*U x*U y := by positivity
  rw [J_mul hc,T_mul hc]
  unfold U at a₁ a₂ a₄ a₅ ⊢
  rw [S_mul hc,Nat.cast_mul]
  linarith only [a₁,a₂,a₃,a₄,a₅]

theorem J_pp_identity {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℤ)-1)*(K (p^e)-U (p^e))=U (p^e)-e := by
  have hg := S_geom hp e
  rw [pow_succ] at hg
  unfold U
  rw [Nat.cast_pow]
  linarith only [K_pp hp e,hg]

theorem U_pp_growth {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (e:ℤ)≤U (p^e) ∧ (1<e → (e:ℤ)<U (p^e)) := by
  induction e with
  | zero => norm_num [U,S]
  | succ e ih =>
    have h : U (p^(e+1))=S (p^e) := by
      rw [U,S_step hp,Nat.cast_pow];ring
    rw [h,Nat.cast_add,Nat.cast_one]
    have h₀:=pow_pos hp.pos e
    have h₁:=ih.1
    unfold U at h₁
    constructor
    · omega
    · intro he
      have h₂ := Nat.one_lt_pow (by omega : e≠0) hp.one_lt
      omega

theorem J_pp {p e : ℕ} (hp : p.Prime) (_he : 0<e) :
    0≤J (e+1) (p^e) ∧ (1<e → 0<J (e+1) (p^e)) ∧
    ((↑(p^e:ℕ):ℤ)*J (e+1) (p^e) ≤ T (p^e)*(U (p^e))^2) := by
  have hp' : 1<(p:ℤ) := by exact_mod_cast hp.one_lt
  have hy : 0<(p:ℤ)-1 := by omega
  have hb : 0<p^e := pow_pos hp.pos e
  have h₀:=J_pp_identity hp e
  have h₁:=U_pp_growth hp e
  have h₂ : J (e+1) (p^e)=T (p^e)*(K (p^e)-U (p^e)) := by
    rw [J,T_pp hp];ring
  rw [h₂]
  refine ⟨mul_nonneg (T_nonneg _) (sub_nonneg.mpr (K_pp_ge hp _)),?_,?_⟩
  · intro hh
    apply mul_pos (T_positive hb)
    apply pos_of_mul_pos_right _ hy.le
    rw [h₀]
    exact sub_pos.mpr (h₁.2 hh)
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (T_nonneg _)
    apply le_of_mul_le_mul_left _ hy
    have hg : ((p:ℤ)-1)*U (p^e)=(↑(p^e:ℕ):ℤ)-1 := by
      have hm := S_geom hp e
      rw [pow_succ] at hm
      rw [U,Nat.cast_pow]
      linarith only [hm]
    have hu : U (p^e)≤(↑(p^e:ℕ):ℤ)*e := by
      have hh:=S_le_P (p^e)
      rw [P_T,T_pp hp] at hh
      unfold U
      linarith only [hh]
    linarith only [congrArg (fun z : ℤ => (↑(p^e:ℕ):ℤ)*z) h₀,
      congrArg (fun z : ℤ => U (p^e)*z) hg, hu]

def Uniform (h : ℤ) (z : ℕ) : Prop :=
  ∀ p∈z.primeFactors,(z.factorization p:ℤ)+1=h

theorem Uniform.left {h : ℤ} {x y : ℕ} (h₀ : Uniform h (x*y)) (hx : 0<x) (hy : 0<y)
    (hc : x.Coprime y) : Uniform h x := by
  intro p hp
  have hm : p∈(x*y).primeFactors := by
    rw [Nat.primeFactors_mul hx.ne' hy.ne']
    exact Finset.mem_union_left _ hp
  have hn : ¬p∣y := fun hd => Finset.disjoint_left.mp hc.disjoint_primeFactors hp
    (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hy.ne'⟩)
  have hu:=h₀ p hm
  rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, add_zero] at hu
  exact hu

theorem uniform_bounds {h : ℤ} {z : ℕ} (hz : 1<z) (hu : Uniform h z) :
    1<h ∧ h∣T z ∧ 0≤J h z ∧ (¬z.Prime → 0<J h z) ∧
      (z:ℤ)*J h z≤ T z*(U z)^2 := by
  induction z using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e hp he =>
    have hm :=hu p (by simp [Nat.primeFactors_prime_pow he.ne' hp])
    rw [hp.factorization_pow,Finsupp.single_eq_same] at hm
    subst h
    obtain ⟨hj,hj',h₀⟩:=J_pp hp he
    refine ⟨by omega,by rw [T_pp hp],hj,?_,h₀⟩
    intro hn
    apply hj'
    by_contra! he'
    have heq : e=1 := by omega
    rw [heq,pow_one] at hn
    exact hn hp
  | coprime x y hx hy hc ix iy =>
    have hx₀ : 0<x := by omega
    have hy₀ : 0<y := by omega
    obtain ⟨hh,hd,hj,_,h₀⟩:=ix hx (hu.left hx₀ hy₀ hc)
    rw [mul_comm] at hu
    obtain ⟨_,_,hk,_,h₁⟩:=iy hy (hu.left hy₀ hx₀ hc.symm)
    have hp:=J_mul_pos hx hy hc h hj hk
    refine ⟨hh,?_,hp.le,fun _ => hp,J_mul_upper hx₀ hy₀ hc h hk h₀ h₁⟩
    rw [T_mul hc]
    exact dvd_mul_of_dvd_left hd _

theorem paid {z : ℕ} {h s : ℤ} (hh : h∣T z)
    (hs : (z:ℤ)∣s*S z) (hf : (z:ℤ)∣s*F z) :
    h*z∣s*J h z := by
  obtain ⟨a,ha⟩:=hh
  obtain ⟨b,hb⟩:=hs
  obtain ⟨c,hc⟩:=hf
  refine ⟨T z*b-c-a*(b-s),?_⟩
  unfold J K U
  rw [ha]
  calc
    _ = h*(h*a*(s*S z)-s*F z)-h*a*(s*S z-s*z) := by ring
    _ = _ := by rw [hb,hc];ring

theorem square_price {z : ℕ} {h s : ℤ} (hz : 1<z) (hn : ¬z.Prime)
    (hu : Uniform h z) (hs : 0<s) (h₁ : (z:ℤ)∣s*S z) (h₂ : (z:ℤ)∣s*F z) :
    h*(z:ℤ)^2 ≤ s*T z*(U z)^2 := by
  obtain ⟨hh,hd,_,hj,hu'⟩:=uniform_bounds hz hu
  have hp := hj hn
  have h₀:=Int.le_of_dvd (mul_pos hs hp) (paid hd h₁ h₂)
  linarith only [mul_le_mul_of_nonneg_right h₀ (Int.natCast_nonneg z),
    mul_le_mul_of_nonneg_left hu' hs.le]

theorem tilt {z : ℕ} (hz : 0<z) (hf : F z≤2*P z) :
    T z*U z ≤ 3*H z := by
  have hp:=p5_pos hz
  have ha:=abundancy_square5 hz
  rw [P_T] at ha hf hp
  have h₁ := mul_le_mul_of_nonneg_right hf (show 0≤H z from sub_nonneg.mpr (P_le_F hz))
  have hz' : 0<(z:ℤ) := by omega
  rw [H,P_T] at h₁
  rw [H,P_T,U]
  apply le_of_mul_le_mul_left _ hp
  apply le_of_mul_le_mul_left _ hz'
  linarith only [ha, mul_le_mul_of_nonneg_left h₁ hz'.le]

theorem lifted_price {z : ℕ} {h s A B : ℤ} (hz : 1<z) (hn : ¬z.Prime)
    (hu : Uniform h z) (hs : 0<s) (h₁ : (z:ℤ)∣s*S z) (h₂ : (z:ℤ)∣s*F z)
    (hf : F z≤2*P z) (ha : 0<A) (hgap : A*H z<B*z) :
    h*T z*A^2 < 9*s*B^2 := by
  have hz₀ : 0<z := by omega
  have ht:=T_positive hz₀
  have hu':=U_pos hz
  have hz' : 0<(z:ℤ) := by omega
  have h₀:=square_price hz hn hu hs h₁ h₂
  have hle := mul_le_mul_of_nonneg_left (tilt hz₀ hf) ha.le
  have hlt : A*T z*U z<3*B*z := by linarith only [hle,hgap]
  have hsq:= mul_self_lt_mul_self (show 0≤A*T z*U z by positivity) hlt
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (z:ℤ))
  linarith only [mul_lt_mul_of_pos_left hsq hs,
    mul_le_mul_of_nonneg_right h₀ (show 0≤T z*A^2 by positivity)]

def Resonance (p e x z : ℕ) : Prop :=
  let y : ℤ := (p:ℤ)-1
  let j : ℤ := (e:ℤ)+1
  p*T z*(y*j-1)*F x+p*y*S x=2*y^2*j*T z*P x

theorem lines {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℤ)-1)^2*F (p^e) = (((p:ℤ)-1)*(e+1)-1)*p*(p:ℤ)^e+1 ∧
    ((p:ℤ)-1)^2*S (p^e) = ((p:ℤ)-1)*(p*(p:ℤ)^e-1) := by
  have hg:= S_geom hp e
  rw [pow_succ] at hg
  have hl:=L_pp hp e
  unfold H L at hl
  rw [P_pp hp e] at hl
  constructor
  · linarith only [hg,congrArg (fun n : ℤ => ((p:ℤ)-1)*n) hl]
  · linarith only [congrArg (fun n : ℤ => ((p:ℤ)-1)*n) hg]

theorem core_error {p e x z : ℕ} (hp : p.Prime) (hr : Resonance p e x z) :
    ((p:ℤ)-1)^2*(F x*F (p^e)*T z+S x*S (p^e)-2*P x*P (p^e)*T z)
      = F x*T z-((p:ℤ)-1)*S x := by
  unfold Resonance at hr
  dsimp only at hr
  obtain ⟨ha,hb⟩:=lines hp e
  rw [P_pp hp e]
  linarith only [congrArg (fun w : ℤ => w*(p:ℤ)^e) hr,
    congrArg (fun w : ℤ => F x*T z*w) ha,congrArg (fun w : ℤ => S x*w) hb]

theorem resonance_gap {p e x z : ℕ} (hp : p.Prime) (hr : Resonance p e x z)
    (hx : 0<x) (hz : 0<z)
    (h : F x*F (p^e)*F z+S x*S (p^e)*S z=2*P x*P (p^e)*P z) :
    (((p:ℤ)-1)*F x*F (p^e))*H z<S x*z := by
  have he:=core_error hp hr
  have h₁ : 0<(p:ℤ)-1 := by have h₀:=hp.one_lt;omega
  have h₂ := U_nonneg hz
  have h₃ := s5_pos hx
  have h₄ := s5_pos (pow_pos hp.pos e)
  have h₅ : 0< F x*T z*z := mul_pos (mul_pos (f5_pos hx) (T_positive hz)) (by exact_mod_cast hz)
  have h₆ : 0≤((p:ℤ)-1)^2*S x*S (p^e)*U z := by positivity
  rw [P_T z] at h
  rw [H,P_T]
  unfold U at h₆
  apply lt_of_mul_lt_mul_left _ h₁.le
  linarith only [h₅,h₆,congrArg (fun w : ℤ => w*z) he,
    congrArg (fun w : ℤ => ((p:ℤ)-1)^2*w) h]

theorem resonance_price {n p e x z : ℕ} {h s : ℤ}
    (hp : p.Prime) (hx : 0<x) (hz : 1<z) (hn : ¬z.Prime)
    (hu : Uniform h z) (hs : 0<s) (h₁ : (z:ℤ)∣s*S z) (h₂ : (z:ℤ)∣s*F z)
    (hc : x.Coprime (p^e*z)) (hd : (p^e).Coprime z) (he : n=x*(p^e*z))
    (ha : a n=(σ 1 n:ℤ)) (hr : Resonance p e x z) :
    h*T z*(((p:ℤ)-1)*F x*F (p^e))^2 < 9*s*(S x)^2 := by
  subst n
  have hz₀ : 0<z := by omega
  have hb:=pow_pos hp.pos e
  have hn₀:=Nat.mul_pos hx (Nat.mul_pos hb hz₀)
  have hm : D (x*(p^e*z))=0 := sub_eq_zero.mpr ha
  rw [D_eq hn₀,F_mul hc,S_mul hc,P_mul hc,F_mul hd,S_mul hd,P_mul hd] at hm
  have hit : F x*F (p^e)*F z+S x*S (p^e)*S z=2*P x*P (p^e)*P z := by
    linarith only [hm]
  have hgap:=resonance_gap hp hr hx hz₀ hit
  have h₀ : 0<(p:ℤ)-1 := by have h₃:=hp.one_lt;omega
  have hfx:=f5_pos hx
  have hfb:=f5_pos hb
  apply lifted_price hz hn hu hs h₁ h₂ _ (by positivity) hgap
  have hp₀ := mul_pos (p5_pos hx) (p5_pos hb)
  have hl:=mul_le_mul (P_le_F hx) (P_le_F hb) (p5_pos hb).le hfx.le
  have hu' := mul_le_mul_of_nonneg_right hl (f5_pos hz₀).le
  have hpos := mul_pos (mul_pos (s5_pos hx) (s5_pos hb)) (s5_pos hz₀)
  apply le_of_mul_le_mul_left _ hp₀
  linarith only [hit,hu',hpos]

end IndependentR17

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
#print axioms S_two
#print axioms F_two
#print axioms ray
#print axioms power_of_two
#print axioms sufficiency
#print axioms S_le_P
#print axioms S_geom
#print axioms P_le_F
#print axioms support_pos
#print axioms s5_pos
#print axioms fs5
#print axioms f5_pos
#print axioms P_pp_pos
#print axioms p5_pos
#print axioms fp5_average
#print axioms abundancy_square5
#print axioms solution_abundancy5
#print axioms sigma_base6
#print axioms SupportSum19.mul
#print axioms SupportSum19.pp
#print axioms IndependentR17.T_mul
#print axioms IndependentR17.T_pp
#print axioms IndependentR17.T_pos
#print axioms IndependentR17.P_T
#print axioms IndependentR17.K_mul
#print axioms IndependentR17.K_pp
#print axioms IndependentR17.K_pp_le
#print axioms IndependentR17.K_pp_ge
#print axioms IndependentR17.K_ge
#print axioms IndependentR17.K_nonneg
#print axioms IndependentR17.strict_sigma
#print axioms IndependentR17.U_nonneg
#print axioms IndependentR17.U_pos
#print axioms IndependentR17.T_nonneg
#print axioms IndependentR17.T_positive
#print axioms IndependentR17.f_max
#print axioms IndependentR17.J_mul
#print axioms IndependentR17.J_mul_pos
#print axioms IndependentR17.J_mul_upper
#print axioms IndependentR17.J_pp_identity
#print axioms IndependentR17.U_pp_growth
#print axioms IndependentR17.J_pp
#print axioms IndependentR17.Uniform.left
#print axioms IndependentR17.uniform_bounds
#print axioms IndependentR17.paid
#print axioms IndependentR17.square_price
#print axioms IndependentR17.tilt
#print axioms IndependentR17.lifted_price
#print axioms IndependentR17.lines
#print axioms IndependentR17.core_error
#print axioms IndependentR17.resonance_gap
#print axioms IndependentR17.resonance_price

end OeisA245212
