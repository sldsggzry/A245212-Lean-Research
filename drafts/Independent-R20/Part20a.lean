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

namespace IndependentR20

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

theorem c_mul {x y : ℕ} (B : ℕ) (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    c B (x*y) = c B x + c B y := SupportSum19.mul _ hx hy hc

theorem c_pp {p e : ℕ} (B : ℕ) (hp : p.Prime) (he : 0 < e) :
    c B (p^e) = if e+1 ≤ B then 1 else 0 := SupportSum19.pp _ hp he

theorem r_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    r (x*y) = r x + r y := by
  rw [r,r,r,Nat.primeFactors_mul hx.ne' hy.ne',Finset.card_union_of_disjoint hc.disjoint_primeFactors]

theorem r_pp {p e : ℕ} (hp : p.Prime) (he : 0 < e) : r (p^e) = 1 := by
  simp only [r,Nat.primeFactors_prime_pow he.ne' hp,Finset.card_singleton]

theorem c_mono {B C : ℕ} (n : ℕ) (h : B ≤ C) : c B n ≤ c C n := by
  unfold c SupportSum19
  apply Finset.sum_le_sum
  intro p _
  dsimp only
  split_ifs <;> omega

theorem sparse_left {B x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (h : sparse B (x*y)) : sparse B x := by
  intro p hp he
  apply h p (by rw [Nat.primeFactors_mul hx.ne' hy.ne']; exact Finset.mem_union_left _ hp)
  rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ y from fun hd =>
        Finset.disjoint_left.mp hc.disjoint_primeFactors hp
          (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hy.ne'⟩)), add_zero]
  exact he

/-- A block whose length exceeds the cutoff makes the divisor count large. -/
theorem T_large {B n : ℕ} (hn : 0 < n) (h : c B n < r n) : (B:ℤ) < T n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [r] at h
  | prime_pow p e hp he =>
    rw [c_pp B hp he,r_pp hp he] at h
    rw [T_pp hp]
    split_ifs at h <;> omega
  | coprime x y hx hy hc ix iy =>
    have x0 : 0 < x := by omega
    have y0 : 0 < y := by omega
    rw [c_mul B x0 y0 hc,r_mul x0 y0 hc] at h
    rw [T_mul hc]
    by_cases h₁ : c B x < r x
    · exact (ix x0 h₁).trans_le (le_mul_of_one_le_right (by have := T_pos x0; omega) (T_pos y0))
    · exact (iy y0 (by omega)).trans_le (le_mul_of_one_le_left (by have := T_pos y0; omega) (T_pos x0))

theorem K_join {B x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (h₁ : B * (S x - x) ≤ K x * T y)
    (h₂ : B * (S y - y) ≤ T x * K y) :
    B * (S (x*y) - (↑(x*y:ℕ):ℤ)) ≤ K (x*y) := by
  rw [S_mul hc,K_mul hc,Nat.cast_mul]
  have h₃ := mul_le_mul_of_nonneg_right (P_le_F hx) (K_nonneg hy)
  rw [P_T] at h₃
  linarith only [mul_le_mul_of_nonneg_right h₁ (s5_pos hy).le,
    mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg x),h₃]

/-- Two independent long blocks amplify the entire unweighted deficit. -/
theorem K_large {B n : ℕ} (hn : 0 < n) (h : c B n + 2 ≤ r n) :
    B * (S n - n) ≤ K n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [r] at h
  | prime_pow p e hp he =>
    rw [r_pp hp he] at h
    omega
  | coprime x y hx hy hc ix iy =>
    have x0 : 0 < x := by omega
    have y0 : 0 < y := by omega
    rw [c_mul B x0 y0 hc,r_mul x0 y0 hc] at h
    apply K_join (B:=B) x0 y0 hc
    · by_cases h₁ : c B y < r y
      · rw [mul_comm (B:ℤ)]
        exact mul_le_mul (K_ge x0) (T_large y0 h₁).le (Int.natCast_nonneg B) (K_nonneg x0)
      · exact (ix x0 (by omega)).trans (le_mul_of_one_le_right (K_nonneg x0) (T_pos y0))
    · by_cases h₁ : c B x < r x
      · exact mul_le_mul (T_large x0 h₁).le (K_ge y0) (sub_nonneg.mpr (sigma_base6 y0))
          (by have := T_pos x0; omega)
      · exact (iy y0 (by omega)).trans (le_mul_of_one_le_left (K_nonneg y0) (T_pos x0))

/-- Upper bound on the deficit in the absence of a simultaneously short and small block. -/
theorem K_upper {B n : ℕ} (hn : 0 < n) (h : sparse B n) :
    (B:ℤ) * n * K n ≤ T n * S n * (c B n * (n:ℤ) + 2*(S n - n)) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [K,T,S,F,P,c,SupportSum19]
  | prime_pow p e hp he =>
    have hi : 0 ≤ S (p^e) - (↑(p^e:ℕ):ℤ) := sub_nonneg.mpr (sigma_base6 hn)
    have hs := s5_pos hn
    have ht := T_pos hn
    have ht' : 0 ≤ T (p^e) := by omega
    have hk := K_nonneg hn
    rw [c_pp B hp he]
    split_ifs with hl
    · have hb := h p (by simp [Nat.primeFactors_prime_pow he.ne' hp]) (by
        simpa only [hp.factorization_pow,Finsupp.single_eq_same] using hl)
      have h₁ := mul_le_mul_of_nonneg_right (show (B:ℤ) ≤ (p:ℤ)-1 by omega) hk
      rw [K_pp hp e] at h₁
      have h₂ : (B:ℤ)*K (p^e) ≤ T (p^e)*S (p^e) := by
        exact (show (B:ℤ)*K (p^e) ≤ S (p^e) by omega).trans (le_mul_of_one_le_left hs.le ht)
      rw [Nat.cast_one]
      linarith only [mul_le_mul_of_nonneg_right h₂ (Int.natCast_nonneg (p^e)),
        mul_nonneg (mul_nonneg ht' hs.le) hi]
    · have hb : (B:ℤ) ≤ T (p^e) := by rw [T_pp hp];omega
      have h₁ := mul_le_mul hb (K_pp_le hp e) hk ht'
      rw [Nat.cast_zero]
      linarith only [mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg (p^e)),
        mul_nonneg ht' (mul_nonneg hi hi)]
  | coprime x y hx hy hc ix iy =>
    have x0 : 0 < x := by omega
    have y0 : 0 < y := by omega
    have h₁ := ix x0 (sparse_left x0 y0 hc h)
    have h₂ := iy y0 (sparse_left y0 x0 hc.symm (by rw [mul_comm]; exact h))
    have tsx : 0 ≤ T x * S x := mul_nonneg (by have := T_pos x0; omega) (s5_pos x0).le
    have tsy : 0 ≤ T y * S y := mul_nonneg (by have := T_pos y0; omega) (s5_pos y0).le
    have hx' := sub_nonneg.mpr (sigma_base6 x0)
    have hy' := sub_nonneg.mpr (sigma_base6 y0)
    have h₃ : F x * K y ≤ T x * S x * K y :=
      mul_le_mul_of_nonneg_right (sub_nonneg.mp (K_nonneg x0)) (K_nonneg y0)
    rw [K_mul hc,S_mul hc,T_mul hc,c_mul B x0 y0 hc,Nat.cast_add,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg (Int.natCast_nonneg y) tsy),
      mul_le_mul_of_nonneg_right h₂ (mul_nonneg (Int.natCast_nonneg x) tsx),
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (B:ℤ)*x*y by positivity),
      mul_nonneg (mul_nonneg tsx tsy) (mul_nonneg hx' hy')]

theorem suffix_abundance {b m : ℕ} (hb : 0 < b) (hm : 0 < m)
    (hc : b.Coprime m) (ha : a (b*m) = (σ 1 (b*m):ℤ)) : S m < 4*(m:ℤ) := by
  have hu := solution_abundancy5 (by positivity) ha
  rw [S_mul hc,Nat.cast_mul] at hu
  apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg b)
  linarith only [hu,mul_le_mul_of_nonneg_right (sigma_base6 hb) (s5_pos hm).le]

theorem K_upper_hit {b m B j : ℕ} (hb : 0 < b) (hm : 0 < m)
    (hc : b.Coprime m) (ha : a (b*m) = (σ 1 (b*m):ℤ))
    (hs : sparse B m) (hc' : c B m ≤ j) :
    (B:ℤ) * K m ≤ T m * S m * ((j:ℤ)+6) := by
  have ht : 0 ≤ T m := by have := T_pos hm; omega
  have hi : c B m * (m:ℤ) + 2*(S m - m) ≤ ((j:ℤ)+6)*m := by
    linarith only [suffix_abundance hb hm hc ha,
      mul_le_mul_of_nonneg_right (show (c B m : ℤ) ≤ j by exact_mod_cast hc') (Int.natCast_nonneg m)]
  apply le_of_mul_le_mul_right _ (show (0:ℤ)<m by exact_mod_cast hm)
  linarith only [K_upper hm hs, mul_le_mul_of_nonneg_left hi (mul_nonneg ht (s5_pos hm).le)]

/-- The product equation relative to any exact prefix b, and any rational
representation z/s of the abundancy. No irreducibility assumption is needed. -/
theorem coupled {b m z s : ℕ} (hb : 0 < b) (hm : 0 < m) (hc : b.Coprime m)
    (ha : a (b*m) = (σ 1 (b*m):ℤ)) (hi : s * S (b*m) = (z:ℤ) * ↑(b*m:ℕ)) :
    ((z:ℤ)*F b - 2*s*T b*S b)*T m*S m = (z:ℤ)*F b*K m - z*S b*S m := by
  have hd : D (b*m) = 0 := sub_eq_zero.mpr ha
  rw [D_eq (by positivity),P_T,T_mul hc,S_mul hc,F_mul hc] at hd
  rw [S_mul hc] at hi
  unfold K
  linarith only [congrArg (fun x : ℤ => z * x) hd,
    congrArg (fun x : ℤ => T b * T m * x) hi]

/-- On exact cancellation of the prefix coefficient, the suffix abundancy
cannot approach 1 faster than the rational gap. -/
theorem abundance_gap {b m z s : ℕ} (hb : 0 < b) (hm : 1 < m) (hc : b.Coprime m)
    (hz : 0 < z) (hi : s * S (b*m) = (z:ℤ) * ↑(b*m:ℕ)) :
    S m ≤ (z:ℤ)*b*(S m-m) := by
  rw [S_mul hc,Nat.cast_mul] at hi
  have hsm := s5_pos (show 0 < m by omega)
  have hbz : (0:ℤ) < z * (b:ℤ) := by positivity
  have hgap : (0:ℤ) < z*(b:ℤ)-s*S b := by
    apply lt_of_mul_lt_mul_right _ hsm.le
    linarith only [hi, mul_lt_mul_of_pos_left (strict_sigma hm) hbz]
  have hu : (1:ℤ) ≤ z*(b:ℤ)-s*S b := by omega
  linarith only [hi,mul_le_mul_of_nonneg_right hu hsm.le]

/-- An integral trichotomy. A high cutoff, at least two long blocks and
few short blocks force one short block to have a genuinely small prime. -/
theorem force_block {b m z s j B : ℕ} (hb : 0 < b) (hm : 0 < m) (hc : b.Coprime m)
    (ha : a (b*m) = (σ 1 (b*m):ℤ)) (hz : 0 < z)
    (hi : s * S (b*m) = (z:ℤ) * ↑(b*m:ℕ))
    (hB : (z:ℤ)*F b*((j:ℤ)+6) < B) (hj : c B m ≤ j) (hr : j+2 ≤ r m) :
    ∃ p ∈ m.primeFactors, m.factorization p+1 ≤ B ∧ p ≤ B := by
  by_contra! h
  have hsp : sparse B m := h
  have hsm := s5_pos hm
  have hsb := s5_pos hb
  have hf := f5_pos hb
  have hz' : (0:ℤ)<z := by exact_mod_cast hz
  have hzF : (0:ℤ)< z*F b := mul_pos hz' hf
  have hzS : (0:ℤ)< z*S b := mul_pos hz' hsb
  have h₁ : (z:ℤ)*F b < B :=
    lt_of_le_of_lt (le_mul_of_one_le_right hzF.le (by omega)) hB
  have h₂ : (z:ℤ)*S b < B := (mul_le_mul_of_nonneg_left (fs5 hb) hz'.le).trans_lt h₁
  have h₃ : (z:ℤ)*b < B := (mul_le_mul_of_nonneg_left (sigma_base6 hb) hz'.le).trans_lt h₂
  have htm := T_large hm (show c B m < r m by omega)
  have htm' : 0 < T m := by omega
  have ht : 0 < T m * S m := mul_pos htm' hsm
  have hk := K_nonneg hm
  have hd := coupled hb hm hc ha hi
  let u := (z:ℤ)*F b - 2*s*T b*S b
  change u*T m*S m = _ at hd
  rcases lt_trichotomy u 0 with hneg|hzr|hpos
  · have h₄ : (z:ℤ)*S b < T m := h₂.trans htm
    linarith only [hd,mul_le_mul_of_nonneg_right (show u ≤ -1 by omega) ht.le,
      mul_nonneg hzF.le hk, mul_lt_mul_of_pos_right h₄ hsm]
  · rw [hzr] at hd
    have h₄ : K m ≤ S m := by
      apply le_of_mul_le_mul_left _ hzF
      linarith only [hd,mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (fs5 hb) hz'.le) hsm.le]
    have hm' : 1 < m := by
      by_contra! hm'
      have : m = 1 := by omega
      simp [this,r] at hr
    have h₅ := K_large hm (show c B m + 2 ≤ r m by omega)
    have h₆ := abundance_gap hb hm' hc hz hi
    exact (not_lt_of_ge (h₅.trans (h₄.trans h₆)))
      (mul_lt_mul_of_pos_right h₃ (sub_pos.mpr (strict_sigma hm')))
  · have h₄ : T m*S m ≤ (z:ℤ)*F b*K m := by
      linarith only [hd,mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) ht.le,
        mul_pos hzS hsm]
    linarith only [mul_le_mul_of_nonneg_left h₄ (Int.natCast_nonneg B),
      mul_le_mul_of_nonneg_left (K_upper_hit hb hm hc ha hsp hj) hzF.le,
      mul_lt_mul_of_pos_right hB ht]

/-- One explicit scalar cutoff; M controls z F(b) for the prefix. -/
def threshold : ℕ → ℕ → ℕ
  | 0, M => 6*M+1
  | j+1, M =>
      let B := (j+1+6)*M+1
      max B (threshold j (M * B^(B+2)))

theorem block_bound {p e B : ℕ} (hp : p.Prime) (h₁ : p ≤ B) (h₂ : e+1 ≤ B) :
    F (p^e) ≤ (↑(B^(B+2) : ℕ) : ℤ) := by
  have h₃ : 0 < p^e := Nat.pow_pos hp.pos
  have h₄ := sub_nonneg.mp (show 0 ≤ T (p^e) * S (p^e) - F (p^e) from K_nonneg h₃)
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left (S_le_P _) (show 0 ≤ T (p^e) by
    have := T_pos h₃; omega))
  rw [T_pp hp,P_pp hp] at h₅
  apply h₅.trans
  have hpB : p^e ≤ B^B :=
    (Nat.pow_le_pow_left h₁ e).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h : (e+1) * (p^e * (e+1)) ≤ B^(B+2) := by
    have hi := Nat.mul_le_mul h₂ (Nat.mul_le_mul hpB h₂)
    rw [pow_add]
    nlinarith only [hi]
  exact_mod_cast h

theorem prefix_step {b m z s j M B : ℕ} (hb : 0 < b) (hm : 0 < m) (hc : b.Coprime m)
    (ha : a (b*m) = (σ 1 (b*m):ℤ)) (hz : 0 < z)
    (hi : s * S (b*m) = (z:ℤ) * ↑(b*m:ℕ)) (hM : (z:ℤ)*F b ≤ M)
    (hB : (j+6)*M+1 ≤ B) (hj : c B m ≤ j) (hr : j+2 ≤ r m) :
    ∃ p ∈ m.primeFactors, m.factorization p+1 ≤ B ∧ p ≤ B := by
  apply force_block hb hm hc ha hz hi _ hj hr
  have hb' : ((j:ℤ)+6)*M+1 ≤ B := by exact_mod_cast hB
  linarith only [hb', mul_le_mul_of_nonneg_right hM (show 0 ≤ (j:ℤ)+6 by positivity)]

/-- Uniform order-statistic bound at an arbitrary prefix. The number of
distinct primes in the suffix is NOT fixed, nor are the other exponents. -/
theorem uniform_prefix (j : ℕ) {b m z s M : ℕ}
    (hb : 0 < b) (hm : 0 < m) (hc : b.Coprime m)
    (ha : a (b*m) = (σ 1 (b*m):ℤ)) (hz : 0 < z)
    (hi : s * S (b*m) = (z:ℤ) * ↑(b*m:ℕ)) (hM : (z:ℤ)*F b ≤ M)
    (hr : j+2 ≤ r m) : j < c (threshold j M) m := by
  induction j generalizing b m M with
  | zero =>
    rw [threshold]
    by_contra! hj
    obtain ⟨p,hp,he,_⟩ := prefix_step hb hm hc ha hz hi hM (by omega) hj hr
    let e := m.factorization p
    let y := m / p^e
    have prime := (Nat.mem_primeFactors.mp hp).1
    have he' : 0 < e := support_pos hp
    have hm' : p^e*y = m := Nat.ordProj_mul_ordCompl_eq_self _ _
    have hpy : (p^e).Coprime y := (Nat.coprime_ordCompl prime hm.ne').pow_left _
    have hy : 0 < y := by
      by_contra! h
      have : y = 0 := Nat.eq_zero_of_le_zero h
      rw [this,mul_zero] at hm'
      omega
    rw [← hm',c_mul _ (Nat.pow_pos prime.pos) hy hpy,c_pp _ prime he',if_pos he] at hj
    omega
  | succ j ih =>
    let B := (j+1+6)*M+1
    let M' := M*B^(B+2)
    let G := max B (threshold j M')
    change j+1 < c G m
    by_contra! hj
    have hg : B ≤ G := le_max_left _ _
    have hsmall := (c_mono m hg).trans hj
    obtain ⟨p,hp,he,hpB⟩ := prefix_step hb hm hc ha hz hi hM le_rfl hsmall hr
    let e := m.factorization p
    let y := m / p^e
    have prime := (Nat.mem_primeFactors.mp hp).1
    have he' : 0 < e := support_pos hp
    have hx : 0 < p^e := Nat.pow_pos prime.pos
    have hm' : p^e*y = m := Nat.ordProj_mul_ordCompl_eq_self _ _
    have hpy : (p^e).Coprime y := (Nat.coprime_ordCompl prime hm.ne').pow_left _
    have hy : 0 < y := by
      by_contra! h
      have : y = 0 := Nat.eq_zero_of_le_zero h
      rw [this,mul_zero] at hm'
      omega
    have hbp : b.Coprime (p^e) :=
      hc.of_dvd_right (by rw [← hm']; exact dvd_mul_right _ _)
    have hby : b.Coprime y :=
      hc.of_dvd_right (by rw [← hm']; exact dvd_mul_left _ _)
    have hM' : (z:ℤ) * F (b*p^e) ≤ M' := by
      rw [F_mul hbp,← mul_assoc]
      dsimp only [M']
      rw [Nat.cast_mul]
      exact mul_le_mul hM (block_bound prime hpB he) (f5_pos hx).le (Int.natCast_nonneg M)
    have hr' : j+2 ≤ r y := by
      rw [← hm',r_mul hx hy hpy,r_pp prime he'] at hr
      omega
    have hsy := ih (Nat.mul_pos hb hx) hy (hby.mul_left hpy)
      (by rw [mul_assoc,hm']; exact ha) (by rw [mul_assoc,hm']; exact hi) hM' hr'
    have hsc := hsy.trans_le (c_mono y (show threshold j M' ≤ G from le_max_right _ _))
    rw [← hm',c_mul _ hx hy hpy,c_pp _ prime he',if_pos (he.trans hg)] at hj
    omega

/-- A245212: given a bound Z on the numerator of σ(n)/n, every solution
with at least j+2 distinct prime factors contains at least j+1 prime powers
whose exponent plus one is bounded by threshold j Z. -/
theorem uniform_numerator (j : ℕ) {n z s Z : ℕ} (hn : 0 < n)
    (ha : a n = (σ 1 n:ℤ)) (hz : 0 < z) (hi : s * S n = (z:ℤ) * n)
    (hZ : z ≤ Z) (hr : j+2 ≤ r n) : j < c (threshold j Z) n := by
  apply uniform_prefix (b:=1) (z:=z) (s:=s) j (by decide) hn (Nat.coprime_one_left n)
    (by simpa using ha) hz (by simpa using hi) _ hr
  simpa [F,P] using hZ

/-- Same conclusion given only a denominator bound, independent of the
actual abundancy, ω(n), the support, and all other exponents. -/
theorem uniform_denominator (j : ℕ) {n z s d : ℕ} (hn : 0 < n)
    (ha : a n = (σ 1 n:ℤ)) (hs : 0 < s) (hi : s * S n = (z:ℤ) * n)
    (hd : s ≤ d) (hr : j+2 ≤ r n) : j < c (threshold j (4*d)) n := by
  have hs' : (0:ℤ) < s := by exact_mod_cast hs
  have hz : (0:ℤ) < z := by
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg n)
    rw [zero_mul,← hi]
    exact mul_pos hs' (s5_pos hn)
  have hz' : (z:ℤ) < 4*s := by
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg n)
    linarith only [hi,mul_lt_mul_of_pos_left (solution_abundancy5 hn ha) hs']
  exact uniform_numerator j hn ha (by omega) hi (by omega) hr

theorem c_eq_card (B n : ℕ) :
    c B n = (n.primeFactors.filter (fun p => n.factorization p + 1 ≤ B)).card := by
  simp only [c, SupportSum19, Finset.sum_boole,Nat.cast_id]


/-! ### Prime support compression for a family of cyclotomic values -/
section U
variable {q : ℕ} [Fact q.Prime]

theorem is_u {x : ZMod q} (h : x ≠ 0) : IsUnit x := by
  have hc : ¬q ∣ x.val := by
    intro he
    exact h (by simpa using (ZMod.natCast_eq_zero_iff x.val q).mpr he)
  have hu := (ZMod.isUnit_iff_coprime x.val q).mpr
    ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr hc).symm
  rwa [ZMod.natCast_zmod_val] at hu

theorem unit_fermat (x : (ZMod q)ˣ) : x^(q-1) = 1 := by
  let P := ∏ y : (ZMod q)ˣ, y
  have hz : (∏ y : (ZMod q)ˣ, x * y) = P :=
    Fintype.prod_equiv (Equiv.mulLeft x) _ _ (fun _ => rfl)
  rw [Finset.prod_mul_distrib, Finset.prod_const,Finset.card_univ,ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : q.Prime)] at hz
  exact mul_right_cancel (b:=P) (hz.trans (one_mul P).symm)

end U

def geo (d x : ℕ) : ℕ := ∑ j ∈ Finset.range d, x ^ j

def cohort (n l : ℕ) := n.primeFactors.filter (fun p => l ∣ n.factorization p + 1)
def missed (n l : ℕ) := n.primeFactors.filter (fun p => ¬l ∣ n.factorization p + 1)
def contributors (n l : ℕ) := (cohort n l).filter (fun q => l ∣ q-1)

def sites (n z l : ℕ) := insert l (z.primeFactors ∪ (missed n l ∪ contributors n l))

theorem geo_pp {p : ℕ} (hp : p.Prime) (e : ℕ) : σ 1 (p^e) = geo (e+1) p := by
  simp [geo,ArithmeticFunction.sigma_apply_prime_pow hp]

theorem geo_pos {d x : ℕ} (hd : 0 < d) : 0 < geo d x := by
  have h := Finset.single_le_sum (f:=fun i : ℕ => x^i) (s:=Finset.range d)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hd)
  rw [pow_zero] at h
  exact h

theorem geo_mul (x d : ℕ) :
    (geo d x:ℤ) * ((x:ℤ)-1) = (x:ℤ)^d - 1 := by
  simpa [geo] using geom_sum_mul (x:ℤ) d

theorem geo_pair {x : ℕ} (hx : 1 < x) (a b : ℕ) :
    geo (a*b) x = geo a x * geo b (x^a) := by
  have he : (x:ℤ)-1 ≠ 0 := by omega
  apply Nat.cast_injective (R:=ℤ)
  apply mul_right_cancel₀ he
  rw [Nat.cast_mul,mul_comm (geo a x:ℤ),mul_assoc,geo_mul,geo_mul,
      ← Nat.cast_pow (α:=ℤ) x a,geo_mul,Nat.cast_pow,pow_mul]

theorem geo_divides {x a b d : ℕ} (hx : 1 < x) (h : a*b ∣ d) :
    geo b (x^a) ∣ geo d x := by
  obtain ⟨u,rfl⟩ := h
  rw [geo_pair hx,geo_pair hx a b]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem geo_one_mod {q x : ℕ} (h : q ∣ x-1) (hx : 0 < x) (a : ℕ) :
    ((geo a x:ℕ):ZMod q) = (a:ZMod q) := by
  have hm : (x:ZMod q) = 1 := by
    have hh := (ZMod.natCast_eq_zero_iff (x-1) q).mpr h
    rw [Nat.cast_sub hx,Nat.cast_one] at hh
    exact sub_eq_zero.mp hh
  simp [geo,hm]

theorem geo_order {l q x : ℕ} (hl : l.Prime) (hq : q.Prime)
    (he : q ∣ geo l x) : q = l ∨ l ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h0 := (ZMod.natCast_eq_zero_iff (geo l x) q).mpr he
  have hp : (x:ZMod q)^l = 1 := by
    have hg := geom_sum_mul (x:ZMod q) l
    have h : (∑ j ∈ Finset.range l, (x:ZMod q)^j) = 0 := by simpa [geo] using h0
    rw [h,zero_mul] at hg
    exact sub_eq_zero.mp hg.symm
  have hx : (x:ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow hl.ne_zero] at hp
    exact zero_ne_one hp
  let y : (ZMod q)ˣ := (is_u hx).unit
  have hy : y ^ l = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    exact hp
  by_cases hd : l ∣ q-1
  · exact Or.inr hd
  have hy1 : y = 1 := (pow_eq_one_iff_of_coprime
      (hl.coprime_iff_not_dvd.mpr hd)).mp ⟨hy,unit_fermat _⟩
  have hx1 : (x:ZMod q) = 1 := by change (y:ZMod q)=1;rw [hy1,Units.val_one]
  have hf : q ∣ l := (ZMod.natCast_eq_zero_iff l q).mp (by simpa [geo,hx1] using h0)
  exact Or.inl ((Nat.dvd_prime hl).mp hf |>.resolve_left hq.ne_one)

theorem sigma_geo_prod {n : ℕ} (hn : 0 < n) :
    σ 1 n = ∏ p ∈ n.primeFactors, geo (n.factorization p+1) p := by
  have h := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
    (σ 1) ArithmeticFunction.isMultiplicative_sigma hn.ne'
  rw [h,Finsupp.prod,Nat.support_factorization]
  exact Finset.prod_congr rfl (fun p hp => geo_pp (Nat.mem_primeFactors.mp hp).1 _)

theorem powers_pay {n l : ℕ} (hn : 0 < n) :
    l ^ (contributors n l).card ∣ σ 1 n := by
  rw [sigma_geo_prod hn]
  have hsub : contributors n l ⊆ n.primeFactors :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _
    (fun p => geo (n.factorization p + 1) p) hsub)
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro q hq
  obtain ⟨hm,hq₁⟩ := Finset.mem_filter.mp hq
  obtain ⟨hh,hℓ⟩ := Finset.mem_filter.mp hm
  rw [← ZMod.natCast_eq_zero_iff,geo_one_mod hq₁ (Nat.mem_primeFactors.mp hh).1.pos]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hℓ

theorem in_sigma {n p l j : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors)
    (hd : j*l ∣ n.factorization p+1) : geo l (p^j) ∣ σ 1 n := by
  rw [sigma_geo_prod hn]
  exact (geo_divides (Nat.mem_primeFactors.mp hp).1.one_lt hd).trans
    (Finset.dvd_prod_of_mem (fun p => geo (n.factorization p + 1) p) hp)

theorem support_compression {n z s l p j : ℕ} (hn : 0 < n) (hz : 0 < z)
    (hi : s * (σ 1 n) = z * n) (hl : l.Prime) (hp : p ∈ n.primeFactors)
    (hd : j*l ∣ n.factorization p+1) :
    (geo l (p^j)).primeFactors ⊆ sites n z l := by
  intro q hq
  obtain ⟨hpq,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
  apply Finset.mem_insert.mpr
  rcases geo_order hl hpq hdiv with he|he
  · exact Or.inl he
  refine Or.inr (Finset.mem_union.mpr ?_)
  have hv : q ∣ z*n := by
    rw [←hi];exact dvd_mul_of_dvd_right (hdiv.trans (in_sigma hn hp hd)) _
  rcases hpq.dvd_mul.mp hv with h|h
  · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hpq,h,hz.ne'⟩)
  have hm : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpq,h,hn.ne'⟩
  refine Or.inr (Finset.mem_union.mpr ?_)
  by_cases ha : l ∣ n.factorization q+1
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,ha⟩,he⟩)
  · exact Or.inl (Finset.mem_filter.mpr ⟨hm,ha⟩)

theorem site_charge {n z s l : ℕ} (hn : 0 < n) (hz : 0 < z)
    (hi : s * (σ 1 n) = z * n) (hl : l.Prime) :
    (contributors n l).card ≤ z.factorization l + n.factorization l := by
  have hd : l ^ (contributors n l).card ∣ z*n := by
    rw [←hi];exact dvd_mul_of_dvd_right (powers_pay hn) _
  have h := (hl.pow_dvd_iff_le_factorization (Nat.mul_pos hz hn).ne').mp hd
  rwa [Nat.factorization_mul hz.ne' hn.ne',Finsupp.add_apply] at h


/-! ### Finite transversals for pairwise overlap of variable tags -/

def outs (V : Finset ℕ) (B : ℕ → Finset ℕ) (D : Finset ℕ) :=
  V.filter fun q => Disjoint D (B q)

def cone (W : Finset ℕ) (A : ℕ → Finset ℕ) (D : Finset ℕ) :=
  W.filter fun p => D ⊆ A p

theorem cut {V W : Finset ℕ} {A B : ℕ → Finset ℕ} {b k : ℕ}
    (hb : ∀ q∈V,(B q).card ≤ k)
    (hx : ∀ p∈W,(outs V B (A p)).card ≤ b)
    {D : Finset ℕ} (hd : b < (outs V B D).card) :
    ∃ E : Finset ℕ, E.card ≤ (b+1)*k ∧ Disjoint D E ∧
      ∀ p∈cone W A D,∃ l∈E,l∈A p := by
  obtain ⟨M,hm,hm'⟩:=Finset.exists_subset_card_eq (show b+1 ≤ (outs V B D).card from hd)
  refine ⟨M.biUnion B,?_,?_,?_⟩
  · exact (Finset.card_biUnion_le_card_mul M B k
      (fun q hq => hb q (Finset.mem_filter.mp (hm hq)).1)).trans_eq (by rw [hm'])
  · rw [Finset.disjoint_left]
    intro l hl hl'
    obtain ⟨q,hq,hql⟩:=Finset.mem_biUnion.mp hl'
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp (hm hq)).2 hl hql
  · intro p hp
    have h : (outs V B (A p)).card < M.card := by
      rw [hm']
      exact Nat.lt_succ_of_le (hx p (Finset.mem_filter.mp hp).1)
    obtain ⟨q,hq,hq'⟩:=Finset.exists_mem_notMem_of_card_lt_card h
    have ha : ¬ Disjoint (A p) (B q) := fun he =>
      hq' (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hm hq)).1,he⟩)
    obtain ⟨l,hl,hl'⟩:=Finset.not_disjoint_iff.mp ha
    exact ⟨l,Finset.mem_biUnion.mpr ⟨q,hq,hl'⟩,hl⟩

theorem branching {V W : Finset ℕ} {A B : ℕ → Finset ℕ} {b k t : ℕ}
    (ha : ∀ p∈W,(A p).card ≤ t) (hb : ∀ q∈V,(B q).card ≤ k)
    (hx : ∀ p∈W,(outs V B (A p)).card ≤ b)
    (j : ℕ) (D : Finset ℕ) (hd : t ≤ D.card+j) :
    ∃ L : Finset (Finset ℕ), L.card ≤ ((b+1)*k+1)^j ∧
      (∀ C∈L,(outs V B C).card≤b ∧ (cone W A C).Nonempty) ∧
      cone W A D ⊆ L.biUnion (cone W A) := by
  induction j generalizing D with
  | zero =>
    by_cases h : (cone W A D).Nonempty
    · obtain ⟨p,hp⟩:=h
      obtain ⟨hp',he⟩:=Finset.mem_filter.mp hp
      have hc := Finset.eq_of_subset_of_card_le he ((ha p hp').trans (by omega))
      refine ⟨{D},by simp,?_,by simp⟩
      intro C hC
      obtain rfl:=Finset.mem_singleton.mp hC
      exact ⟨hc.symm ▸ hx p hp',p,hp⟩
    · exact ⟨∅,by simp,by simp,by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩
  | succ j ih =>
    by_cases h : (cone W A D).Nonempty
    · by_cases hd' : (outs V B D).card≤b
      · refine ⟨{D},?_,?_,by simp⟩
        · rw [Finset.card_singleton]
          exact Nat.one_le_pow _ _ (by omega)
        · intro C hC
          obtain rfl:=Finset.mem_singleton.mp hC
          exact ⟨hd',h⟩
      obtain ⟨E,hE,hdis,hcov⟩:=cut hb hx (lt_of_not_ge hd')
      have hi : ∀ l∈E,∃ L : Finset (Finset ℕ), L.card ≤ ((b+1)*k+1)^j ∧
          (∀ C∈L,(outs V B C).card≤b ∧ (cone W A C).Nonempty) ∧
          cone W A (insert l D) ⊆ L.biUnion (cone W A) := by
        intro l hl
        apply ih
        rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hdis hl)]
        omega
      choose! L hL₁ hL₂ hL₃ using hi
      refine ⟨E.biUnion L,?_,?_,?_⟩
      · rw [pow_succ']
        exact (Finset.card_biUnion_le_card_mul _ _ _ hL₁).trans
          (Nat.mul_le_mul_right _ (hE.trans (Nat.le_succ _)))
      · intro C hC
        obtain ⟨l,hl,hl'⟩:=Finset.mem_biUnion.mp hC
        exact hL₂ l hl C hl'
      · intro p hp
        obtain ⟨l,hl,hl'⟩:=hcov p hp
        obtain ⟨hp',hsub⟩:=Finset.mem_filter.mp hp
        have hm : p∈cone W A (insert l D) :=
          Finset.mem_filter.mpr ⟨hp',Finset.insert_subset hl' hsub⟩
        obtain ⟨C,hC,hC'⟩:=Finset.mem_biUnion.mp (hL₃ l hl hm)
        exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_biUnion.mpr ⟨l,hl,hC⟩,hC'⟩
    · exact ⟨∅,by simp,by simp,by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩

def bill (M : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,j => j+1
  | k+1,j => max (j+1) (bill M k (j+M j))

def shade (V : Finset ℕ) (C : Finset ℕ → Finset ℕ) (L : Finset (Finset ℕ)) :=
  V \ L.biUnion C

theorem cut_price {V : Finset ℕ} {C : Finset ℕ → Finset ℕ} {L : Finset (Finset ℕ)}
    {D : Finset ℕ} {j m : ℕ} (ho : (shade V C L).card≤j) (hd : (C D).card≤m) :
    (shade V C (L.erase D)).card ≤ j+m := by
  have h : shade V C (L.erase D) ⊆ shade V C L ∪ C D := by
    intro p hp
    obtain ⟨hp',ha⟩:=Finset.mem_sdiff.mp hp
    rw [Finset.mem_union]
    by_cases he : p∈C D
    · exact Or.inr he
    apply Or.inl
    apply Finset.mem_sdiff.mpr
    refine ⟨hp',?_⟩
    intro h'
    obtain ⟨E,hE,hE'⟩:=Finset.mem_biUnion.mp h'
    have h₀ : E≠D:=by rintro rfl;exact he hE'
    exact ha (Finset.mem_biUnion.mpr ⟨E,Finset.mem_erase.mpr ⟨h₀,hE⟩,hE'⟩)
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ho hd))

theorem sweep {V : Finset ℕ} {C : Finset ℕ → Finset ℕ} {H M f : ℕ → ℕ}
    (hz : ∀j, j+2≤V.card → j<(V.filter fun p => f p≤H j).card)
    (k j : ℕ) (L : Finset (Finset ℕ)) (hk : L.card≤k) (ho : (shade V C L).card≤j)
    (hp : ∀D∈L,∀i,∀p∈C D,f p≤H i → (C D).card≤M i) : V.card ≤ bill M k j := by
  induction k generalizing j L with
  | zero =>
    obtain rfl:=Finset.card_eq_zero.mp (by omega : L.card=0)
    simp [shade] at ho
    exact ho.trans (Nat.le_succ _)
  | succ k ih =>
    rw [bill]
    by_cases hh : j+2≤V.card
    · obtain ⟨p,h₁,h₂⟩:=Finset.exists_mem_notMem_of_card_lt_card (ho.trans_lt (hz j hh))
      obtain ⟨h₃,h₄⟩:=Finset.mem_filter.mp h₁
      have hx : p∈L.biUnion C := by
        by_contra h
        exact h₂ (Finset.mem_sdiff.mpr ⟨h₃,h⟩)
      obtain ⟨D,hD,hD'⟩:=Finset.mem_biUnion.mp hx
      apply le_max_of_le_right
      apply ih (j+M j) (L.erase D)
      · rw [Finset.card_erase_of_mem hD]
        omega
      · exact cut_price ho (hp D hD j p hD' h₄)
      · exact fun E hE => hp E (Finset.mem_erase.mp hE).2
    · exact le_max_of_le_left (by omega)

def radix (D : Finset ℕ) := ∏ l∈D,l

def valid (n : ℕ) (A : ℕ → Finset ℕ) :=
  ∀p∈n.primeFactors,∀l∈A p,l.Prime ∧ l ∣ n.factorization p+1

def payers (n : ℕ) (B : ℕ → Finset ℕ) (l : ℕ) :=
  n.primeFactors.filter fun q => l ∈ B q ∧ l ∣ q-1

def bank (n y : ℕ) (B : ℕ → Finset ℕ) (D : Finset ℕ) :=
  D ∪ y.primeFactors ∪ outs n.primeFactors B D ∪ D.biUnion (payers n B)

/-- Every prime dividing the common geometric factors belongs to this bank. -/
def Ticket (D : Finset ℕ) (q p : ℕ) :=
  q ∣ geo (radix D) p ∧ ∀l∈D,q=l ∨ l∣q-1

theorem label_dvd {n p : ℕ} {A : ℕ → Finset ℕ} {D : Finset ℕ}
    (ha : valid n A) (hp : p∈cone n.primeFactors A D) :
    radix D ∣ n.factorization p+1 := by
  obtain ⟨h₀,h₁⟩:=Finset.mem_filter.mp hp
  exact Finset.prod_primes_dvd _ (fun l hl => (ha p h₀ l (h₁ hl)).1.prime)
    (fun l hl => (ha p h₀ l (h₁ hl)).2)

theorem multi_site {n y s q p : ℕ} {A B : ℕ → Finset ℕ} {D : Finset ℕ}
    (hn : 0<n) (hy : 0<y) (hi : s*σ 1 n=y*n) (ha : valid n A)
    (hp : p∈cone n.primeFactors A D) (hq : q.Prime) (ht : Ticket D q p) :
    q∈bank n y B D := by
  have hp' :=(Finset.mem_filter.mp hp)
  have hs : q ∣ σ 1 n := by
    have hw :=in_sigma hn hp'.1 (show 1*radix D ∣ n.factorization p+1 by
      rw [one_mul]
      exact label_dvd ha hp)
    rw [pow_one] at hw
    exact ht.1.trans hw
  have h₀ := dvd_mul_of_dvd_right hs s
  rw [hi] at h₀
  simp only [bank,Finset.mem_union]
  rcases hq.dvd_mul.mp h₀ with h|h
  · exact Or.inl (Or.inl (Or.inr (Nat.mem_primeFactors.mpr ⟨hq,h,hy.ne'⟩)))
  have hn' := Nat.mem_primeFactors.mpr ⟨hq,h,hn.ne'⟩
  by_cases he : Disjoint D (B q)
  · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hn',he⟩))
  obtain ⟨l,hl,hl'⟩:=Finset.not_disjoint_iff.mp he
  rcases ht.2 l hl with rfl|ha'
  · exact Or.inl (Or.inl (Or.inl hl))
  · exact Or.inr (Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_filter.mpr ⟨hn',hl',ha'⟩⟩)

theorem bank_bound {n y K E b Y : ℕ} {B : ℕ → Finset ℕ} {D : Finset ℕ}
    (hy : y.primeFactors.card≤Y) (hk : D.card≤K)
    (hm : (outs n.primeFactors B D).card≤b)
    (he : ∀l∈D,(payers n B l).card≤E) :
    (bank n y B D).card ≤ K+Y+b+K*E := by
  have hs := Finset.card_biUnion_le_card_mul D _ _ he
  have h₀ := (Finset.card_union_le D y.primeFactors).trans (Nat.add_le_add hk hy)
  have h₁ := (Finset.card_union_le _ _).trans (Nat.add_le_add h₀ hm)
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add h₁ (hs.trans (Nat.mul_le_mul_right E hk)))

theorem charged {n l : ℕ} {B : ℕ → Finset ℕ} (hn : 0<n) (hl : l.Prime)
    (hb : ∀q∈n.primeFactors,l∈B q → l ∣ n.factorization q+1) :
    (payers n B l).card ≤ (σ 1 n).factorization l := by
  have hs : payers n B l ⊆ contributors n l := by
    intro q hq
    obtain ⟨h,h',h''⟩:=Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h,hb q h h'⟩,h''⟩
  exact (Finset.card_le_card hs).trans
    ((hl.pow_dvd_iff_le_factorization (ArithmeticFunction.sigma_pos 1 n hn.ne').ne').mp
      (powers_pay hn))

/-! ### A short direct argument for h or h+1 receiver credits -/
def blk (z p : ℕ) := p^z.factorization p
theorem split_mul {z : ℕ} (hz : 0<z) (g : ℕ → ℤ) (h₁ : g 1=1)
    (hm : ∀ {x y}, 0<x → 0<y → x.Coprime y → g (x*y)=g x*g y) :
    (∏ p∈z.primeFactors, g (blk z p))=g z := by
  induction z using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [h₁]
  | prime_pow p e hp he =>
    simp only [blk,Nat.primeFactors_prime_pow he.ne' hp,hp.factorization_pow,
      Finset.prod_singleton,Finsupp.single_eq_same]
  | coprime a b ha hb hc ia ib =>
    have ha' : 0<a := by omega
    have hb' : 0<b := by omega
    rw [Nat.primeFactors_mul ha'.ne' hb'.ne', Finset.prod_union hc.disjoint_primeFactors,
      hm ha' hb' hc,←ia ha',←ib hb']
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      have h : ¬p∣b := fun hd => Finset.disjoint_left.mp hc.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hd,hb'.ne'⟩)
      simp only [blk,Nat.factorization_mul ha'.ne' hb'.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd h,add_zero]
    · apply Finset.prod_congr rfl
      intro p hp
      have h : ¬p∣a := fun hd => Finset.disjoint_left.mp hc.symm.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hd,ha'.ne'⟩)
      simp only [blk,Nat.factorization_mul ha'.ne' hb'.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd h,zero_add]


theorem congr_doubleF {q p : ℕ} (hp : p.Prime) (hw : (q:ℤ) ∣ (p:ℤ)-1) (e : ℕ) :
    2*F (p^e) ≡ ((e:ℤ)+1)*(e+2) [ZMOD 2*q] := by
  have h : (p:ℤ) ≡ 1 [ZMOD (q:ℤ)] := (Int.modEq_iff_dvd.mpr hw).symm
  induction e with
  | zero => simp [F,P]
  | succ e ih =>
    rw [F_step hp,P_pp hp,mul_add]
    have hx : 2*((p:ℤ)^(e+1)*(((e+1:ℕ):ℤ)+1)) ≡
        2*(((e+1:ℕ):ℤ)+1) [ZMOD 2*q] := by
      have h' := (h.pow (e+1)).mul_right (((e+1:ℕ):ℤ)+1)
      rw [one_pow,one_mul,Int.modEq_iff_dvd] at h'
      rw [Int.modEq_iff_dvd,← mul_sub]
      exact mul_dvd_mul (dvd_refl _) h'
    convert ih.add hx using 1
    push_cast;ring


theorem paid_blocks {n l : ℕ} {J : Finset ℕ} (hn : 0<n) (hJ : J ⊆ n.primeFactors)
    (g : ℕ → ℤ) (h₁ : g 1=1)
    (hm : ∀ {x y}, 0<x → 0<y → x.Coprime y → g (x*y)=g x*g y)
    (hd : ∀p∈J,(l:ℤ) ∣ g (blk n p)) :
    (l:ℤ)^J.card ∣ g n := by
  rw [← split_mul hn g h₁ hm]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ (fun p => g (blk n p)) hJ)
  rw [←Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ hd

theorem edge_F {l p e : ℕ} (hl : l.Prime) (h3 : 3≤l)
    (hp : p.Prime) (h : l ∣ p-1) (hd : l ∣ (e+1)*(e+2)) : (l:ℤ) ∣ F (p^e) := by
  have h₀ : (l:ℤ) ∣ (p:ℤ)-1 := by
    have hx := hp.pos
    have hx' : (l:ℤ) ∣ ((p-1:ℕ):ℤ) := by exact_mod_cast h
    rwa [Nat.cast_sub hx,Nat.cast_one] at hx'
  have h₁ := Int.modEq_iff_dvd.mp (congr_doubleF hp h₀ e)
  have h₂ : (l:ℤ) ∣ ((e:ℤ)+1)*(e+2) := by exact_mod_cast hd
  have h₃ : (l:ℤ) ∣ 2*F (p^e) :=
    (dvd_sub_right h₂).mp ((dvd_mul_left (l:ℤ) 2).trans h₁)
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast] at h₃
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  refine (hl.dvd_mul.mp h₃).resolve_left ?_
  intro h'
  have : l ∣ (2:ℕ) := h'
  have := Nat.le_of_dvd (by decide : 0<2) this
  omega

def Receiver (n : ℕ) (B : ℕ → Finset ℕ) :=
  ∀p∈n.primeFactors,∀l∈B p,l ∣ (n.factorization p+1)*(n.factorization p+2)

theorem joint_toll {n l : ℕ} {J : Finset ℕ} {B : ℕ → Finset ℕ}
    (hn : 0<n) (ha : a n=(σ 1 n : ℤ)) (hl : l.Prime) (h3 : 3≤l)
    (hb : Receiver n B) (hs : J ⊆ n.primeFactors)
    (hj : ∀p∈J,l ∣ n.factorization p+1) :
    min J.card (payers n B l).card ≤ (σ 1 n).factorization l := by
  have hp : (l:ℤ)^J.card ∣ P n := by
    apply paid_blocks hn hs P (by norm_num [P]) (fun _ _ h => P_mul h)
    intro p h
    rw [blk,P_pp (Nat.prime_of_mem_primeFactors (hs h))]
    apply dvd_mul_of_dvd_right
    exact_mod_cast hj p h
  have hf : (l:ℤ)^(payers n B l).card ∣ F n := by
    apply paid_blocks hn (Finset.filter_subset _ _) F (by norm_num [F,P]) (fun _ _ h => F_mul h)
    intro p h
    obtain ⟨h₀,h₁,h₂⟩:=Finset.mem_filter.mp h
    exact edge_F hl h3 (Nat.prime_of_mem_primeFactors h₀) h₂ (hb p h₀ l h₁)
  let m:=min J.card (payers n B l).card
  have ht : S n=2*P n-F n := by
    have hd : D n=0 := sub_eq_zero.mpr ha
    rw [D_eq hn] at hd
    linarith
  have hs' : (l:ℤ)^m ∣ S n := by
    rw [ht]
    exact dvd_sub (dvd_mul_of_dvd_right ((pow_dvd_pow _ (min_le_left _ _)).trans hp) _)
      ((pow_dvd_pow _ (min_le_right _ _)).trans hf)
  apply (hl.pow_dvd_iff_le_factorization (ArithmeticFunction.sigma_pos 1 n hn.ne').ne').mp
  unfold S at hs'
  exact_mod_cast hs'

def Port (n M : ℕ) (J D : Finset ℕ) :=
  3≤radix D ∧ (∀l∈D,l.Prime ∧ 3≤l) ∧
  (∀p∈J,p∈n.primeFactors ∧ radix D ∣ n.factorization p+1) ∧
  ∃ U : Finset ℕ, U.card≤M ∧ D⊆U ∧ ∀p∈J,∀q : ℕ,q.Prime → Ticket D q p → q∈U

def capacity (K b Y E : ℕ) := K+Y+b+K*E

def Indexed (n K : ℕ) (A : ℕ → Finset ℕ) :=
  valid n A ∧ (∀p∈n.primeFactors,(A p).card≤K) ∧
    ∀p∈n.primeFactors,∀l∈A p,3≤l

def Budgeted (n E : ℕ) (A B : ℕ → Finset ℕ) :=
  ∀p∈n.primeFactors,∀l∈A p,∀J⊆n.primeFactors,(∀q∈J,l∈A q) →
    min J.card (payers n B l).card≤E

theorem two_channel {n K E : ℕ} {A B : ℕ → Finset ℕ}
    (hn : 0<n) (hh : a n=(σ 1 n:ℤ)) (ha : Indexed n K A)
    (hb : Receiver n B)
    (hv : ∀p∈n.primeFactors,∀l∈A p,(σ 1 n).factorization l ≤ E) :
    Budgeted n E A B := by
  intro p hp l hl J hs hj
  exact (joint_toll hn hh (ha.1 p hp l hl).1 (ha.2.2 p hp l hl) hb hs
    (fun q hq => (ha.1 q (hs hq) l (hj q hq)).2)).trans (hv p hp l hl)

theorem make_port {n y s K E b Y : ℕ} {A B : ℕ → Finset ℕ} {D W : Finset ℕ}
    (hn : 0<n) (hy : 0<y) (hi : s*σ 1 n=y*n) (hY : y.primeFactors.card≤Y)
    (ha : Indexed n K A) (he : Budgeted n E A B)
    (hw : W ⊆ n.primeFactors) (hb : b < n.primeFactors.card)
    (hm : (outs n.primeFactors B D).card≤b) (hp : (cone W A D).Nonempty) :
    (cone W A D).card≤E ∨ Port n (capacity K b Y E) (cone W A D) D := by
  by_cases hj : (cone W A D).card ≤ E
  · exact Or.inl hj
  right
  have hd : D.Nonempty := by
    by_contra hx
    have h₀:=Finset.not_nonempty_iff_eq_empty.mp hx
    simp [h₀,outs] at hm
    omega
  obtain ⟨p,hp⟩:=hp
  obtain ⟨hp',hp''⟩:=Finset.mem_filter.mp hp
  have hk := (Finset.card_le_card hp'').trans (ha.2.1 p (hw hp'))
  have hs : cone W A D ⊆ cone n.primeFactors A D := by
    intro x h
    obtain ⟨h₀,h₁⟩:=Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hw h₀,h₁⟩
  refine ⟨?_,fun l hl => ⟨(ha.1 p (hw hp') l (hp'' hl)).1,ha.2.2 p (hw hp') l (hp'' hl)⟩,
    fun x hx => ⟨(Finset.mem_filter.mp (hs hx)).1,label_dvd ha.1 (hs hx)⟩,
    bank n y B D,bank_bound hY hk hm (fun l hl => by
      have h₀ := he p (hw hp') l (hp'' hl) (cone W A D)
        (fun _ hi' => (Finset.mem_filter.mp (hs hi')).1)
        (fun _ hi' => (Finset.mem_filter.mp hi').2 hl)
      omega),?_,
    fun x hx _ hq ht => multi_site hn hy hi ha.1 (hs hx) hq ht⟩
  · obtain ⟨l,hl⟩:=hd
    have h₀ : 0 < radix D := Finset.prod_pos (fun j hj => (ha.1 p (hw hp') j (hp'' hj)).1.pos)
    exact (ha.2.2 p (hw hp') l (hp'' hl)).trans
      (Nat.le_of_dvd h₀ (Finset.dvd_prod_of_mem id hl))
  · intro i h
    simp only [bank,Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl h))

theorem many_ports {n y s K k E b Y : ℕ} {A B : ℕ → Finset ℕ} {W : Finset ℕ}
    (hn : 0<n) (hy : 0<y) (hi : s*σ 1 n=y*n) (hY : y.primeFactors.card≤Y)
    (ha : Indexed n K A) (he : Budgeted n E A B)
    (hw : W ⊆ n.primeFactors) (hb : b < n.primeFactors.card)
    (hk : ∀q∈n.primeFactors,(B q).card≤k)
    (hx : ∀p∈W,(outs n.primeFactors B (A p)).card≤b) :
    ∃ L : Finset (Finset ℕ), L.card≤((b+1)*k+1)^K ∧
      (∀D∈L, (cone W A D).card ≤ E ∨ Port n (capacity K b Y E) (cone W A D) D) ∧
      W ⊆ L.biUnion (cone W A) := by
  obtain ⟨L,hL,h₁,h₂⟩:=branching (t:=K) (fun p hp => ha.2.1 p (hw hp))
    hk hx K ∅ (by simp)
  refine ⟨L,hL,fun D hD =>
    make_port hn hy hi hY ha he hw hb (h₁ D hD).1 (h₁ D hD).2,?_⟩
  simpa [cone] using h₂

theorem small_num {n z s d : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hs : 0 < s) (hi : s * (σ 1 n) = z * n) (hd : s ≤ d) :
    0 < z ∧ z < 4*d := by
  have hp : 0 < σ 1 n := by exact_mod_cast s5_pos hn
  have hu : σ 1 n < 4*n := by exact_mod_cast solution_abundancy5 hn ha
  have hh : 0 < z*n := hi ▸ Nat.mul_pos hs hp
  have zz : z*n < 4*d*n := by
    rw [← hi]
    exact (Nat.mul_lt_mul_of_pos_left hu hs).trans_le
      (by rw [← mul_assoc,mul_comm s];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd))
  exact ⟨Nat.pos_of_ne_zero (fun h => by simp [h] at hh),Nat.lt_of_mul_lt_mul_right zz⟩


def Price (d M : ℕ) := 2^(16*d*(M+1)+8)

theorem Price.mono {d m M : ℕ} (hm : d≤m) : Price d M ≤ Price m M := by
  unfold Price
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)) _)

def ceiling20 (a b d K k E : ℕ) :=
  bill (fun j => max E (Price (threshold j (4*d)) (capacity K b (4*d) E)))
    (((b+1)*k+1)^K) a

def Oversized (n M : ℕ) : Prop :=
  ∃ J D : Finset ℕ, Port n M J D ∧ Price (radix D) M < J.card

/-- A finite alternative. Ruling out the second disjunct in the
companion paper uses the quantitative unit equation, not a Lean premise. -/
theorem alternatives {n y s K k E b a₀ d : ℕ} {A B : ℕ → Finset ℕ} {W : Finset ℕ}
    (hn : 0<n) (hh : a n = (σ 1 n:ℤ)) (hs : 0<s) (hi : s*σ 1 n=y*n) (hd : s≤d)
    (ha : Indexed n K A) (he : Budgeted n E A B)
    (hw : W ⊆ n.primeFactors) (hw' : (n.primeFactors \ W).card≤a₀)
    (hk : ∀q∈n.primeFactors,(B q).card≤k)
    (hx : ∀p∈W,(outs n.primeFactors B (A p)).card≤b) :
    r n ≤ max b (ceiling20 a₀ b d K k E) ∨ Oversized n (capacity K b (4*d) E) := by
  by_cases ho : Oversized n (capacity K b (4*d) E)
  · exact Or.inr ho
  left
  by_cases hb : n.primeFactors.card≤b
  · exact le_max_of_le_left hb
  apply le_max_of_le_right
  obtain ⟨hy,hy'⟩:=small_num hn hh hs hi hd
  have hy₀ : y.primeFactors ⊆ Finset.Iic y := by
    intro q hq
    exact Finset.mem_Iic.mpr (Nat.le_of_dvd hy (Nat.mem_primeFactors.mp hq).2.1)
  have hY := Finset.card_le_card hy₀
  rw [Nat.card_Iic] at hY
  obtain ⟨L,hL,h₁,h₂⟩:=many_ports hn hy hi (show y.primeFactors.card ≤ 4*d by omega)
    ha he hw (lt_of_not_ge hb) hk hx
  have hz : ∀j, j+2≤n.primeFactors.card →
      j<(n.primeFactors.filter fun p => n.factorization p+1≤threshold j (4*d)).card := by
    intro j hj
    have h:=uniform_denominator j (z:=y) hn hh hs (by
      unfold S
      exact_mod_cast hi) hd hj
    rwa [c_eq_card] at h
  have h₃ : (shade n.primeFactors (cone W A) L).card ≤ a₀ := by
    apply le_trans _ hw'
    apply Finset.card_le_card
    intro p hp
    obtain ⟨h,h'⟩:=Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨h,fun hw₀ => h' (h₂ hw₀)⟩
  apply sweep (H:=fun j => threshold j (4*d)) (f:=fun p => n.factorization p+1) hz
    _ _ L hL h₃
  intro D hD j p hp hj
  rcases h₁ D hD with hu|hu
  · exact le_max_of_le_left hu
  apply le_max_of_le_right
  have hm := hu.2.2.1 p hp
  have h₄ := (Nat.le_of_dvd (Nat.succ_pos _) hm.2).trans hj
  apply le_trans _ (Price.mono h₄)
  by_contra! h
  exact ho ⟨cone W A D,D,hu,h⟩

end IndependentR20
end OeisA245212
