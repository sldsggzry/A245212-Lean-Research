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

namespace IndependentR12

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

theorem sites_card {n z s l : ℕ} (hn : 0 < n) (hz : 0 < z)
    (hi : s * (σ 1 n) = z * n) (hl : l.Prime) :
    (sites n z l).card ≤
    1 + z.primeFactors.card + (missed n l).card + z.factorization l + n.factorization l := by
  have h := site_charge hn hz hi hl
  unfold sites
  have he := Finset.card_insert_le l (z.primeFactors ∪ (missed n l ∪ contributors n l))
  have hu := Finset.card_union_le z.primeFactors (missed n l ∪ contributors n l)
  have ht := Finset.card_union_le (missed n l) (contributors n l)
  omega

/-! ### Explicit bounds without fixing the common prime in advance -/
theorem split_count (n l : ℕ) :
    (cohort n l).card + (missed n l).card = r n :=
  Finset.card_filter_add_card_filter_not _

theorem two_case {n z s : ℕ} (hn : 0 < n) (hz : 0 < z)
    (hi : s * (σ 1 n) = z * n) :
    r n ≤ 1 + (missed n 2).card + z.factorization 2 + n.factorization 2 := by
  have hs : cohort n 2 ⊆ insert 2 (contributors n 2) := by
    intro p hp
    have hpt := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    apply Finset.mem_insert.mpr
    rcases hpt.eq_two_or_odd with h|h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_filter.mpr ⟨hp,by omega⟩)
  have hc := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
  have ht := site_charge hn hz hi Nat.prime_two
  have h := split_count n 2
  omega

theorem height_of_base {n z s l b d : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hs : 0 < s) (hi : s * (σ 1 n) = z * n) (hd : s ≤ d)
    (hb : (missed n l).card ≤ b) (hr : b+2 ≤ r n) :
    l ≤ threshold b (4*d) := by
  have hu := uniform_denominator b (z:=z) hn ha hs
    (by unfold S;exact_mod_cast hi) hd hr
  rw [c_eq_card] at hu
  by_contra! h
  have hsub : n.primeFactors.filter (fun p => n.factorization p+1 ≤ threshold b (4*d))
      ⊆ missed n l := by
    intro p hp
    obtain ⟨hp,hh⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp,fun he => h.not_ge
      ((Nat.le_of_dvd (Nat.succ_pos _) he).trans hh)⟩
  exact hu.not_ge ((Finset.card_le_card hsub).trans hb)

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

theorem sites_uniform {n z s l b d E : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hs : 0 < s) (hi : s * (σ 1 n) = z * n) (hd : s ≤ d)
    (hl : l.Prime) (hb : (missed n l).card ≤ b) (hv : n.factorization l ≤ E) :
    (sites n z l).card ≤ 1 + 8*d + b + E := by
  obtain ⟨hz,hz'⟩ := small_num hn ha hs hi hd
  have h := sites_card hn hz hi hl
  have hp : z.primeFactors ⊆ Finset.Iic z := by
    intro q hq
    exact Finset.mem_Iic.mpr (Nat.le_of_dvd hz (Nat.mem_primeFactors.mp hq).2.1)
  have hq := Finset.card_le_card hp
  rw [Nat.card_Iic] at hq
  have h' := Nat.factorization_lt l hz.ne'
  omega

theorem compressed_family {n z s l b d E : ℕ} (hn : 0 < n)
    (ha : a n = (σ 1 n:ℤ)) (hs : 0 < s) (hi : s * (σ 1 n) = z * n) (hd : s ≤ d)
    (hl : l.Prime) (hb : (missed n l).card ≤ b) (hv : n.factorization l ≤ E) :
    r n ≤ 1 + b + 4*d + E ∨
      (3 ≤ l ∧ l ≤ threshold b (4*d) ∧
       ∃ U : Finset ℕ, U.card ≤ 1 + 8*d + b + E ∧ l ∈ U ∧
       ∀ p ∈ n.primeFactors, ∀ j : ℕ, j*l ∣ n.factorization p+1 →
          (geo l (p^j)).primeFactors ⊆ U) := by
  obtain ⟨hz,hz'⟩ := small_num hn ha hs hi hd
  by_cases h : r n ≤ 1+b+4*d+E
  · exact Or.inl h
  by_cases ht : l=2
  · subst l
    have ho := two_case hn hz hi
    have ht := Nat.factorization_lt 2 hz.ne'
    omega
  have hh := hl.two_le
  exact Or.inr ⟨by omega,height_of_base hn ha hs hi hd hb (by omega),
    sites n z l,sites_uniform hn ha hs hi hd hl hb hv,Finset.mem_insert_self _ _,
    fun _ hp _ h => support_compression hn hz hi hl hp h⟩

/-! ### A second bound, elementary and fully formalized: the valuation budget -/
theorem geo_ramified {l x : ℕ} (hl : l.Prime) (ho : l ≠ 2)
    (he : l ∣ geo l x) : ¬ l^2 ∣ geo l x := by
  have : Fact l.Prime := ⟨hl⟩
  have hx : (x:ZMod l) = 1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (geo l x) l).mpr he
    have hp : (x:ZMod l)^l = 1 := by
      have hg := geom_sum_mul (x:ZMod l) l
      have h : (∑ j ∈ Finset.range l, (x:ZMod l)^j) = 0 := by simpa [geo] using h0
      rw [h,zero_mul] at hg
      exact sub_eq_zero.mp hg.symm
    have hx : (x:ZMod l) ≠ 0 := by
      intro h
      rw [h,zero_pow hl.ne_zero] at hp
      exact zero_ne_one hp
    let y : (ZMod l)ˣ := (is_u hx).unit
    have hy : y ^ l = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,Units.val_one]
      exact hp
    have hn : ¬ l ∣ l-1 := fun h =>
      (Nat.sub_lt hl.pos (by decide : 0 < 1)).not_ge
        (Nat.le_of_dvd (Nat.sub_pos_of_lt hl.one_lt) h)
    have hy1 : y = 1 := (pow_eq_one_iff_of_coprime
        (hl.coprime_iff_not_dvd.mpr hn)).mp ⟨hy,unit_fermat _⟩
    change (y:ZMod l)=1
    rw [hy1,Units.val_one]
  have hv : (l:ℤ) ∣ (x:ℤ)-1 := by
    rw [← Int.modEq_iff_dvd]
    exact (by simpa using (Int.natCast_modEq_iff.mpr
        ((ZMod.natCast_eq_natCast_iff 1 x l).mp (by simpa using hx.symm))))
  let u := (x:ZMod (l^2))-1
  have hzero : (l:ZMod (l^2))*u = 0 := by
    obtain ⟨t,ht⟩ := hv
    have ht' : u=(l:ZMod (l^2))*(t:ZMod (l^2)) := by simpa [u] using congrArg (fun z : ℤ => (z:ZMod (l^2))) ht
    rw [ht',← mul_assoc,← pow_two,← Nat.cast_pow]
    have hh : ((l^2:ℕ):ZMod (l^2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
    rw [hh,zero_mul]
  have hu : u^2 = 0 := by
    obtain ⟨t,ht⟩ := hv
    have ht' : u=(l:ZMod (l^2))*(t:ZMod (l^2)) := by simpa [u] using congrArg (fun z : ℤ => (z:ZMod (l^2))) ht
    rw [pow_two u,ht',mul_right_comm,← ht',hzero,zero_mul]
  have hp (j : ℕ) : (x:ZMod (l^2))^j = 1 + (j:ZMod (l^2))*u := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ (x:ZMod (l^2)) j,ih,show (x:ZMod (l^2))=1+u by simp [u],Nat.cast_succ]
      calc
        _ = 1 + ((j:ZMod (l^2))+1)*u + (j:ZMod (l^2))*u^2 := by ring
        _ = _ := by rw [hu,mul_zero,add_zero]
  have hg : (geo l x:ZMod (l^2)) * 2 = (l:ZMod (l^2))*2 := by
    have ht : ((∑ i ∈ Finset.range l, (i:ZMod (l^2))) * 2) = (l:ZMod (l^2)) * ((l-1:ℕ):ZMod (l^2)) := by
      simpa only [Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:ZMod (l^2))) (Finset.sum_range_id_mul_two l)
    simp only [geo,Nat.cast_sum,Nat.cast_pow,hp,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,← Finset.sum_mul]
    rw [add_mul,mul_right_comm _ u,ht,mul_right_comm _ _ u,hzero,zero_mul,add_zero]
  intro hh
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hh,zero_mul] at hg
  have hg' : l^2 ∣ l*2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hg.symm)
  rw [pow_two] at hg'
  exact ho ((Nat.dvd_prime Nat.prime_two).mp
    ((Nat.mul_dvd_mul_iff_left hl.pos).mp hg') |>.resolve_left hl.ne_one)

theorem geo_rich {l x : ℕ} (hl : l.Prime) (ho : l ≠ 2) (hx : 1 < x) :
    ∃ q, q.Prime ∧ l ∣ q-1 ∧ q ∣ geo l x := by
  have hg : l < geo l x := by
    calc
      l = ∑ _i ∈ Finset.range l, (1:ℕ) := by simp
      _ < geo l x := by
        apply Finset.sum_lt_sum
        · exact fun i _ => Nat.one_le_pow _ _ (by omega)
        · exact ⟨1,Finset.mem_range.mpr hl.one_lt,by simpa using hx⟩
  have ht : ∃ q, q.Prime ∧ q ∣ geo l x ∧ q ≠ l := by
    by_cases hd : l ∣ geo l x
    · obtain ⟨u,hu⟩ := hd
      have hne : u ≠ 1 := fun he => by rw [hu,he,mul_one] at hg;exact lt_irrefl _ hg
      obtain ⟨q,hq,hqu⟩ := Nat.exists_prime_and_dvd hne
      have hqu' : q ∣ geo l x := by rw [hu];exact dvd_mul_of_dvd_right hqu _
      refine ⟨q,hq,hqu',?_⟩
      intro h
      subst q
      exact geo_ramified hl ho ⟨u,hu⟩ (by rw [hu,pow_two];exact Nat.mul_dvd_mul_left _ hqu)
    · obtain ⟨q,hq,hqu⟩ := Nat.exists_prime_and_dvd (hl.one_lt.trans hg).ne'
      exact ⟨q,hq,hqu,fun h => hd (h ▸ hqu)⟩
  obtain ⟨q,hq,hqu,hne⟩ := ht
  exact ⟨q,hq,(geo_order hl hq hqu).resolve_left hne,hqu⟩

def wc (C : Finset ℕ) (m : ℕ) := ∑ q ∈ C, m.factorization q

theorem wc_mul {x y : ℕ} (C : Finset ℕ) (hx : 0 < x) (hy : 0 < y) :
    wc C (x*y) = wc C x + wc C y := by
  simp only [wc,Nat.factorization_mul hx.ne' hy.ne',Finsupp.add_apply,Finset.sum_add_distrib]

theorem wc_mono {x y : ℕ} (C : Finset ℕ) (hx : 0 < x) (hy : 0 < y) (hd : x ∣ y) :
    wc C x ≤ wc C y := by
  have hf := (Nat.factorization_le_iff_dvd hx.ne' hy.ne').mpr hd
  exact Finset.sum_le_sum (fun q _ => hf q)

theorem geo_multiplicity {x l a d : ℕ} (hl : l.Prime) (ho : l ≠ 2) (hx : 1 < x)
    (hd : 0 < d) (he : l^a ∣ d) (C : Finset ℕ)
    (hc : ∀ q, q.Prime → l ∣ q-1 → q ∣ geo d x → q ∈ C) :
    a ≤ wc C (geo d x) := by
  induction a generalizing x d with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    obtain ⟨u,hu⟩ := he
    rw [pow_succ] at hu
    have hu' : d=l^a*(l*u) := by rw [hu,mul_assoc]
    have hp := Nat.pow_pos hl.pos (n:=a)
    have hx' : 1 < x^(l^a) := Nat.one_lt_pow (by omega) hx
    have hv : 0 < l*u := Nat.pos_of_ne_zero (fun h => by rw [hu',h,mul_zero] at hd;omega)
    have hh : geo d x = geo (l^a) x * geo (l*u) (x^(l^a)) := by
      rw [hu',geo_pair hx]
    have ha := ih hx hp (dvd_refl _) (fun q hq hd he => hc q hq hd
      (by rw [hh];exact dvd_mul_of_dvd_left he _))
    have hrich : ∃ q, q.Prime ∧ l ∣ q-1 ∧ q ∣ geo (l*u) (x^(l^a)) := by
      obtain ⟨q,hq,hr,hv⟩ := geo_rich hl ho hx'
      exact ⟨q,hq,hr,hv.trans (by rw [geo_pair hx'];exact dvd_mul_right _ _)⟩
    obtain ⟨q,hq,hr,hqu⟩ := hrich
    have hqC := hc q hq hr (by rw [hh];exact dvd_mul_of_dvd_right hqu _)
    have hb : 1 ≤ wc C (geo (l*u) (x^(l^a))) :=
      (hq.factorization_pos_of_dvd (geo_pos hv).ne' hqu).trans_le
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hqC)
    rw [hh,wc_mul _ (geo_pos hp) (geo_pos hv)]
    exact Nat.add_le_add ha hb

def recv (n z l : ℕ) := (z*n).primeFactors.filter (fun q => l ∣ q-1)

theorem sigma_weight {n l z s : ℕ} (hn : 0 < n) (hz : 0 < z) (hi : s * (σ 1 n) = z * n)
    (hl : l.Prime) (ho : l ≠ 2) :
    (∑ p ∈ n.primeFactors, (n.factorization p + 1).factorization l) ≤
        wc (recv n z l) (z*n) := by
  let C := recv n z l
  let f := fun p : ℕ => geo (n.factorization p+1) p
  have hs : ∏ p ∈ n.primeFactors, f p = σ 1 n := (sigma_geo_prod hn).symm
  have hf : ∀ p ∈ n.primeFactors, f p ≠ 0 := fun _ _ => (geo_pos (Nat.succ_pos _)).ne'
  have hp : 0 < ∏ p ∈ n.primeFactors, f p :=
    Finset.prod_pos (fun _ h => Nat.pos_of_ne_zero (hf _ h))
  have hd : ∏ p ∈ n.primeFactors, f p ∣ z*n := by rw [hs,←hi];exact dvd_mul_left _ _
  refine le_trans ?_ (wc_mono C hp (Nat.mul_pos hz hn) hd)
  simp only [wc,Nat.factorization_prod hf,Finsupp.finsetSum_apply]
  rw [Finset.sum_comm (s:=C)]
  apply Finset.sum_le_sum
  intro p h
  have hpr := (Nat.mem_primeFactors.mp h).1
  have hk := (hl.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (n.factorization p))).mpr le_rfl
  apply geo_multiplicity hl ho hpr.one_lt (Nat.succ_pos _) hk
  intro q hq hq₁ hq₂
  have hq₃ : q ∣ z*n := hq₂.trans ((Finset.dvd_prod_of_mem f h).trans hd)
  exact Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hq,hq₃,(Nat.mul_pos hz hn).ne'⟩,hq₁⟩

theorem charge_divisors {n z s l : ℕ} (hn : 0 < n) (hz : 0 < z)
    (hi : s * (σ 1 n) = z * n) (hl : l.Prime) (ho : l ≠ 2) :
    (cohort n l).card ≤ n.divisors.card.factorization l ∧
    n.divisors.card.factorization l ≤ wc (recv n z l) (z*n) := by
  have hh : ∀ p ∈ n.primeFactors, n.factorization p + 1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  rw [Nat.card_divisors hn.ne',Nat.factorization_prod_apply hh]
  refine ⟨?_,sigma_weight hn hz hi hl ho⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (s:=cohort n l) (Finset.filter_subset _ _))
  rw [show (cohort n l).card = ∑ _q ∈ cohort n l, (1:ℕ) by simp]
  apply Finset.sum_le_sum
  intro q hq
  exact hl.factorization_pos_of_dvd (Nat.succ_ne_zero _) (Finset.mem_filter.mp hq).2

theorem wc_small {z : ℕ} (C : Finset ℕ) (hz : 0 < z) : wc C z < z := by
  have he : wc C z ≤ wc z.primeFactors z := by
    have hu : wc C z = wc (C ∩ z.primeFactors) z := by
      symm
      apply Finset.sum_subset (Finset.inter_subset_left)
      intro q hq hne
      have hq' : q ∉ z.primeFactors := fun h => hne (Finset.mem_inter.mpr ⟨hq,h⟩)
      simpa [Nat.support_factorization] using (Finsupp.notMem_support_iff.mp
        (show q ∉ z.factorization.support by rwa [Nat.support_factorization]))
    rw [hu]
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have hd : 2^(wc z.primeFactors z) ≤ z := by
    unfold wc
    rw [← Finset.prod_pow_eq_pow_sum]
    refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization hz.ne').symm.le
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => Nat.pow_le_pow_left
      (Nat.mem_primeFactors.mp hp).1.two_le _)
  exact he.trans_lt ((Nat.lt_two_pow_self).trans_le hd)

theorem recv_count {n z s l : ℕ} (hn : 0 < n) (hz : 0 < z)
    (hi : s * (σ 1 n) = z * n) (hl : l.Prime) :
    ((recv n z l) ∩ n.primeFactors).card ≤
        (missed n l).card + z.factorization l + n.factorization l := by
  have hs : recv n z l ∩ n.primeFactors ⊆ missed n l ∪ contributors n l := by
    intro q hq
    obtain ⟨hq,hm⟩ := Finset.mem_inter.mp hq
    apply Finset.mem_union.mpr
    by_cases h : l ∣ n.factorization q+1
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,h⟩,(Finset.mem_filter.mp hq).2⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hm,h⟩)
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hl' := site_charge hn hz hi hl
  omega

/-- This version assumes an exponent cap ONLY on receivers q ≡ 1 (mod l).
There is no bound on the exponents of any other blocks. -/
theorem bounded_receivers {n z s l H : ℕ} (hn : 0 < n) (hz : 0 < z)
    (hi : s * (σ 1 n) = z * n) (hl : l.Prime) (ho : l ≠ 2)
    (hH : ∀ q ∈ n.primeFactors, l ∣ q-1 → n.factorization q ≤ H) :
    r n ≤ (missed n l).card + wc z.primeFactors z +
      ((missed n l).card + z.factorization l + n.factorization l) * H := by
  let C := recv n z l
  have hw : wc C n = wc (C ∩ n.primeFactors) n := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro q hq hne
    have hq' : q ∉ n.primeFactors := fun h => hne (Finset.mem_inter.mpr ⟨hq,h⟩)
    exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  have hz' : wc C z = wc (C ∩ z.primeFactors) z := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro q hq hne
    have hq' : q ∉ z.primeFactors := fun h => hne (Finset.mem_inter.mpr ⟨hq,h⟩)
    exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  have hh : wc C z ≤ wc z.primeFactors z := by
    rw [hz']
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have ht : wc C n ≤ ((missed n l).card + z.factorization l + n.factorization l) * H := by
    rw [hw]
    refine le_trans ?_ (Nat.mul_le_mul_right H (recv_count hn hz hi hl))
    rw [← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro q hq
    obtain ⟨hq,hp⟩ := Finset.mem_inter.mp hq
    exact hH q hp (Finset.mem_filter.mp hq).2
  obtain ⟨ha,hb⟩ := charge_divisors hn hz hi hl ho
  change _ ≤ wc C (z*n) at hb
  rw [wc_mul _ hz hn] at hb
  have hs := split_count n l
  omega

/-- Effective support bound uniform in the choice of the prime l. -/
theorem finite_receivers {n z s l b d E H : ℕ} (hn : 0 < n)
    (ha : a n = (σ 1 n:ℤ)) (hs : 0 < s) (hi : s * (σ 1 n) = z * n) (hd : s ≤ d)
    (hl : l.Prime) (hb : (missed n l).card ≤ b) (hv : n.factorization l ≤ E)
    (hH : ∀ q ∈ n.primeFactors, l ∣ q-1 → n.factorization q ≤ H) :
    r n ≤ 1 + b + 4*d + E + (b + 4*d + E)*H := by
  obtain ⟨hz,hz'⟩ := small_num hn ha hs hi hd
  have h₀ := Nat.factorization_lt l hz.ne'
  by_cases he : l=2
  · subst l
    have ht := two_case hn hz hi
    omega
  have ht := bounded_receivers hn hz hi hl he hH
  have hh := wc_small z.primeFactors hz
  have hw : ((missed n l).card + z.factorization l + n.factorization l)*H ≤
      (b + 4*d + E)*H := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Primitive order supplied by one layer of a prime-power divisor of h. -/
theorem full_order {p q l j : ℕ} (hl : l.Prime) (hq : q.Prime) (hne : q≠l)
    (hd : q ∣ geo l (p^(l^j))) :
    orderOf (p : ZMod q) = l^(j+1) ∧ l^(j+1) ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hg : (∑ i ∈ Finset.range l, ((p:ZMod q)^(l^j))^i)=0 := by
    simpa [geo] using (ZMod.natCast_eq_zero_iff _ q).mpr hd
  have h₁ : (p:ZMod q)^(l^(j+1)) = 1 := by
    rw [pow_succ, pow_mul]
    have ha := geom_sum_mul ((p:ZMod q)^(l^j)) l
    rw [hg,zero_mul] at ha
    exact sub_eq_zero.mp ha.symm
  have h₂ : (p:ZMod q)^(l^j) ≠ 1 := by
    intro h
    have he : q ∣ l := (ZMod.natCast_eq_zero_iff l q).mp (by simpa [h] using hg)
    exact hne ((Nat.dvd_prime hl).mp he |>.resolve_left hq.ne_one)
  have ha : orderOf (p:ZMod q) = l^(j+1) := by
    obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hl).mp (orderOf_dvd_iff_pow_eq_one.mpr h₁)
    by_cases ht : k ≤ j
    · apply (h₂ _).elim
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [he];exact pow_dvd_pow _ ht
    · rwa [show k=j+1 by omega] at he
  refine ⟨ha,?_⟩
  have hp : (p:ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero _ hl.ne_zero)] at h₁
    exact zero_ne_one h₁
  let y : (ZMod q)ˣ := (is_u hp).unit
  rw [← ha,orderOf_dvd_iff_pow_eq_one]
  change (y : ZMod q)^(q-1)=1
  rw [← Units.val_pow_eq_pow_val,unit_fermat,Units.val_one]

theorem two_rich {x : ℕ} (hx : 1 < x) :
    ∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ geo 2 (x^2) := by
  have hv : geo 2 (x^2) = x^2+1 := by norm_num [geo,Finset.sum_range_succ];ring
  rw [hv]
  have ht : 2 < x^2+1 := by nlinarith
  have h4 : ¬4 ∣ x^2+1 := by
    rcases Nat.even_or_odd x with ⟨z,hz⟩|⟨z,hz⟩
    · rw [hz,show (z+z)^2+1=4*z^2+1 by ring];omega
    · rw [hz,show (2*z+1)^2+1=4*(z^2+z)+2 by ring];omega
  by_cases h2 : 2 ∣ x^2+1
  · obtain ⟨b,hb⟩ := h2
    have hb' : b≠1 := by omega
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hb'
    have hne : q≠2 := by intro h;subst q;omega
    exact ⟨q,hq,hne,by rw [hb];exact dvd_mul_of_dvd_right hd _⟩
  · obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show x^2+1≠1 by omega)
    exact ⟨q,hq,fun h => h2 (h ▸ hd),hd⟩

def shift (l : ℕ) : ℕ := if l=2 then 1 else 0

theorem prim_rich {p l j : ℕ} (hp : 1<p) (hl : l.Prime) (hj : shift l ≤ j) :
    ∃ q, q.Prime ∧ q ≠ l ∧ q ∣ geo l (p^(l^j)) := by
  by_cases h2 : l=2
  · subst l
    simp [shift] at hj
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hj
    rw [hb,add_comm 1,pow_succ,pow_mul]
    exact two_rich (Nat.one_lt_pow (by positivity) hp)
  · have hpos := hl.pos
    obtain ⟨q,hq,hd,hg⟩ := geo_rich hl h2 (Nat.one_lt_pow (by positivity) hp (n:=l^j))
    have hne : q≠l := by
      intro h
      subst q
      have hl1 := hl.one_lt
      have := Nat.le_of_dvd (show 0<l-1 by omega) hd
      omega
    exact ⟨q,hq,hne,hg⟩

def half (q : ℕ) : ℕ := (q-1)/2
def oddset (n : ℕ) : Finset ℕ := n.primeFactors.erase 2
def cap (n : ℕ) : ℕ := ∏ q ∈ oddset n, half q

theorem odd_prime {n q : ℕ} (hq : q ∈ oddset n) : q.Prime ∧ Odd q ∧ 0 < half q := by
  obtain ⟨h2,hq⟩ := Finset.mem_erase.mp hq
  have h := (Nat.mem_primeFactors.mp hq).1
  have ht := h.two_le
  exact ⟨h,h.odd_of_ne_two h2,by unfold half;omega⟩

theorem cap_pos (n : ℕ) : 0 < cap n :=
  Finset.prod_pos fun _ h => (odd_prime h).2.2

theorem half_power {l q j : ℕ} (hl : l.Prime) (ho : Odd q)
    (hd : l^((j+shift l)+1) ∣ q-1) : l^(j+1) ∣ half q := by
  have h2 : 2 ∣ q-1 := by have := Nat.odd_iff.mp ho;omega
  have ht : 2*half q = q-1 := by unfold half;omega
  rw [← ht] at hd
  by_cases he : l=2
  · subst l
    rw [shift,if_pos rfl,pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0<2)] at hd
    exact hd
  · have hc : l.Coprime 2 := hl.coprime_iff_not_dvd.mpr
      (fun h => he ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hl.ne_one))
    rw [shift,if_neg he,add_zero] at hd
    exact (hc.pow_left _).dvd_of_dvd_mul_left hd

noncomputable def ord (p q : ℕ) := orderOf (p:ZMod q)

theorem layer {n p l j : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors)
    (hl : l.Prime) (hj : j+shift l < (n.factorization p+1).factorization l) :
    ∃ q ∈ oddset (σ 1 n), ord p q=l^((j+shift l)+1) ∧ l^(j+1) ∣ half q := by
  have h0 := (Nat.mem_primeFactors.mp hp).1.one_lt
  obtain ⟨q,hq,hne,hg⟩ := prim_rich (j:=j+shift l) h0 hl (by omega)
  obtain ⟨ha,hb⟩ := full_order hl hq hne hg
  have hd : l^(j+shift l) * l ∣ n.factorization p + 1 := by
    rw [← pow_succ]
    exact (hl.pow_dvd_iff_le_factorization (by omega)).mpr hj
  have hq2 : q ≠ 2 := by
    intro h
    subst q
    have hlt := Nat.one_lt_pow (show j+shift l+1 ≠ 0 by omega) hl.one_lt
    have hle := Nat.le_of_dvd (by decide) hb
    omega
  have hs : 0 < σ 1 n := by exact_mod_cast s5_pos hn
  exact ⟨q,Finset.mem_erase.mpr ⟨hq2,Nat.mem_primeFactors.mpr
    ⟨hq,hg.trans (in_sigma hn hp hd),hs.ne'⟩⟩,ha,half_power hl (hq.odd_of_ne_two hq2) hb⟩

def tri (a : ℕ) := ∑ i ∈ Finset.range a, (i+1)

theorem tri_ge (a : ℕ) : a ≤ tri a := by
  calc
    a = ∑ _i ∈ Finset.range a, (1:ℕ) := by simp
    _ ≤ tri a := Finset.sum_le_sum fun _ _ => Nat.succ_pos _

theorem tri_eq (a : ℕ) : 2*tri a = a*(a+1) := by
  induction a with
  | zero => simp [tri]
  | succ a ih =>
    unfold tri at *
    rw [Finset.sum_range_succ]
    linarith

theorem lift_tri {n p l : ℕ} (hn : 0<n) (hp : p ∈ n.primeFactors) (hl : l.Prime) :
    l^tri ((n.factorization p+1).factorization l - shift l) ∣ cap (σ 1 n) := by
  classical
  let A := Finset.range ((n.factorization p+1).factorization l - shift l)
  have H : ∀ j ∈ A, ∃ q ∈ oddset (σ 1 n),
      ord p q=l^((j+shift l)+1) ∧ l^(j+1) ∣ half q := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact layer hn hp hl (by omega)
  let f (j : ℕ) : ℕ := if hj : j ∈ A then (H j hj).choose else 0
  have hf : ∀ j ∈ A, f j ∈ oddset (σ 1 n) ∧
      ord p (f j)=l^((j+shift l)+1) ∧ l^(j+1) ∣ half (f j) := by
    intro j hj
    dsimp only [f]
    rw [dif_pos hj]
    exact (H j hj).choose_spec
  have hinj : Set.InjOn f ↑A := by
    intro i hi j hj hij
    have h1 := (hf i hi).2.1
    rw [hij,(hf j hj).2.1] at h1
    have hx := (Nat.pow_right_inj hl.one_lt).mp h1
    omega
  have hsub : A.image f ⊆ oddset (σ 1 n) := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    exact (hf j hj).1
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ half hsub)
  rw [Finset.prod_image hinj]
  unfold tri
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun j hj => (hf j hj).2.2

theorem lift_order {n p l : ℕ} (hn : 0<n) (hp : p ∈ n.primeFactors) (hl : l.Prime) :
    (n.factorization p+1).factorization l ≤ (2*cap (σ 1 n)).factorization l := by
  have h := (hl.pow_dvd_iff_le_factorization (cap_pos _).ne').mp (lift_tri hn hp hl)
  have he : (2:ℕ).factorization l = shift l := by
    by_cases hl2 : l=2
    · subst l; simp [shift,Nat.prime_two.factorization]
    · have h2 : ¬ l ∣ 2 := fun h => hl2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hl.ne_one)
      rw [Nat.factorization_eq_zero_of_not_dvd h2,shift,if_neg hl2]
  rw [Nat.factorization_mul (by decide) (cap_pos _).ne',Finsupp.add_apply,he]
  have := tri_ge ((n.factorization p+1).factorization l - shift l)
  omega

theorem all_lengths {n : ℕ} (hn : 0<n) :
    n.primeFactors.lcm (fun p => n.factorization p+1) ∣ 2 * cap (σ 1 n) := by
  apply Finset.lcm_dvd
  intro p hp
  apply (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) (by have := cap_pos (σ 1 n);omega)).mp
  intro l
  by_cases hl : l.Prime
  · exact lift_order hn hp hl
  · rw [Nat.factorization_eq_zero_of_not_prime _ hl];omega

theorem dispersed {n D : ℕ} (hn : 0<n) (hd : ∀ l : ℕ, l.Prime → (cohort n l).card ≤ D) :
    n.divisors.card ∣ (2 * cap (σ 1 n))^D := by
  have ht : 0 < n.divisors.card := by have h := T_pos hn;unfold T at h;omega
  have hc : 0 < 2 * cap (σ 1 n) := by have := cap_pos (σ 1 n);omega
  apply (Nat.factorization_le_iff_dvd ht.ne' (pow_ne_zero D hc.ne')).mp
  intro l
  by_cases hl : l.Prime
  · have hh : ∀ p ∈ n.primeFactors, n.factorization p + 1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
    rw [Nat.card_divisors hn.ne',Nat.factorization_prod_apply hh,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    let g := fun p => (n.factorization p+1).factorization l
    have he : ∑ p ∈ cohort n l, g p = ∑ p ∈ n.primeFactors, g p := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp h
      exact Nat.factorization_eq_zero_of_not_dvd (fun he => h (Finset.mem_filter.mpr ⟨hp,he⟩))
    rw [← he]
    apply le_trans (Finset.sum_le_card_nsmul _ _ _ (fun p hp =>
      lift_order hn (Finset.mem_filter.mp hp).1 hl))
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hd l hl)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hl];omega

def ext (n y : ℕ) := oddset y \ oddset n
def purse (n y : ℕ) := ∏ q ∈ ext n y, half q
def debt (m c : ℕ) := m / m.gcd c

theorem purse_pos (n y : ℕ) : 0 < purse n y := by
  apply Finset.prod_pos
  intro q hq
  exact (odd_prime (Finset.mem_sdiff.mp hq).1).2.2

theorem cap_split {n y s : ℕ} (hn : 0<n) (hy : 0<y) (hi : s*σ 1 n = y*n) :
    cap (σ 1 n) ∣ cap n * purse n y := by
  have hsub : oddset (σ 1 n) ⊆ oddset n ∪ ext n y := by
    intro q hq
    obtain ⟨h2,h⟩ := Finset.mem_erase.mp hq
    obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp h
    have hh := dvd_mul_of_dvd_right hd s
    rw [hi] at hh
    by_cases hqn : q ∣ n
    · exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hq',hqn,hn.ne'⟩⟩)
    · have hqy := (hq'.dvd_mul.mp hh).resolve_right hqn
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hq',hqy,hy.ne'⟩⟩,
        fun h' => hqn (Nat.mem_primeFactors.mp (Finset.mem_erase.mp h').2).2.1⟩)
  have hd : Disjoint (oddset n) (ext n y) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 h₁
  unfold cap purse
  rw [← Finset.prod_union hd]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hsub

theorem purse_bound {n y : ℕ} (hy : 0<y) : 2^(ext n y).card * purse n y ≤ y := by
  have hsub : ext n y ⊆ y.primeFactors := by
    intro q hq
    exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).2
  have hh := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id hsub) (Nat.prod_primeFactors_dvd y)
  apply le_trans _ (Nat.le_of_dvd hy hh)
  unfold purse
  rw [← Finset.prod_const,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' fun q _ => (show 2*half q ≤ q by unfold half;omega)

theorem pay_debt {m c z : ℕ} (hc : 0<c) (hd : m ∣ c*z) : debt m c ∣ z := by
  have hg : 0<m.gcd c := Nat.gcd_pos_of_pos_right _ hc
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_right hg).mp
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),mul_right_comm,
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  exact hd

theorem compensating {n y s m : ℕ} (hn : 0<n) (hs : 0<s) (ha : a n = (σ 1 n:ℤ))
    (hi : s*σ 1 n = y*n) (hd : m ∣ cap (σ 1 n)) :
    debt m (cap n) ∣ purse n y ∧ 2^(ext n y).card * debt m (cap n) < 4*s := by
  obtain ⟨hy,h4⟩ := small_num hn ha hs hi le_rfl
  have h := pay_debt (cap_pos n) (hd.trans (cap_split hn hy hi))
  exact ⟨h,(Nat.mul_le_mul_left _ (Nat.le_of_dvd (purse_pos _ _) h)).trans_lt
    ((purse_bound hy).trans_lt h4)⟩

theorem tri_debt {n y s p l : ℕ} (hn : 0<n) (hs : 0<s) (ha : a n = (σ 1 n:ℤ))
    (hi : s*σ 1 n = y*n) (hp : p ∈ n.primeFactors) (hl : l.Prime) :
    2^(ext n y).card * debt (l^tri ((n.factorization p+1).factorization l - shift l))
      (cap n) < 4*s :=
  (compensating hn hs ha hi (lift_tri hn hp hl)).2

def fee (n l : ℕ) :=
  n.primeFactors.sup (fun p => tri ((n.factorization p+1).factorization l - shift l))

def totalFee (n : ℕ) :=
  ∏ l ∈ n.divisors.card.primeFactors, l^fee n l

theorem total_tri {n : ℕ} (hn : 0<n) : totalFee n ∣ cap (σ 1 n) := by
  have hnz : ∀ l ∈ n.divisors.card.primeFactors, l^fee n l ≠ 0 := by
    intro l hl
    exact pow_ne_zero _ (Nat.mem_primeFactors.mp hl).1.ne_zero
  have hn0 : totalFee n ≠0 := Finset.prod_ne_zero_iff.mpr hnz
  apply (Nat.factorization_le_iff_dvd hn0 (cap_pos _).ne').mp
  intro l
  unfold totalFee
  rw [Nat.factorization_prod_apply hnz]
  by_cases hl : l ∈ n.divisors.card.primeFactors
  · rw [Finset.sum_eq_single_of_mem l hl]
    · have hp := (Nat.mem_primeFactors.mp hl).1
      rw [hp.factorization_pow,Finsupp.single_eq_same]
      apply Finset.sup_le
      intro p hp'
      exact (hp.pow_dvd_iff_le_factorization (cap_pos _).ne').mp (lift_tri hn hp' hp)
    · intro q hq hne
      rw [(Nat.mem_primeFactors.mp hq).1.factorization_pow,Finsupp.single_eq_of_ne (Ne.symm hne)]
  · apply le_trans _ (Nat.zero_le _)
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro q hq
    have hne : l ≠ q := by intro h;subst q;contradiction
    rw [(Nat.mem_primeFactors.mp hq).1.factorization_pow,Finsupp.single_eq_of_ne hne]

theorem total_debt {n y s : ℕ} (hn : 0<n) (hs : 0<s) (ha : a n = (σ 1 n:ℤ))
    (hi : s*σ 1 n = y*n) :
    debt (totalFee n) (cap n) ∣ purse n y ∧
      2^(ext n y).card * debt (totalFee n) (cap n) < 4*s :=
  compensating hn hs ha hi (total_tri hn)

def area (n : ℕ) := ∏ q ∈ oddset n, (q-1)

theorem area_eq (n : ℕ) : area n = 2^(oddset n).card * cap n := by
  unfold area cap
  rw [← Finset.prod_const,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have ho := Nat.odd_iff.mp (odd_prime hq).2.1
  unfold half
  omega

theorem balanced {n y s D U : ℕ} (hn : 0<n) (hs : 0<s) (ha : a n = (σ 1 n:ℤ))
    (hi : s*σ 1 n = y*n) (hD : 0<D)
    (hd : ∀ l : ℕ, l.Prime → (cohort n l).card ≤ D)
    (hb : area n ^ D ≤ U^D * n.divisors.card) :
    2^((oddset n).card+(ext n y).card) < 8*s*U := by
  obtain ⟨hy,h4⟩ := small_num hn ha hs hi le_rfl
  have hc := cap_pos (σ 1 n)
  have ht := Nat.le_of_dvd (show 0<(2*cap (σ 1 n))^D by positivity) (dispersed hn hd)
  have hm := hb.trans (Nat.mul_le_mul_left (U^D) ht)
  rw [← mul_pow,Nat.pow_le_pow_iff_left hD.ne',area_eq] at hm
  have hu : 0<U := by
    by_contra! h0
    have h := Nat.mul_pos (show 0<2^(oddset n).card by positivity) (cap_pos n)
    rw [show U=0 by omega,zero_mul] at hm
    omega
  have hg := Nat.le_of_dvd (Nat.mul_pos (cap_pos n) (purse_pos n y)) (cap_split hn hy hi)
  have hk := hm.trans (Nat.mul_le_mul_left U (Nat.mul_le_mul_left 2 hg))
  have hq := Nat.mul_le_mul_right (2^(ext n y).card) hk
  have hf := Nat.mul_lt_mul_of_pos_left ((purse_bound (n:=n) hy).trans_lt h4)
      (Nat.mul_pos (Nat.mul_pos hu (show 0<2 by decide)) (cap_pos n))
  apply Nat.lt_of_mul_lt_mul_right (a:=cap n)
  rw [pow_add]
  linarith only [hq,hf]

end IndependentR12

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
#print axioms IndependentR12.T_mul
#print axioms IndependentR12.T_pp
#print axioms IndependentR12.T_pos
#print axioms IndependentR12.P_T
#print axioms IndependentR12.K_mul
#print axioms IndependentR12.K_pp
#print axioms IndependentR12.K_pp_le
#print axioms IndependentR12.K_pp_ge
#print axioms IndependentR12.K_ge
#print axioms IndependentR12.K_nonneg
#print axioms IndependentR12.strict_sigma
#print axioms IndependentR12.c_mul
#print axioms IndependentR12.c_pp
#print axioms IndependentR12.r_mul
#print axioms IndependentR12.r_pp
#print axioms IndependentR12.c_mono
#print axioms IndependentR12.sparse_left
#print axioms IndependentR12.T_large
#print axioms IndependentR12.K_join
#print axioms IndependentR12.K_large
#print axioms IndependentR12.K_upper
#print axioms IndependentR12.suffix_abundance
#print axioms IndependentR12.K_upper_hit
#print axioms IndependentR12.coupled
#print axioms IndependentR12.abundance_gap
#print axioms IndependentR12.force_block
#print axioms IndependentR12.block_bound
#print axioms IndependentR12.prefix_step
#print axioms IndependentR12.uniform_prefix
#print axioms IndependentR12.uniform_numerator
#print axioms IndependentR12.uniform_denominator
#print axioms IndependentR12.c_eq_card
#print axioms IndependentR12.is_u
#print axioms IndependentR12.unit_fermat
#print axioms IndependentR12.geo_pp
#print axioms IndependentR12.geo_pos
#print axioms IndependentR12.geo_mul
#print axioms IndependentR12.geo_pair
#print axioms IndependentR12.geo_divides
#print axioms IndependentR12.geo_one_mod
#print axioms IndependentR12.geo_order
#print axioms IndependentR12.sigma_geo_prod
#print axioms IndependentR12.powers_pay
#print axioms IndependentR12.in_sigma
#print axioms IndependentR12.support_compression
#print axioms IndependentR12.site_charge
#print axioms IndependentR12.sites_card
#print axioms IndependentR12.split_count
#print axioms IndependentR12.two_case
#print axioms IndependentR12.height_of_base
#print axioms IndependentR12.small_num
#print axioms IndependentR12.sites_uniform
#print axioms IndependentR12.compressed_family
#print axioms IndependentR12.geo_ramified
#print axioms IndependentR12.geo_rich
#print axioms IndependentR12.wc_mul
#print axioms IndependentR12.wc_mono
#print axioms IndependentR12.geo_multiplicity
#print axioms IndependentR12.sigma_weight
#print axioms IndependentR12.charge_divisors
#print axioms IndependentR12.wc_small
#print axioms IndependentR12.recv_count
#print axioms IndependentR12.bounded_receivers
#print axioms IndependentR12.finite_receivers
#print axioms IndependentR12.full_order
#print axioms IndependentR12.two_rich
#print axioms IndependentR12.prim_rich
#print axioms IndependentR12.odd_prime
#print axioms IndependentR12.cap_pos
#print axioms IndependentR12.half_power
#print axioms IndependentR12.layer
#print axioms IndependentR12.tri_ge
#print axioms IndependentR12.tri_eq
#print axioms IndependentR12.lift_tri
#print axioms IndependentR12.lift_order
#print axioms IndependentR12.all_lengths
#print axioms IndependentR12.dispersed
#print axioms IndependentR12.purse_pos
#print axioms IndependentR12.cap_split
#print axioms IndependentR12.purse_bound
#print axioms IndependentR12.pay_debt
#print axioms IndependentR12.compensating
#print axioms IndependentR12.tri_debt
#print axioms IndependentR12.total_tri
#print axioms IndependentR12.total_debt
#print axioms IndependentR12.area_eq
#print axioms IndependentR12.balanced

end OeisA245212
