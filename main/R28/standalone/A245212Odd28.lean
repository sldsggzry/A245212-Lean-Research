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

/-- An integral parametrization. Both equalities involve the same integer q. -/
theorem solution_iff (k : ℕ) {m : ℕ} (hm : Odd m) :
    a (2^k*m) = (σ 1 (2^k*m) : ℤ) ↔
    ∃ q : ℤ, L m = 2^(k+1)*q ∧ ((k : ℤ)+1)*H m = (2^(k+1)-1)*q := by
  change a (2^k*m) = S (2^k*m) ↔ _
  rw [← sub_eq_zero]
  change D (2^k*m) = 0 ↔ _
  rw [ray k hm]
  constructor
  · intro h
    refine ⟨L m - (k+1 : ℤ)*H m, ?_, ?_⟩ <;> linarith only [h]
  · rintro ⟨q, hq, ht⟩
    rw [hq, mul_right_comm ((k : ℤ)+1), ht]
    ring

/-- In particular every solution passes a 2-adic divisibility test on its odd part. -/
theorem dyadic_obstruction (k : ℕ) {m : ℕ} (hm : Odd m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    (2:ℤ)^(k+1) ∣ F m - S m := by
  obtain ⟨q, hq, _⟩ := (solution_iff k hm).mp ha
  exact ⟨q, hq⟩

/-- Exact signed formula for one odd prime in the support. -/
theorem pp_defect (k : ℕ) {p : ℕ} (hp : p.Prime) (ho : Odd p) (e : ℕ) :
    D (2^k * p^e) =
      ((2^(k+1)-1) * (p : ℤ) - (k+1 : ℤ)*2^(k+1)) * H (p^e) := by
  rw [ray k (ho.pow : Odd (p ^ e)), L_pp hp]
  ring

/-- In particular the defect never vanishes at 2^k times a nontrivial odd prime power. -/
theorem exclude_one_odd_prime (k : ℕ) {p : ℕ} (hp : p.Prime) (ho : Odd p)
    {e : ℕ} (he : 0 < e) :
    a (2^k*p^e) ≠ (σ 1 (2^k*p^e) : ℤ) := by
  intro ha
  have hd : D (2^k*p^e) = 0 := sub_eq_zero.mpr ha
  rw [pp_defect k hp ho] at hd
  have hh := H_pos (Nat.one_lt_pow he.ne' hp.one_lt)
  have hc := (mul_eq_zero.mp hd).resolve_right hh.ne'
  have hpe : (2:ℤ) ∣ (p:ℤ) := by
    refine ⟨2^k*((p:ℤ) - ((k:ℤ)+1)), ?_⟩
    rw [pow_succ] at hc
    linarith only [hc]
  have hpe' : 2 ∣ p := by exact_mod_cast hpe
  rw [Nat.odd_iff] at ho
  omega

/-- For odd prime powers the sign is strictly positive. -/
theorem odd_prime_power_strict {p : ℕ} (hp : p.Prime) (ho : Odd p)
    {e : ℕ} (he : 0 < e) : (σ 1 (p^e) : ℤ) < a (p^e) := by
  have h := pp_defect 0 hp ho e
  norm_num at h
  have hp3 : (2:ℤ) < (p:ℤ) := by
    have := hp.two_le
    rw [Nat.odd_iff] at ho
    omega
  have hh := H_pos (Nat.one_lt_pow he.ne' hp.one_lt)
  apply sub_pos.mp
  change 0 < D (p^e)
  rw [h]
  exact mul_pos (sub_pos.mpr hp3) hh

/-- The stated equivalence for every number with at most one odd prime in its support. -/
theorem conjecture_two_times_prime_pow (k : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    a (2^k*p^e) = (σ 1 (2^k*p^e) : ℤ) ↔ ∃ j : ℕ, 2^k*p^e = 2^j := by
  refine ⟨fun ha => ?_, sufficiency⟩
  by_cases ht : p = 2
  · subst p
    exact ⟨k+e, (pow_add 2 k e).symm⟩
  by_cases he : e = 0
  · exact ⟨k, by simp [he]⟩
  exact (exclude_one_odd_prime k hp (hp.odd_of_ne_two ht) (by omega : 0 < e) ha).elim


/-- The unweighted sum is at most the number of divisors times n. -/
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

/-- Slack in the Euler-totient bound. -/
def E (m : ℕ) : ℤ := (m:ℤ)*(P m-S m) - (m.totient:ℤ)*L m

theorem E_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : E (p^e) = 0 := by
  cases e with
  | zero => simp [E, L, F, P, S]
  | succ e =>
    have h := L_pp hp (e+1)
    unfold L H at h
    unfold E L
    rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_sub hp.one_le,
      Nat.cast_one, Nat.cast_pow, Nat.cast_pow, pow_succ]
    linarith only [congrArg (fun t : ℤ => (p:ℤ)^e*t) h]

theorem E_coprime_pos {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (hc : x.Coprime y)
    (ex : 0 ≤ E x) (ey : 0 ≤ E y) : 0 < E (x*y) := by
  have sx : 0 < S x := by
    unfold S
    exact_mod_cast ArithmeticFunction.sigma_pos 1 x (by omega)
  have sy : 0 < S y := by
    unfold S
    exact_mod_cast ArithmeticFunction.sigma_pos 1 y (by omega)
  have py : 0 < P y := sy.trans_le (S_le_P y)
  have fx : (0:ℤ) < x.totient := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < x))
  have fy : (0:ℤ) < y.totient := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < y))
  have dx : 0 < (x:ℤ) - x.totient := sub_pos.mpr (by exact_mod_cast Nat.totient_lt x hx)
  have dy : 0 < (y:ℤ) - y.totient := sub_pos.mpr (by exact_mod_cast Nat.totient_lt y hy)
  have lx := L_pos hx
  have ly := L_pos hy
  have balance : E (x*y) =
      E x * y * P y + (x.totient:ℤ)*L x * (E y + ((y:ℤ)-y.totient)*S y) +
      (x:ℤ)*S x*E y + ((x:ℤ)-x.totient)*y.totient*S x*L y := by
    unfold E L
    rw [P_mul hc, S_mul hc, F_mul hc, Nat.totient_mul hc, Nat.cast_mul, Nat.cast_mul]
    ring
  rw [balance]
  positivity

/-- Equivalent to m(F−P) ≤ (m−φ(m))(F−S). Sharp for prime powers. -/
theorem E_nonneg (m : ℕ) : 0 ≤ E m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp [E]
  | one => simp [E, L, F, P, S]
  | prime_pow p e hp _ => exact (E_prime_pow hp e).ge
  | coprime a b ha hb hc ia ib => exact (E_coprime_pos ha hb hc ia ib).le

/-- An unconditional sufficient criterion for strict positivity on a dyadic ray. -/
theorem positive_of_totient (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1 < m)
    (h : ((k:ℤ)+1)*2^(k+1)*((m:ℤ)-m.totient) < (2^(k+1)-1)*(m:ℤ)) :
    (σ 1 (2^k*m) : ℤ) < a (2^k*m) := by
  have hL := L_pos hm1
  have hE := E_nonneg m
  have hb : 0 < ((k:ℤ)+1) * 2^(k+1) := by positivity
  have balance : (m:ℤ) * D (2^k*m) =
      ((2^(k+1)-1)*(m:ℤ) - ((k:ℤ)+1)*2^(k+1)*((m:ℤ)-m.totient))*L m +
      ((k:ℤ)+1)*2^(k+1)*E m := by
    rw [ray k hm]
    unfold E L H
    ring
  have hpos : 0 < (m:ℤ)*D (2^k*m) := by
    rw [balance]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hL) (mul_nonneg hb.le hE)
  apply sub_pos.mp
  change 0 < D (2^k*m)
  exact pos_of_mul_pos_right hpos (by positivity)

/-- For example, all odd n > 1 with 2φ(n) > n have a(n) > σ(n). -/
theorem odd_totient_strict {n : ℕ} (hn : Odd n) (hn1 : 1 < n) (ht : n < 2*n.totient) :
    (σ 1 n : ℤ) < a n := by
  have h := positive_of_totient 0 hn hn1 (by norm_num; omega)
  simpa using h

/-- In particular, two different odd primes occurring to any positive powers
    still give strict positivity. Their names are ordered to avoid duplication. -/
theorem odd_two_prime_strict {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (hpq : p < q) (e f : ℕ) :
    (σ 1 (p^(e+1)*q^(f+1)) : ℤ) < a (p^(e+1)*q^(f+1)) := by
  apply odd_totient_strict (op.pow.mul oq.pow)
  · exact one_lt_mul_of_lt_of_le (Nat.one_lt_pow (by omega) hp.one_lt)
      (Nat.one_lt_pow (by omega) hq.one_lt).le
  · have hc := ((Nat.coprime_primes hp hq).mpr hpq.ne).pow (e+1) (f+1)
    rw [Nat.totient_mul hc, Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hq]
    have hsmall : p*q < 2*((p-1)*(q-1)) := by
      have h3 : 3 ≤ p := by have := hp.two_le; rw [Nat.odd_iff] at op; omega
      have h5 : 5 ≤ q := by rw [Nat.odd_iff] at oq; omega
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h3
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h5
      rw [show 3+u-1 = 2+u by omega, show 5+v-1 = 4+v by omega]
      nlinarith
    calc
      _ = (p^e*q^f)*(p*q) := by ring
      _ < (p^e*q^f)*(2*((p-1)*(q-1))) :=
        Nat.mul_lt_mul_of_pos_left hsmall (mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos))
      _ = _ := by ring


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


def SupportProd (g : ℕ → ℕ → ℤ) (m : ℕ) : ℤ :=
  ∏ p ∈ m.primeFactors, g p (m.factorization p)

theorem SupportProd.mul (g : ℕ → ℕ → ℤ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    SupportProd g (x*y) = SupportProd g x * SupportProd g y := by
  unfold SupportProd
  rw [Nat.primeFactors_mul hx.ne' hy.ne', Finset.prod_union hc.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ y from fun hd =>
          Finset.disjoint_left.mp hc.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hy.ne'⟩)), add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ x from fun hd =>
          Finset.disjoint_left.mp hc.symm.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hx.ne'⟩)), zero_add]

theorem SupportProd.pp (g : ℕ → ℕ → ℤ) {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    SupportProd g (p^e) = g p e := by
  simp only [SupportProd, Nat.primeFactors_prime_pow he.ne' hp,
    hp.factorization_pow, Finset.prod_singleton, Finsupp.single_eq_same]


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


theorem one_block6 {x : ℕ} (hx : 1<x) (hs : x.primeFactors.card ≤ 1) :
    ∃ p e : ℕ, p.Prime ∧ x=p^(e+1) := by
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr hx
  have hcard := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hx)
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (show x.primeFactors.card=1 by omega)
  have hpq : p=q := by simpa [hq] using hp
  have he := support_pos hp
  obtain ⟨e,heq⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  refine ⟨p,e,(Nat.mem_primeFactors.mp hp).1,?_⟩
  calc
    x = ∏ r ∈ x.primeFactors, r^(x.factorization r) :=
      Nat.prod_primeFactors_pow_factorization (by omega)
    _ = p^(e+1) := by rw [hq, Finset.prod_singleton, ← hpq, heq]

theorem three_blocks6 {n : ℕ} (hn : 0<n)
    (hne : ¬∃ j : ℕ, n=2^j) (ha : a n = (σ 1 n : ℤ)) :
    3 ≤ n.primeFactors.card := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hne ⟨0,rfl⟩).elim
  | prime_pow p e hp _ =>
    have hu := conjecture_two_times_prime_pow 0 hp e
    simp only [pow_zero,one_mul] at hu
    exact (hne (hu.mp ha)).elim
  | coprime x y hx hy hc _ _ =>
    rw [Nat.primeFactors_mul (by omega : x≠0) (by omega : y≠0),
        Finset.card_union_of_disjoint hc.disjoint_primeFactors]
    by_contra! hle
    have := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hx)
    have := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hy)
    obtain ⟨p,e,hp,rfl⟩ := one_block6 hx (by omega)
    obtain ⟨q,f,hq,rfl⟩ := one_block6 hy (by omega)
    by_cases hp2 : p=2
    · subst p; exact hne ((conjecture_two_times_prime_pow _ hq _).mp ha)
    by_cases hq2 : q=2
    · subst q; rw [mul_comm] at ha hne
      exact hne ((conjecture_two_times_prime_pow _ hp _).mp ha)
    have hnep : p≠q := by
      intro he
      subst q
      have hnot := Finset.disjoint_left.mp hc.disjoint_primeFactors
        (show p ∈ (p^(e+1)).primeFactors by rw [Nat.primeFactors_prime_pow (by omega) hp];simp)
      exact hnot (by rw [Nat.primeFactors_prime_pow (by omega) hp];simp)
    rcases lt_or_gt_of_ne hnep with h|h
    · exact (odd_two_prime_strict hp hq (hp.odd_of_ne_two hp2)
        (hq.odd_of_ne_two hq2) h e f).ne' ha
    · rw [mul_comm] at ha
      exact (odd_two_prime_strict hq hp (hq.odd_of_ne_two hq2)
        (hp.odd_of_ne_two hp2) h f e).ne' ha


theorem P_pp_pos {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 < P (p^e) := by
  rw [P_pp hp]
  have := hp.pos
  positivity


theorem S_block {p : ℕ} (hp : p.Prime) (x y : ℕ) :
    S (p^(x+y+1)) = S (p^x) + (p:ℤ)^(x+1)*S (p^y) := by
  induction y with
  | zero => simp [S_step hp, show S 1 = 1 by simp [S]]
  | succ y ih =>
    rw [show x+y.succ+1=(x+y+1)+1 by omega, S_step hp (x+y+1), ih, S_step hp y,
      show x+y+1+1=(x+1)+(y+1) by omega, pow_add]
    ring


theorem S_double {p : ℕ} (hp : p.Prime) (t : ℕ) :
    S (p^(2*(2*t+1)+1)) = (1+(p:ℤ)^(2*t+2))*S (p^(2*t+1)) := by
  rw [show 2*(2*t+1)+1=2*t+1+(2*t+1)+1 by omega, S_block hp (2*t+1) (2*t+1)]
  ring


theorem S_even_power {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    Odd (S (p^(2*t))) := by
  have op : Odd (p:ℤ) := by rw [Int.odd_iff]; rw [Nat.odd_iff] at ho; omega
  induction t with
  | zero => simp [S]
  | succ t ih =>
    rw [show 2*(t+1)=2*t+1+1 by omega, S_step hp, S_step hp, add_assoc]
    exact ih.add_even (op.pow.add_odd op.pow)

theorem S_odd_power {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    Even (S (p^(2*t+1))) := by
  have op : Odd (p:ℤ) := by rw [Int.odd_iff]; rw [Nat.odd_iff] at ho; omega
  rw [S_step hp]
  exact (S_even_power hp ho t).add_odd op.pow

theorem F_mod_two {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    F (p^(2*t)) % 2 = ((t:ℤ)+1)%2 ∧ F (p^(2*t+1)) % 2 = ((t:ℤ)+1)%2 := by
  have op : Odd (p:ℤ) := by rw [Int.odd_iff]; rw [Nat.odd_iff] at ho; omega
  have step (u : ℕ) : F (p^(u+1)) % 2 = (F (p^u) % 2 + (((u:ℤ)+2)%2)) % 2 := by
    rw [F_step hp, P_pp hp, Int.add_emod, Int.mul_emod,
      Int.odd_iff.mp (op.pow : Odd ((p:ℤ)^(u+1))), one_mul]
    push_cast
    omega
  induction t with
  | zero => rw [mul_zero, step 0]; norm_num [F, P]
  | succ t ih =>
    have h : F (p^(2*(t+1))) % 2 = ((t:ℤ)+2)%2 := by
      rw [show 2*(t+1)=2*t+1+1 by omega, step, ih.2]
      omega
    rw [step (2*(t+1)), h]
    omega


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


theorem tau_floor6 {n : ℕ} (hn : 0<n) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn.ne',← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => by omega)
    (fun p hp => by have := support_pos hp;omega)

/-- At least the whole top p-layer of the divisor lattice is lost.
The component x is coprime to p, and all its divisors occur in that layer. -/
theorem layer_loss6 {n d : ℕ} (hn : 0<n) (hd : d ∈ n.properDivisors) :
    ∃ p ∈ n.primeFactors, ∃ x : ℕ, 0<x ∧
      x.primeFactors.card+1=n.primeFactors.card ∧
      n.divisors.card=(n.factorization p+1)*x.divisors.card ∧
      d.divisors.card+x.divisors.card ≤ n.divisors.card := by
  obtain ⟨⟨u,hu⟩,hdn⟩ := Nat.mem_properDivisors.mp hd
  have hu1 : u≠1 := by intro he; rw [he,mul_one] at hu; omega
  obtain ⟨p,hp,v,hv⟩ := Nat.exists_prime_and_dvd hu1
  have hpn : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,⟨d*v,by rw [hu,hv];ring⟩,hn.ne'⟩
  let x := n / p^(n.factorization p)
  have hex := support_pos hpn
  obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero hex.ne'
  have hc : p.Coprime x := Nat.coprime_ordCompl hp hn.ne'
  have hnx : p^(e+1)*x=n := by
    rw [show e+1=n.factorization p by omega]; exact Nat.ordProj_mul_ordCompl_eq_self n p
  have hx : 0<x := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hnx;omega)
  have hpp : 0<p^(e+1) := Nat.pow_pos hp.pos
  have hcard : n.divisors.card = (e+1+1)*x.divisors.card := by
    rw [← hnx,(hc.pow_left _).card_divisors_mul,Nat.divisors_prime_pow hp,
        Finset.card_map,Finset.card_range]
  refine ⟨p,hpn,x,hx,?_,by rw [he];exact hcard,?_⟩
  · rw [← hnx,Nat.primeFactors_mul hpp.ne' hx.ne',
        Finset.card_union_of_disjoint (hc.pow_left _).disjoint_primeFactors,
        Nat.primeFactors_prime_pow (by omega) hp,Finset.card_singleton,add_comm]
  · have hd' : d ∣ p^e*x := by
      refine ⟨v, Nat.mul_left_cancel hp.pos ?_⟩
      calc
        p*(p^e*x) = p^(e+1)*x := by ring
        _ = n := hnx
        _ = p*(d*v) := by rw [hu,hv];ring
    have hle := Finset.card_le_card
      (Nat.divisors_subset_of_dvd (Nat.mul_pos (Nat.pow_pos hp.pos) hx).ne' hd')
    rw [(hc.pow_left _).card_divisors_mul,Nat.divisors_prime_pow hp,
        Finset.card_map,Finset.card_range] at hle
    rw [hcard,add_mul,one_mul]
    omega

/-- An exact proper-divisor slack identity, for any integer cutoff c. -/
theorem slack_identity6 {n : ℕ} (hn : 0<n) (c : ℤ) :
    D n = ((n.divisors.card:ℤ)-c+1)*(2*(n:ℤ)-S n) + (c-2)*n +
      ∑ d ∈ n.properDivisors, (d:ℤ)*((n.divisors.card:ℤ)-d.divisors.card-c) := by
  have hs : S n = (∑ d ∈ n.properDivisors, (d:ℤ)) + n := by
    rw [S,ArithmeticFunction.sigma_one_apply,
      Nat.sum_divisors_eq_sum_properDivisors_add_self,Nat.cast_add,Nat.cast_sum]
  rw [D_eq hn,F_decompose hn,hs]
  simp only [P,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

/-- The parameter c may be as large as τ(n)/(1+max exponent). -/
theorem abundance_cut6 {n c : ℕ} (hn : 1<n) (hc : 2≤c)
    (ht : ∀ p ∈ n.primeFactors, (n.factorization p+1)*c ≤ n.divisors.card) :
    ((n.divisors.card:ℤ)-c+1)*(2*(n:ℤ)-S n) + ((c:ℤ)-2)*n < D n := by
  rw [slack_identity6 (by omega) (c:ℤ)]
  apply lt_add_of_pos_right
  apply Finset.sum_pos'
  · intro d hd
    obtain ⟨p,hp,x,_,_,he,hl⟩ := layer_loss6 (by omega) hd
    have hcx : c≤x.divisors.card := Nat.le_of_mul_le_mul_left
      (by rw [← he]; exact ht p hp) (by omega : 0<n.factorization p+1)
    exact mul_nonneg (Int.natCast_nonneg _) (by omega)
  · obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr hn
    have hh := (Nat.mul_le_mul_right c (by have := support_pos hp;omega :
      2≤n.factorization p+1)).trans (ht p hp)
    exact ⟨1,Nat.mem_properDivisors.mpr ⟨one_dvd _,hn⟩,by simp;omega⟩

theorem support_cut6 {n : ℕ} (hn : 1<n) (hw : 2≤n.primeFactors.card) :
    let c := 2^(n.primeFactors.card-1)
    ((n.divisors.card:ℤ)-(c:ℤ)+1)*(2*(n:ℤ)-S n) + ((c:ℤ)-2)*n < D n := by
  let c : ℕ := 2^(n.primeFactors.card-1)
  have hc : 2≤c := by
    exact (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 : (1:ℕ) ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _,hn⟩
  change ((n.divisors.card:ℤ)-c+1)*(2*(n:ℤ)-S n) + ((c:ℤ)-2)*n < D n
  rw [slack_identity6 (by omega) (c:ℤ)]
  apply lt_add_of_pos_right
  apply Finset.sum_pos'
  · intro d hd
    obtain ⟨p,hp,x,hx,hw',_,hl⟩ := layer_loss6 (by omega) hd
    have hcx : c≤x.divisors.card := by
      rw [show c=2^x.primeFactors.card by unfold c;rw [← hw'];simp]
      exact tau_floor6 hx
    exact mul_nonneg (Int.natCast_nonneg _) (by omega)
  · have hh : 2*c ≤ n.divisors.card := by
      rw [show 2*c=2^n.primeFactors.card by unfold c;rw [← pow_succ',show (n.primeFactors.card-1).succ=n.primeFactors.card by omega]]
      exact tau_floor6 (by omega)
    exact ⟨1,h1,by simp;omega⟩

theorem solution_band6 {n : ℕ} (hn : 0<n) (hne : ¬∃ j : ℕ, n=2^j)
    (ha : a n = (σ 1 n : ℤ)) :
    let c : ℕ := 2^(n.primeFactors.card-1)
    4 ≤ c ∧
    ((c:ℤ)-2)*n < ((n.divisors.card:ℤ)-c+1)*(S n - 2*(n:ℤ)) ∧
    2*(n:ℤ) < S n ∧ S n < 4*(n:ℤ) := by
  let c : ℕ := 2^(n.primeFactors.card-1)
  have hw := three_blocks6 hn hne ha
  have hn1 : 1<n := by
    by_contra! h
    exact hne ⟨0,by simp;omega⟩
  have h4 : 4≤c := (show 4 ≤ (2:ℕ)^2 by decide).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have hτ : c≤n.divisors.card :=
    (Nat.pow_le_pow_right (by omega : 0<2) (Nat.sub_le _ 1)).trans (tau_floor6 hn)
  have h := support_cut6 hn1 (by omega)
  have hd : D n=0 := sub_eq_zero.mpr ha
  change ((n.divisors.card:ℤ)-c+1)*(2*(n:ℤ)-S n)+((c:ℤ)-2)*n < D n at h
  have hi : ((c:ℤ)-2)*n < ((n.divisors.card:ℤ)-c+1)*(S n - 2*(n:ℤ)) := by
    linarith only [h,hd]
  refine ⟨h4,hi,?_,solution_abundancy5 hn ha⟩
  have hh : 0<((c:ℤ)-2)*n := mul_pos (by omega) (by omega)
  exact sub_pos.mp (pos_of_mul_pos_right (hh.trans hi) (by omega))

/-- In particular, the original equivalence holds on the entire
non-abundant region, including every perfect number. -/
theorem conjecture_nonabundant6 {n : ℕ} (hn : 0<n) (hs : S n ≤ 2*(n:ℤ)) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k := by
  refine ⟨fun ha => ?_,sufficiency⟩
  by_contra hne
  exact hs.not_gt (solution_band6 hn hne ha).2.2.1

/-- If the abundancy is integral at a positive solution other than 1,
it could only be 3. -/
theorem integral_ratio6 {n z : ℕ} (hn : 1<n) (ha : a n = (σ 1 n : ℤ))
    (hs : S n = (z:ℤ)*n) : z = 3 := by
  have hn0 : 0<n := by omega
  have hni : (0:ℤ)<n := by omega
  by_cases hne : ∃ j : ℕ, n=2^j
  · obtain ⟨j,rfl⟩ := hne
    rw [S_two,Nat.cast_pow,pow_succ] at hs
    norm_num at hs
    have ht : (1:ℤ)<2^j := by exact_mod_cast hn
    rcases le_or_gt z 1 with hz|hz
    · linarith only [ht,hs,mul_le_mul_of_nonneg_right (by omega : (z:ℤ)≤1)
        (show (0:ℤ)≤2^j by positivity)]
    · have hh := mul_le_mul_of_nonneg_right (by omega : (2:ℤ)≤z) (show (0:ℤ)≤2^j by positivity)
      linarith only [hh,hs]
  obtain ⟨h1,h2⟩ := (solution_band6 hn0 hne ha).2.2
  rw [hs] at h1 h2
  have hl := lt_of_mul_lt_mul_right h1 hni.le
  have hu := lt_of_mul_lt_mul_right h2 hni.le
  omega


theorem sigma_base6 {n : ℕ} (hn : 0<n) : (n:ℤ) ≤ S n := by
  rw [S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum]
  exact Finset.single_le_sum (f:=fun i : ℕ => (i:ℤ)) (fun i _ => Int.natCast_nonneg i)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩)




/-! ## Odd solutions with at most three distinct prime factors
Original target quoted, not assumed:
theorem conjecture (n : ℕ) (h : 0 < n) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k
This file does not prove the unrestricted conjecture.
-/

structure Split17 (n p e b : ℕ) : Prop where
  pr : p.Prime
  pos : 0<b
  cop : p.Coprime b
  eq : n=p^e*b


theorem Split17.s {n p e b : ℕ} (h : Split17 n p e b) : S n=S (p^e)*S b := by
  rw [h.eq,S_mul (h.cop.pow_left _)]

theorem Split17.f {n p e b : ℕ} (h : Split17 n p e b) : F n=F (p^e)*F b := by
  rw [h.eq,F_mul (h.cop.pow_left _)]


theorem stripN19 {s m : ℕ} (h : s.Coprime m) {x:ℤ} (hd : (s:ℤ)∣x*m) : (s:ℤ)∣x := by
  have hh:=Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hh
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (h.dvd_of_dvd_mul_right hh))


theorem equation19 {n : ℕ} (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) :
    2*P n=F n+S n := by
  have h:=D_eq hn
  rw [D,ha] at h;linarith


theorem cancel_unit20 {p:ℕ} (hp:p.Prime) {a b:ℤ} (ha:¬(p:ℤ)∣a)
    {d:ℕ} (hd:(p:ℤ)^d∣b*a) : (p:ℤ)^d∣b := by
  have hc : p.Coprime a.natAbs:=hp.coprime_iff_not_dvd.mpr
    (fun hv=>ha (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hv)))
  rw [←Nat.cast_pow] at hd ⊢
  apply stripN19 (hc.pow_left d)
  rw [Int.natCast_natAbs]
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h];exact hd
  · rw [abs_of_nonpos h,mul_neg];exact dvd_neg.mpr hd

theorem H_unit20 {p e:ℕ} (hp:p.Prime) (he:0<e) : ¬(p:ℤ)∣H (p^e) := by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [H,F_step hp,add_sub_cancel_right]
  intro hd
  have h1 : (p:ℤ)∣F (p^u)-1:=by
    clear hd he
    induction u with
    | zero => simp [F,P]
    | succ u ih =>
      rw [F_step hp,P_pp hp,add_sub_right_comm]
      exact dvd_add ih (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  have h2 : (p:ℤ)∣1:=by simpa using dvd_sub hd h1
  exact hp.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast h2))


def W20 (A B:ℤ) (q b:ℕ) : ℤ := A*F (q^b)+B*S (q^b)

theorem coefficient20 {q:ℕ} (hq:q.Prime) (A B:ℤ) (b:ℕ) :
    ((q:ℤ)-1)^2*W20 A B q b =
    (A*((q:ℤ)-1)*(b+1:ℤ)+B*((q:ℤ)-1)-A)*(q:ℤ)^(b+1) - (B*((q:ℤ)-1)-A) := by
  have h1:=H_coeff hq b
  rw [H,P_pp hq] at h1
  have h2:=S_geom hq b
  rw [W20,pow_succ (q:ℤ) b]
  rw [pow_succ] at h2
  linarith only [congrArg (fun z:ℤ=>((q:ℤ)-1)*A*z) h1,congrArg (fun z:ℤ=>(B*((q:ℤ)-1)-A)*z) h2]


theorem obstruction20 {n p e x:ℕ} (v:Split17 n p e x) (he:0<e) (ha:a n=(σ 1 n:ℤ)) :
    (p:ℤ)^e∣F x-((p:ℤ)-1)*S x := by
  have hn:0<n:=by rw [v.eq];exact Nat.mul_pos (Nat.pow_pos v.pr.pos) v.pos
  have h1:=equation19 hn ha
  rw [v.s,v.f,v.eq,P_mul (v.cop.pow_left _)] at h1
  have h2:=H_coeff v.pr e
  unfold H at h2
  have h3 : (F x-((p:ℤ)-1)*S x)*H (p^e)=(2*P x-F x-S x)*P (p^e):=by
    unfold H;linarith only [h1,congrArg (fun z:ℤ=>S x*z) h2]
  apply cancel_unit20 v.pr (H_unit20 v.pr he)
  rw [h3,P_pp v.pr]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _


theorem F_exact21 {p:ℕ} (hp:p.Prime) (e:ℕ) :
    ((p:ℤ)-1)^2*F (p^e)=(p:ℤ)^(e+1)*(((p:ℤ)-1)*((e:ℤ)+1)-1)+1 := by
  have h:=coefficient20 hp 1 0 e
  rw [W20] at h;linarith only [h]


def b22 (p:ℕ) : ℤ := (p:ℤ)-1


def band26 (f:ℕ→Bool) : ℕ→Bool
  | 0 => true
  | n+1 => (f n) && band26 f n


theorem band26_sound {f:ℕ→Bool} {n j:ℕ} (hb:band26 f n=true) (hj:j<n) : f j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [band26,Bool.and_eq_true] at hb
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hn
    · exact hb.1
    · exact ih hb.2 hn


/-! ### Approx -/
section
set_option maxHeartbeats 3200000


structure Loss28 (h D C T L:ℤ) : Prop where
  d:0<D
  t:0<T
  l:0<L
  le:L≤T
  gap:h*D*(T-L)≤C*T

theorem Loss28.join {h D C T L d c t l:ℤ} (v:Loss28 h D C T L)
    (w:Loss28 h d c t l) (hh:0≤h) :
    Loss28 h (D*d) (C*d+D*c) (T*t) (L*l) := by
  have hd:=v.d;have hd':=w.d
  have ht:=v.t;have ht':=w.t
  refine ⟨mul_pos v.d w.d,mul_pos v.t w.t,mul_pos v.l w.l,
    mul_le_mul v.le w.le w.l.le v.t.le,?_⟩
  have h1:=mul_le_mul_of_nonneg_right v.gap (mul_pos hd' ht').le
  have h2:=mul_le_mul_of_nonneg_left w.gap (mul_pos hd ht).le
  have h3:=mul_nonneg (show 0≤h*D*d by positivity)
    (mul_nonneg (sub_nonneg.mpr v.le) (sub_nonneg.mpr w.le))
  linarith only [h1,h2,h3]

theorem local28 {p e m:ℕ} (hp:p.Prime) (hm:m≤e+1) :
    Loss28 m (b22 p) 1 ((p:ℤ)*P (p^e)) (b22 p*F (p^e)) := by
  have hd:0<b22 p:=by unfold b22;have:=hp.two_le;omega
  have hs:=s5_pos (Nat.pow_pos hp.pos (n:=e))
  have hf:=f5_pos (Nat.pow_pos hp.pos (n:=e))
  have ht:=mul_pos (Int.natCast_pos.mpr hp.pos) (P_pp_pos hp e)
  have h0:(p:ℤ)*P (p^e)-b22 p*F (p^e)=S (p^e):=by
    have h:=H_coeff hp e;unfold H at h;unfold b22;linarith only [h]
  refine ⟨hd,ht,mul_pos hd hf,by omega,?_⟩
  rw [h0,mul_assoc,b22,S_geom hp,P_pp hp]
  have h1:=(mul_le_mul_of_nonneg_right (show (m:ℤ)≤(e:ℤ)+1 by omega)
    (show 0≤(p:ℤ)^(e+1) by positivity))
  rw [pow_succ] at h1 ⊢
  linarith only [h1,Int.natCast_nonneg m]

structure Trio28 (p l r i j k:ℕ) : Prop where
  hp:p.Prime
  hl:l.Prime
  hr:r.Prime
  op:Odd p
  ol:Odd l
  orr:Odd r
  pl:p≠l
  pr:p≠r
  lr:l≠r
  i0:0< i
  ij:i≤j
  jk:j≤k
  eq:a (p^i*(l^j*r^k))=(σ 1 (p^i*(l^j*r^k)):ℤ)

variable {p l r i j k:ℕ}

theorem Trio28.pt (v:Trio28 p l r i j k) : 0<p^i*(l^j*r^k):=
  Nat.mul_pos (Nat.pow_pos v.hp.pos) (Nat.mul_pos (Nat.pow_pos v.hl.pos) (Nat.pow_pos v.hr.pos))

theorem Trio28.plr (v:Trio28 p l r i j k) : (p^i).Coprime (l^j*r^k) :=
  ((Nat.coprime_primes v.hp v.hl).mpr v.pl |>.pow i j).mul_right
    ((Nat.coprime_primes v.hp v.hr).mpr v.pr |>.pow i k)

theorem Trio28.lrc (v:Trio28 p l r i j k) : (l^j).Coprime (r^k) :=
  ((Nat.coprime_primes v.hl v.hr).mpr v.lr).pow j k

theorem Trio28.full (v:Trio28 p l r i j k) :
    F (p^i)*(F (l^j)*F (r^k))+S (p^i)*(S (l^j)*S (r^k))=
    2*P (p^i)*(P (l^j)*P (r^k)) := by
  have h:=equation19 v.pt v.eq
  rw [F_mul v.plr,S_mul v.plr,P_mul v.plr,F_mul v.lrc,S_mul v.lrc,P_mul v.lrc] at h
  linarith only [h]

theorem Trio28.band (v:Trio28 p l r i j k) :
    2*(p:ℤ)^i*((l:ℤ)^j*(r:ℤ)^k)<S (p^i)*(S (l^j)*S (r^k)) ∧
    S (p^i)*(S (l^j)*S (r^k))<4*(p:ℤ)^i*((l:ℤ)^j*(r:ℤ)^k) := by
  have h0:¬∃ t:ℕ,p^i*(l^j*r^k)=2^t:=by
    intro h
    obtain ⟨t,ht⟩:=h
    have hd:p∣2^t:=ht ▸ (dvd_mul_of_dvd_left (dvd_pow_self p v.i0.ne') _)
    have hh:=v.op
    have he:=Nat.le_of_dvd (by decide:0<2) (v.hp.dvd_of_dvd_pow hd)
    have hu:=v.hp.two_le
    rw [Nat.odd_iff] at hh;omega
  have h:=(solution_band6 v.pt h0 v.eq).2.2
  rw [S_mul v.plr,S_mul v.lrc,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_pow] at h
  rw [mul_assoc 2,mul_assoc 4]
  exact h


end

/-! ### Support -/
section
set_option maxHeartbeats 3200000


variable {p l r i j k:ℕ}

theorem diff28 {d:ℕ} (hd:d.Prime) : 0<b22 d := by unfold b22;have:=hd.two_le;omega

theorem pp_limit28 {d:ℕ} (hd:d.Prime) (e:ℕ) :
    b22 d*S (d^e)≤d*(d:ℤ)^e := by
  rw [b22,S_geom hd,pow_succ];linarith

theorem Trio28.surplus (v:Trio28 p l r i j k) :
    2*b22 p*(b22 l*b22 r)<(p:ℤ)*l*r := by
  have h1:=mul_pos (diff28 v.hl) (s5_pos (Nat.pow_pos v.hl.pos (n:=j)))
  have h2:=mul_pos (diff28 v.hr) (s5_pos (Nat.pow_pos v.hr.pos (n:=k)))
  have h3:=mul_le_mul (pp_limit28 v.hl j) (pp_limit28 v.hr k) h2.le
    (h1.le.trans (pp_limit28 v.hl j))
  have h4:=mul_le_mul (pp_limit28 v.hp i) h3 (mul_pos h1 h2).le (by positivity)
  have h5:=mul_lt_mul_of_pos_left v.band.1
    (mul_pos (diff28 v.hp) (mul_pos (diff28 v.hl) (diff28 v.hr)))
  apply lt_of_mul_lt_mul_right _ (show 0≤(p:ℤ)^i*((l:ℤ)^j*(r:ℤ)^k) by positivity)
  linarith only [h4,h5]

theorem short28 {p l r:ℕ} (hp:p.Prime) (hl:l.Prime) (hr:r.Prime)
    (ol:Odd l) (orr:Odd r) (hne:l≠r)
    (hs:2*b22 p*(b22 l*b22 r)<(p:ℤ)*l*r) : p<17 := by
  have hl0:=hl.two_le;have hr0:=hr.two_le
  have hol:=Nat.odd_iff.mp ol
  have hor:=Nat.odd_iff.mp orr
  by_contra! hh
  have h1:16*(p:ℤ)≤17*b22 p:=by unfold b22;omega
  have h2:8*(l:ℤ)*r≤15*b22 l*b22 r:=by
    have h3:2*(l:ℤ)≤3*b22 l:=by unfold b22;omega
    have h4:2*(r:ℤ)≤3*b22 r:=by unfold b22;omega
    by_cases h5:5≤l
    · have h6:4*(l:ℤ)≤5*b22 l:=by unfold b22;omega
      linarith only [mul_le_mul h6 h4 (by positivity) (by have:=diff28 hl;positivity)]
    · have h6:4*(r:ℤ)≤5*b22 r:=by unfold b22;omega
      linarith only [mul_le_mul h3 h6 (by positivity) (by have:=diff28 hl;positivity)]
  have h3:=mul_le_mul h1 h2 (by positivity) (by have:=diff28 hp;positivity)
  linarith only [h3,hs,mul_pos (diff28 hp) (mul_pos (diff28 hl) (diff28 hr))]

def Code28 (x:ℕ) : Prop := x=3 ∨ x=5 ∨ x=7 ∨ x=11 ∨ x=13

theorem code28 {x:ℕ} (hx:x.Prime) (ho:Odd x) (hs:x<17) : Code28 x := by
  have hn:x≠9:=by intro hh;subst x;exact absurd hx (by decide)
  have hm:x≠15:=by intro hh;subst x;exact absurd hx (by decide)
  have hh:=hx.two_le;rw [Nat.odd_iff] at ho
  unfold Code28;omega

theorem Trio28.codes (v:Trio28 p l r i j k) : Code28 p ∧ Code28 l ∧ Code28 r := by
  have h:=v.surplus
  exact ⟨code28 v.hp v.op (short28 v.hp v.hl v.hr v.ol v.orr v.lr h),
    code28 v.hl v.ol (short28 v.hl v.hp v.hr v.op v.orr v.pr (by linarith only [h])),
    code28 v.hr v.orr (short28 v.hr v.hp v.hl v.op v.ol v.pl (by linarith only [h]))⟩


end

/-! ### Check -/
section
set_option maxHeartbeats 3200000


def fn28 (p i:ℕ) := (p^(i+1)*((p-1)*(i+1)-1)+1)/(p-1)^2
def sn28 (p i:ℕ) := (p^(i+1)-1)/(p-1)
def pn28 (p i:ℕ) := p^i*(i+1)

def same28 (p l r i j:ℕ) : Bool :=
  Nat.beq (fn28 p i*(fn28 l j*fn28 r j)+sn28 p i*(sn28 l j*sn28 r j))
    (2*pn28 p i*(pn28 l j*pn28 r j))

def rem28 (p l r i j d:ℕ) : Bool :=
  Nat.beq (Nat.mod (fn28 p i*fn28 l j) (r^d)) (Nat.mod ((r-1)*sn28 p i*sn28 l j) (r^d))

def leaf28 (p l r i j:ℕ) : Bool :=
  (rem28 p l r i j (j+1)).not && ((rem28 p l r i j j).not || (same28 p l r i j).not)

def top28 (p l r i:ℕ) := fn28 p i*l*r
def sub28 (p l r i:ℕ) := 2*pn28 p i*((l-1)*(r-1))

def second28 (p l r i:ℕ) : ℕ :=
  let t:=top28 p l r i
  let s:=sub28 p l r i
  if Nat.ble t s then 4*p^i*((l-1)*(r-1))/(s-t)
  else t*((l-1)+(r-1))/((t-s)*((l-1)*(r-1)))

def line28 (p l r i:ℕ) : Bool :=
  (Nat.beq (top28 p l r i) (sub28 p l r i)).not &&
    band26 (fun a=>leaf28 p l r i (i+a)) (second28 p l r i+1-i)

def mass28 (p l r:ℕ) := (p-1)*((l-1)*(r-1))

def first28 (p l r:ℕ) :=
  p*l*r*((l-1)*(r-1)+(p-1)*((l-1)+(r-1)))/((p*l*r-2*mass28 p l r)*mass28 p l r)

def visit28 (p l r:ℕ) : Bool :=
  Nat.beq p l || Nat.beq p r || Nat.beq l r || Nat.ble (p*l*r) (2*mass28 p l r) ||
  band26 (fun a=>line28 p l r (a+1)) (first28 p l r)

def codeAt28 : ℕ→ℕ
  | 0 => 3
  | 1 => 5
  | 2 => 7
  | 3 => 11
  | _ => 13

def grid28 := band26 (fun i=>band26 (fun j=>band26 (fun k=>
  visit28 (codeAt28 i) (codeAt28 j) (codeAt28 k)) 5) 5) 5


end

/-! ### Bounds -/
section
set_option maxHeartbeats 3200000


variable {p l r i j k:ℕ}

def Top28 (p l r i:ℕ) := F (p^i)*l*r
def Sub28 (p l r i:ℕ) := 2*P (p^i)*(b22 l*b22 r)

theorem Trio28.first (v:Trio28 p l r i j k) :
    ((i:ℤ)+1)*((p:ℤ)*l*r-2*b22 p*(b22 l*b22 r))*(b22 p*(b22 l*b22 r))≤
    (p:ℤ)*l*r*(b22 l*b22 r+b22 p*(b22 l+b22 r)) := by
  have hp:=local28 v.hp (le_refl (i+1))
  have hl:=local28 v.hl (by have:=v.ij;omega:i+1≤j+1)
  have hr:=local28 v.hr (by have:=v.ij;have:=v.jk;omega:i+1≤k+1)
  have hw:=(hp.join (hl.join hr (by positivity)) (by positivity)).gap
  push_cast at hw
  have hs:=mul_pos (s5_pos (Nat.pow_pos v.hp.pos (n:=i)))
    (mul_pos (s5_pos (Nat.pow_pos v.hl.pos (n:=j))) (s5_pos (Nat.pow_pos v.hr.pos (n:=k))))
  have he:F (p^i)*(F (l^j)*F (r^k))≤2*P (p^i)*(P (l^j)*P (r^k)):=by
    linarith only [v.full,hs]
  have hd:=mul_pos (diff28 v.hp) (mul_pos (diff28 v.hl) (diff28 v.hr))
  have he':=mul_le_mul_of_nonneg_left he
    (show 0≤((i:ℤ)+1)*(b22 p*(b22 l*b22 r))^2 by positivity)
  apply le_of_mul_le_mul_right _ (mul_pos (P_pp_pos v.hp i)
    (mul_pos (P_pp_pos v.hl j) (P_pp_pos v.hr k)))
  linarith only [hw,he']

theorem Trio28.second (v:Trio28 p l r i j k) :
    ((j:ℤ)+1)*(Top28 p l r i-Sub28 p l r i)*(b22 l*b22 r)≤
    Top28 p l r i*(b22 l+b22 r) := by
  have hl:=local28 v.hl (le_refl (j+1))
  have hr:=local28 v.hr (by have:=v.jk;omega:j+1≤k+1)
  have hw:=(hl.join hr (by positivity)).gap
  push_cast at hw
  have hw':=mul_le_mul_of_nonneg_left hw (f5_pos (Nat.pow_pos v.hp.pos (n:=i))).le
  have hs:=mul_pos (s5_pos (Nat.pow_pos v.hp.pos (n:=i)))
    (mul_pos (s5_pos (Nat.pow_pos v.hl.pos (n:=j))) (s5_pos (Nat.pow_pos v.hr.pos (n:=k))))
  have he:F (p^i)*(F (l^j)*F (r^k))≤2*P (p^i)*(P (l^j)*P (r^k)):=by
    linarith only [v.full,hs]
  have he':=mul_le_mul_of_nonneg_left he
    (show 0≤((j:ℤ)+1)*(b22 l*b22 r)^2 by positivity)
  apply le_of_mul_le_mul_right _ (mul_pos (P_pp_pos v.hl j) (P_pp_pos v.hr k))
  unfold Top28 Sub28
  linarith only [hw',he']

theorem Trio28.other (v:Trio28 p l r i j k) (h:Top28 p l r i≤Sub28 p l r i) :
    ((j:ℤ)+1)*(Sub28 p l r i-Top28 p l r i)≤
    4*(p:ℤ)^i*(b22 l*b22 r) := by
  have hd:=mul_pos (diff28 v.hl) (diff28 v.hr)
  have hw:=((local28 v.hl (m:=0) (e:=j) (by omega)).join
    (local28 v.hr (m:=0) (e:=k) (by omega)) (by positivity)).le
  have hx:=mul_le_mul_of_nonneg_left hw (f5_pos (Nat.pow_pos v.hp.pos (n:=i))).le
  have h1:=mul_le_mul_of_nonneg_left v.band.2.le hd.le
  have h2:=congrArg (fun z:ℤ=>b22 l*b22 r*z) v.full
  have h3:(Sub28 p l r i-Top28 p l r i)*(P (l^j)*P (r^k))≤
      4*(p:ℤ)^i*((l:ℤ)^j*(r:ℤ)^k)*(b22 l*b22 r):=by
    unfold Sub28 Top28
    linarith only [hx,h1,h2]
  have h4:((j:ℤ)+1)*((l:ℤ)^j*(r:ℤ)^k)≤P (l^j)*P (r^k):=by
    rw [P_pp v.hl,P_pp v.hr]
    linarith only [show 0≤((j:ℤ)+1)*(l:ℤ)^j*(r:ℤ)^k*k by positivity]
  have hl:=v.hl.pos;have hr:=v.hr.pos
  apply le_of_mul_le_mul_right _ (show 0<(l:ℤ)^j*(r:ℤ)^k by positivity)
  linarith only [h3,mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr h)]


end

/-! ### Formulas -/
section
set_option maxHeartbeats 3200000


theorem cast_div28 {m d:ℕ} {x:ℤ} (hd:0<d) (hx:0<x) (hm:(m:ℤ)=d*x) :
    (↑(m/d):ℤ)=x := by
  have h0:(x.toNat:ℤ)=x:=Int.toNat_of_nonneg hx.le
  have hu:m=d*x.toNat:=by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul,h0,hm]
  rw [hu,Nat.mul_div_cancel_left _ hd,h0]

variable {p l r i j k:ℕ}

theorem cf28 (hp:p.Prime) (i:ℕ) : (fn28 p i:ℤ)=F (p^i) := by
  unfold fn28
  have hu:=Nat.sub_pos_of_lt hp.one_lt
  have hw:1≤(p-1)*(i+1):=Nat.mul_pos hu (Nat.succ_pos i)
  apply cast_div28 (by positivity) (f5_pos (Nat.pow_pos hp.pos))
  push_cast [Nat.cast_sub hw,Nat.cast_sub hp.one_le]
  exact (F_exact21 hp i).symm

theorem cs28 (hp:p.Prime) (i:ℕ) : (sn28 p i:ℤ)=S (p^i) := by
  unfold sn28
  have hw:1≤p^(i+1):=Nat.pow_pos hp.pos
  apply cast_div28 (Nat.sub_pos_of_lt hp.one_lt) (s5_pos (Nat.pow_pos hp.pos))
  push_cast [Nat.cast_sub hw,Nat.cast_sub hp.one_le]
  exact (S_geom hp i).symm

theorem cp28 (hp:p.Prime) (i:ℕ) : (pn28 p i:ℤ)=P (p^i) := by
  rw [P_pp hp,pn28]
  push_cast;rfl

theorem castb28 (hp:p.Prime) : (↑(p-1):ℤ)=b22 p := by
  rw [Nat.cast_sub hp.one_le,Nat.cast_one,b22]

theorem Trio28.critical (v:Trio28 p l r i j k) : 2*mass28 p l r<p*l*r := by
  apply Int.ofNat_lt.mp
  simp only [mass28,Nat.cast_mul,castb28 v.hp,castb28 v.hl,castb28 v.hr]
  simpa [mul_assoc] using v.surplus

theorem read28 (x:ℕ) (hx:Code28 x) : ∃ i:ℕ, i<5 ∧ x=codeAt28 i := by
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩


end

/-! ### Certified -/
section
set_option maxHeartbeats 3200000


set_option maxHeartbeats 0 in
theorem certified28 : grid28=true := by decide +kernel


end

/-! ### SE -/
section
set_option maxHeartbeats 3200000


variable {p l r i j k:ℕ}

theorem Trio28.rem (v:Trio28 p l r i j k) (d:ℕ) (hd:d≤k) :
    rem28 p l r i j d=true := by
  have hpl:=((Nat.coprime_primes v.hp v.hl).mpr v.pl).pow i j
  have hc:r.Coprime (p^i*l^j):=
    (((Nat.coprime_primes v.hr v.hp).mpr v.pr.symm).pow_right i).mul_right
      (((Nat.coprime_primes v.hr v.hl).mpr v.lr.symm).pow_right j)
  have sp:Split17 (p^i*(l^j*r^k)) r k (p^i*l^j):=
    ⟨v.hr,Nat.mul_pos (Nat.pow_pos v.hp.pos) (Nat.pow_pos v.hl.pos),hc,by ring⟩
  have hu:=(pow_dvd_pow (r:ℤ) hd).trans (obstruction20 sp
    (v.i0.trans_le (v.ij.trans v.jk)) v.eq)
  rw [F_mul hpl,S_mul hpl] at hu
  apply Nat.beq_eq.mpr
  change fn28 p i*fn28 l j ≡ (r-1)*sn28 p i*sn28 l j [MOD r^d]
  symm
  rw [Nat.modEq_iff_dvd,Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    cf28 v.hp,cf28 v.hl,cs28 v.hp,cs28 v.hl,castb28 v.hr,b22,mul_assoc]
  exact hu

theorem Trio28.diag (v:Trio28 p l r i j j) : same28 p l r i j=true := by
  apply Nat.beq_eq.mpr
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_add,Nat.cast_mul,cf28 v.hp,cf28 v.hl,cf28 v.hr,cs28 v.hp,cs28 v.hl,
    cs28 v.hr,cp28 v.hp,cp28 v.hl,cp28 v.hr,Nat.cast_ofNat]
  exact v.full

theorem Trio28.leaf (v:Trio28 p l r i j k) (hc:leaf28 p l r i j=true) : False := by
  rcases eq_or_lt_of_le v.jk with hh|hh
  · subst k
    rw [leaf28,v.rem j le_rfl,v.diag] at hc
    simp at hc
  · rw [leaf28,v.rem (j+1) hh] at hc
    contradiction


end

/-! ### Limits -/
section
set_option maxHeartbeats 3200000


variable {p l r i j k:ℕ}

theorem Trio28.firstOK (v:Trio28 p l r i j k) : i+1≤first28 p l r := by
  have hu:0<mass28 p l r:=Nat.mul_pos (Nat.sub_pos_of_lt v.hp.one_lt)
    (Nat.mul_pos (Nat.sub_pos_of_lt v.hl.one_lt) (Nat.sub_pos_of_lt v.hr.one_lt))
  unfold first28
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.sub_pos_of_lt v.critical) hu)).mpr
  have hd:=(Nat.cast_sub v.critical.le (R:=ℤ))
  apply Int.ofNat_le.mp
  rw [Nat.cast_mul,Nat.cast_mul,hd]
  simp only [mass28,Nat.cast_mul,Nat.cast_add,Nat.cast_one,castb28 v.hp,castb28 v.hl,castb28 v.hr]
  simpa [mul_assoc] using v.first

theorem Trio28.raw (v:Trio28 p l r i j k) :
    (top28 p l r i:ℤ)=Top28 p l r i ∧ (sub28 p l r i:ℤ)=Sub28 p l r i := by
  simp only [top28,sub28,Nat.cast_mul,cf28 v.hp,cp28 v.hp,castb28 v.hl,castb28 v.hr,
    Top28,Sub28,Nat.cast_ofNat]
  constructor <;> trivial

theorem Trio28.secondOK (v:Trio28 p l r i j k) (hn:top28 p l r i≠sub28 p l r i) :
    j+1≤second28 p l r i := by
  unfold second28
  dsimp only
  by_cases hs:top28 p l r i≤sub28 p l r i
  · rw [if_pos (Nat.ble_eq.mpr hs)]
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt (lt_of_le_of_ne hs hn))).mpr
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul,Nat.cast_sub hs]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,v.raw.1,v.raw.2,castb28 v.hl,
      castb28 v.hr,Nat.cast_ofNat]
    have h0:Top28 p l r i≤Sub28 p l r i:=by rw [←v.raw.1,←v.raw.2];exact_mod_cast hs
    exact v.other h0
  · rw [if_neg (fun hh=>hs (Nat.le_of_ble_eq_true hh))]
    have hh:=lt_of_not_ge hs
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.sub_pos_of_lt hh)
      (Nat.mul_pos (Nat.sub_pos_of_lt v.hl.one_lt) (Nat.sub_pos_of_lt v.hr.one_lt)))).mpr
    apply Int.ofNat_le.mp
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hh.le,v.raw.1,v.raw.2,
      castb28 v.hl,castb28 v.hr]
    simpa [mul_assoc] using v.second


end

/-! ### Assemble -/
section
set_option maxHeartbeats 3200000


variable {p l r i j k:ℕ}

theorem Trio28.visit (v:Trio28 p l r i j k) : visit28 p l r=true := by
  obtain ⟨hp,hl,hr⟩:=v.codes
  obtain ⟨x,hx,hxp⟩:=read28 p hp
  obtain ⟨y,hy,hyl⟩:=read28 l hl
  obtain ⟨z,hz,hzr⟩:=read28 r hr
  have hc:=certified28
  unfold grid28 at hc
  rw [hxp,hyl,hzr]
  have hc1:=band26_sound hc hx
  have hc2:=band26_sound hc1 hy
  have hc3:=band26_sound hc2 hz
  exact hc3

theorem noBeq28 {a b:ℕ} (h:a≠b) : Nat.beq a b=false:=by
  cases he:Nat.beq a b with
  | false => rfl
  | true => exact (h (Nat.beq_eq.mp he)).elim

theorem Trio28.impossible (v:Trio28 p l r i j k) : False := by
  have hv:=v.visit
  rw [visit28,noBeq28 v.pl,noBeq28 v.pr,noBeq28 v.lr,
    show Nat.ble (p*l*r) (2*mass28 p l r)=false by
      cases h:Nat.ble (p*l*r) (2*mass28 p l r) with
      | false => rfl
      | true => exact (v.critical.not_ge (Nat.le_of_ble_eq_true h)).elim] at hv
  change band26 (fun a=>line28 p l r (a+1)) (first28 p l r)=true at hv
  have hi:=band26_sound hv (show i-1<first28 p l r by have:=v.firstOK;omega)
  rw [show i-1+1=i by have:=v.i0;omega,line28,Bool.and_eq_true] at hi
  obtain ⟨hd,hw⟩:=hi
  have hn:top28 p l r i ≠ sub28 p l r i:=by
    intro he
    rw [Nat.beq_eq.mpr he] at hd
    contradiction
  have hh:=v.secondOK hn
  have hij:=v.ij
  have hleaf:=band26_sound hw (show j-i<second28 p l r i+1-i by omega)
  rw [Nat.add_sub_of_le hij] at hleaf
  exact v.leaf hleaf


end

/-! ### Sort -/
section
set_option maxHeartbeats 3200000


theorem sorted28 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:Odd n)
    (hs:n.primeFactors.card=3) :
    ∃ p l r i j k:ℕ, Trio28 p l r i j k := by
  let s:=n.primeFactors
  have hs0:s.card=3:=hs
  obtain ⟨p,hp,hmin⟩:=Finset.exists_min_image s (fun q=>n.factorization q)
    (card_pos.mp (by omega:0<s.card))
  let u:=s.erase p
  have hu:u.card=2:=by rw [show u=s.erase p by rfl,card_erase_of_mem hp,hs0]
  obtain ⟨l,hl,hmin'⟩:=Finset.exists_min_image u (fun q=>n.factorization q)
    (card_pos.mp (by omega:0<u.card))
  have hc:(u.erase l).card=1:=by rw [card_erase_of_mem hl,hu]
  obtain ⟨r,hr⟩:=card_eq_one.mp hc
  have hr':r∈u.erase l:=by rw [hr];simp
  obtain ⟨hrl,hru⟩:=mem_erase.mp hr'
  obtain ⟨hrp,hrs⟩:=mem_erase.mp hru
  obtain ⟨hlp,hls⟩:=mem_erase.mp hl
  have pp:=Nat.mem_primeFactors.mp hp
  have ll:=Nat.mem_primeFactors.mp hls
  have rr:=Nat.mem_primeFactors.mp hrs
  have he:n=p^n.factorization p * (l^n.factorization l*r^n.factorization r):=by
    calc
      n = ∏ q∈s,q^n.factorization q := Nat.prod_primeFactors_pow_factorization h.ne'
      _ = p^n.factorization p * ∏ q∈u,q^n.factorization q :=
        (Finset.mul_prod_erase s (fun q=>q^n.factorization q) hp).symm
      _ = _ := by rw [←Finset.mul_prod_erase u (fun q=>q^n.factorization q) hl,hr,prod_singleton]
  exact ⟨p,l,r,n.factorization p,n.factorization l,n.factorization r,
    pp.1,ll.1,rr.1,hn.of_dvd_nat pp.2.1,hn.of_dvd_nat ll.2.1,hn.of_dvd_nat rr.2.1,
    hlp.symm,hrp.symm,hrl.symm,support_pos hp,hmin l hls,hmin' r hru,by rw [←he];exact ha⟩

theorem odd_support28 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:Odd n) (hne:1<n) :
    4≤n.primeFactors.card := by
  have hw:¬∃ j:ℕ,n=2^j:=by
    rintro ⟨j,rfl⟩
    rcases j with _|j
    · simp at hne
    · have hh:=hn.of_dvd_nat (dvd_pow_self 2 (Nat.succ_pos j).ne')
      rw [Nat.odd_iff] at hh;omega
  have hs:=three_blocks6 h hw ha
  by_contra! hx
  obtain ⟨p,l,r,i,j,k,v⟩:=sorted28 h ha hn (by omega)
  exact v.impossible

/-- No prespecified height or exponent bound in this theorem. -/
theorem conjecture_odd_three28 (n:ℕ) (h:0<n) (ho:Odd n) (hs:n.primeFactors.card≤3) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k := by
  refine ⟨fun ha=>?_,sufficiency⟩
  by_cases ht:n=1
  · exact ⟨0,ht⟩
  have:=odd_support28 h ha ho (by omega)
  omega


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
#print axioms S_two
#print axioms F_two
#print axioms ray
#print axioms power_of_two
#print axioms sufficiency
#print axioms solution_iff
#print axioms dyadic_obstruction
#print axioms pp_defect
#print axioms exclude_one_odd_prime
#print axioms odd_prime_power_strict
#print axioms conjecture_two_times_prime_pow
#print axioms S_le_P
#print axioms L_pos
#print axioms E_prime_pow
#print axioms E_coprime_pos
#print axioms E_nonneg
#print axioms positive_of_totient
#print axioms odd_totient_strict
#print axioms odd_two_prime_strict
#print axioms S_geom
#print axioms H_coeff
#print axioms P_le_F
#print axioms SupportProd.mul
#print axioms SupportProd.pp
#print axioms support_pos
#print axioms s5_pos
#print axioms fs5
#print axioms f5_pos
#print axioms one_block6
#print axioms three_blocks6
#print axioms P_pp_pos
#print axioms S_block
#print axioms S_double
#print axioms S_even_power
#print axioms S_odd_power
#print axioms F_mod_two
#print axioms p5_pos
#print axioms fp5_average
#print axioms abundancy_square5
#print axioms solution_abundancy5
#print axioms tau_floor6
#print axioms layer_loss6
#print axioms slack_identity6
#print axioms abundance_cut6
#print axioms support_cut6
#print axioms solution_band6
#print axioms conjecture_nonabundant6
#print axioms integral_ratio6
#print axioms sigma_base6
#print axioms Split17.s
#print axioms Split17.f
#print axioms stripN19
#print axioms equation19
#print axioms cancel_unit20
#print axioms H_unit20
#print axioms coefficient20
#print axioms obstruction20
#print axioms F_exact21
#print axioms band26_sound
#print axioms Loss28.join
#print axioms local28
#print axioms Trio28.pt
#print axioms Trio28.plr
#print axioms Trio28.lrc
#print axioms Trio28.full
#print axioms Trio28.band
#print axioms diff28
#print axioms pp_limit28
#print axioms Trio28.surplus
#print axioms short28
#print axioms code28
#print axioms Trio28.codes
#print axioms Trio28.first
#print axioms Trio28.second
#print axioms Trio28.other
#print axioms cast_div28
#print axioms cf28
#print axioms cs28
#print axioms cp28
#print axioms castb28
#print axioms Trio28.critical
#print axioms read28
#print axioms certified28
#print axioms Trio28.rem
#print axioms Trio28.diag
#print axioms Trio28.leaf
#print axioms Trio28.firstOK
#print axioms Trio28.raw
#print axioms Trio28.secondOK
#print axioms Trio28.visit
#print axioms noBeq28
#print axioms Trio28.impossible
#print axioms sorted28
#print axioms odd_support28
#print axioms conjecture_odd_three28

end OeisA245212
