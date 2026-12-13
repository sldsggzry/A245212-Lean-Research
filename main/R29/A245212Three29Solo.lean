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

/-! ## Complete result for all positive integers with at most three distinct primes.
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

theorem sufficiency {n : ℕ} (h : ∃ k : ℕ, n = 2^k) :
    a n = (σ 1 n : ℤ) := by
  obtain ⟨k, rfl⟩ := h
  exact power_of_two k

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

theorem dyadic_obstruction (k : ℕ) {m : ℕ} (hm : Odd m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) :
    (2:ℤ)^(k+1) ∣ F m - S m := by
  obtain ⟨q, hq, _⟩ := (solution_iff k hm).mp ha
  exact ⟨q, hq⟩

theorem pp_defect (k : ℕ) {p : ℕ} (hp : p.Prime) (ho : Odd p) (e : ℕ) :
    D (2^k * p^e) =
      ((2^(k+1)-1) * (p : ℤ) - (k+1 : ℤ)*2^(k+1)) * H (p^e) := by
  rw [ray k (ho.pow : Odd (p ^ e)), L_pp hp]
  ring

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

theorem conjecture_two_times_prime_pow (k : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    a (2^k*p^e) = (σ 1 (2^k*p^e) : ℤ) ↔ ∃ j : ℕ, 2^k*p^e = 2^j := by
  refine ⟨fun ha => ?_, sufficiency⟩
  by_cases ht : p = 2
  · subst p
    exact ⟨k+e, (pow_add 2 k e).symm⟩
  by_cases he : e = 0
  · exact ⟨k, by simp [he]⟩
  exact (exclude_one_odd_prime k hp (hp.odd_of_ne_two ht) (by omega : 0 < e) ha).elim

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

theorem E_nonneg (m : ℕ) : 0 ≤ E m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp [E]
  | one => simp [E, L, F, P, S]
  | prime_pow p e hp _ => exact (E_prime_pow hp e).ge
  | coprime a b ha hb hc ia ib => exact (E_coprime_pos ha hb hc ia ib).le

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

theorem odd_totient_strict {n : ℕ} (hn : Odd n) (hn1 : 1 < n) (ht : n < 2*n.totient) :
    (σ 1 n : ℤ) < a n := by
  have h := positive_of_totient 0 hn hn1 (by norm_num; omega)
  simpa using h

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

theorem fp5_average {p : ℕ} (hp : p.Prime) (e : ℕ) :
    P (p^e) + ((e:ℤ)+1)*S (p^e) ≤ 2*F (p^e) := by
  induction e with
  | zero => norm_num [S,F,P]
  | succ e ih =>
    rw [S_step hp,F_step hp,P_pp hp]
    push_cast
    linarith only [ih,S_le_P (p^e)]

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

theorem slack_identity6 {n : ℕ} (hn : 0<n) (c : ℤ) :
    D n = ((n.divisors.card:ℤ)-c+1)*(2*(n:ℤ)-S n) + (c-2)*n +
      ∑ d ∈ n.properDivisors, (d:ℤ)*((n.divisors.card:ℤ)-d.divisors.card-c) := by
  have hs : S n = (∑ d ∈ n.properDivisors, (d:ℤ)) + n := by
    rw [S,ArithmeticFunction.sigma_one_apply,
      Nat.sum_divisors_eq_sum_properDivisors_add_self,Nat.cast_add,Nat.cast_sum]
  rw [D_eq hn,F_decompose hn,hs]
  simp only [P,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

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

theorem sigma_base6 {n : ℕ} (hn : 0<n) : (n:ℤ) ≤ S n := by
  rw [S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum]
  exact Finset.single_le_sum (f:=fun i : ℕ => (i:ℤ)) (fun i _ => Int.natCast_nonneg i)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩)

def f17 (n : ℕ) : ℚ := (F n : ℚ)/(P n : ℚ)

theorem f17_pos {n : ℕ} (hn : 0<n) : 0<f17 n := by
  exact div_pos (by exact_mod_cast f5_pos hn) (by exact_mod_cast p5_pos hn)

theorem f17_mul {m n : ℕ} (hc : m.Coprime n) : f17 (m*n)=f17 m*f17 n := by
  rw [f17,F_mul hc,P_mul hc,Int.cast_mul,Int.cast_mul,f17,f17];ring

theorem f17_pp {p : ℕ} (hp : p.Prime) (e : ℕ) :
    f17 (p^e)=(F (p^e):ℚ)/((p:ℚ)^e*(e+1:ℚ)) := by
  rw [f17,P_pp hp];push_cast;rfl

theorem f17_mono {p : ℕ} (hp : p.Prime) {e d : ℕ} (h : e≤d) :
    f17 (p^e) ≤ f17 (p^d) := by
  induction d,h using Nat.le_induction with
  | base => exact le_rfl
  | succ d hde ih =>
    have hp1 : (1:ℚ)<p := by exact_mod_cast hp.one_lt
    have hf : (p:ℤ)*F (p^d)+S (p^(d+1))=F (p^(d+1)) := by
      have hg:=L_pp hp d
      unfold L H at hg
      rw [S_step hp,F_step hp,P_pp hp]
      rw [P_pp hp] at hg
      push_cast;rw [pow_succ];linarith only [hg]
    have hl : F (p^d)≤((d:ℤ)+1)*S (p^d) := by
      clear ih hf hde
      induction d with
      | zero => norm_num [F,S,P]
      | succ d ih =>
        rw [F_step hp,S_step hp,P_pp hp]
        push_cast
        linarith only [ih,s5_pos (Nat.pow_pos hp.pos (n:=d))]
    have hx : ((d:ℤ)+2)*p*F (p^d) ≤ ((d:ℤ)+1)*F (p^(d+1)) := by
      have hh : (p:ℤ)*S (p^d)+1=S (p^(d+1)) := by
        rw [S_step hp]; linarith only [S_geom hp d]
      linarith only [mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg p),
        congrArg (fun w:ℤ => (d+1:ℤ)*w) hh,congrArg (fun w:ℤ => (d+1:ℤ)*w) hf,Int.natCast_nonneg d]
    have hq : ((d:ℚ)+2)*p*F (p^d) ≤ ((d:ℚ)+1)*F (p^(d+1)) := by exact_mod_cast hx
    apply ih.trans
    rw [f17_pp hp,f17_pp hp,div_le_div_iff₀ (by positivity) (by positivity),pow_succ]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hq (show (0:ℚ)≤p^d by positivity)]

structure Split17 (n p e b : ℕ) : Prop where
  pr : p.Prime
  pos : 0<b
  cop : p.Coprime b
  eq : n=p^e*b

theorem split17 {n p : ℕ} (hn : 0<n) (hp : p.Prime) :
    ∃ e b, Split17 n p e b :=
  ⟨_,_,hp,Nat.ordCompl_pos p hn.ne',Nat.coprime_ordCompl hp hn.ne',
    (Nat.ordProj_mul_ordCompl_eq_self n p).symm⟩

theorem Split17.clear {n p e b : ℕ} (h : Split17 n p e b) : ¬p∣b :=
  h.pr.coprime_iff_not_dvd.mp h.cop

theorem Split17.powpos {n p e b : ℕ} (h : Split17 n p e b) (hd : p ∣ n) : 0<e := by
  by_contra! h0
  rw [h.eq,show e=0 by omega,pow_zero,one_mul] at hd
  exact h.clear hd

theorem Split17.s {n p e b : ℕ} (h : Split17 n p e b) : S n=S (p^e)*S b := by
  rw [h.eq,S_mul (h.cop.pow_left _)]

theorem Split17.f {n p e b : ℕ} (h : Split17 n p e b) : F n=F (p^e)*F b := by
  rw [h.eq,F_mul (h.cop.pow_left _)]

theorem pponeS17 {p : ℕ} (hp : p.Prime) : S (p^1)=1+(p:ℤ) := by
  rw [S_step hp 0];norm_num [S]

theorem pponeF17 {p : ℕ} (hp : p.Prime) : F (p^1)=1+2*(p:ℤ) := by
  rw [F_step hp 0,P_pp hp 1];norm_num [F,P];ring

theorem evenS17 {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    (2:ℤ) ∣ S (p^(2*t+1)) := even_iff_two_dvd.mp (S_odd_power hp ho t)

theorem evenF17 {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    (2:ℤ) ∣ F (p^(4*t+2)) := by
  have h:= (F_mod_two hp ho (2*t+1)).1
  rw [show 2*(2*t+1)=4*t+2 by omega] at h
  omega

theorem odds17 {p : ℕ} (hp : p.Prime) (h : 3≤p) : Odd p :=
  hp.odd_of_ne_two (by omega)

theorem oddEX17 {p : ℕ} (hp : p.Prime) (ho : Odd p) {e : ℕ}
    (hs : ¬(2:ℤ) ∣ S (p^e)) : Even e := by
  rcases Nat.even_or_odd e with he|⟨t,rfl⟩
  · exact he
  · exact (hs (evenS17 hp ho t)).elim

structure Hit18 (k m : ℕ) : Prop where
  odd : Odd m
  big : 1<m
  eq : a (2^k*m)=(σ 1 (2^k*m):ℤ)

theorem Hit18.pos {k m : ℕ} (h : Hit18 k m) : 0<m := by have := h.big;omega

theorem Hit18.full {k m : ℕ} (h : Hit18 k m) : 0<2^k*m :=
  Nat.mul_pos (by positivity) h.pos

def M18 (k : ℕ) := 2^(k+1)-1

def E18 (k : ℕ) := k*2^(k+1)+1

theorem M18.raw (k : ℕ) : (M18 k:ℤ)=2^(k+1)-1 := by
  rw [M18,Nat.cast_sub (Nat.one_le_pow (k+1) 2 (by decide) : (1:ℕ)≤2^(k+1))]
  push_cast;rfl

theorem E18.raw (k : ℕ) : (E18 k:ℤ)=(k:ℤ)*2^(k+1)+1 := by
  unfold E18; push_cast;rfl

theorem E18.split (k : ℕ) : E18 k=k*M18 k+(k+1) := by
  apply Int.ofNat_inj.mp
  rw [E18.raw,Nat.cast_add,Nat.cast_mul,M18.raw];push_cast;ring

theorem Hit18.line {k m : ℕ} (h : Hit18 k m) :
    (M18 k:ℤ)*(P m-S m)=(E18 k:ℤ)*H m := by
  have hh : D (2^k*m)=0:=sub_eq_zero.mpr h.eq
  rw [ray k h.odd] at hh
  rw [M18.raw,E18.raw]
  unfold L H at *
  linarith only [hh]

theorem Hit18.weight {k m : ℕ} (h : Hit18 k m) :
    (k:ℤ)*H m<P m-S m := by
  have hh:=h.line
  rw [E18.split,Nat.cast_add,Nat.cast_mul] at hh
  have ht : 0<((k+1:ℕ):ℤ)*H m:=mul_pos (by positivity) (H_pos h.big)
  apply lt_of_mul_lt_mul_left _ (show (0:ℤ)≤M18 k by positivity)
  linarith only [ht,hh]

theorem Hit18.pmin {k m p : ℕ} (h : Hit18 k m) (hp : p.Prime) (hd : p∣m) :
    k<2*p := by
  obtain ⟨e,b,hx⟩:=split17 h.pos hp
  have hh:=h.weight
  unfold H at hh
  have hf : (k:ℤ)*F m<((k:ℤ)+1)*P m:=by linarith only [hh,s5_pos h.pos]
  have hq : (k:ℚ)*f17 m<k+1 := by
    rw [f17,←mul_div_assoc,div_lt_iff₀ (by exact_mod_cast p5_pos h.pos)]
    exact_mod_cast hf
  have hb : 1≤f17 b:=by
    rw [f17,one_le_div (by exact_mod_cast p5_pos hx.pos)]
    exact_mod_cast P_le_F hx.pos
  have ht : f17 (p^1)≤f17 m:=by
    rw [hx.eq,f17_mul (hx.cop.pow_left _)]
    exact (f17_mono hp (hx.powpos hd)).trans
      (le_mul_of_one_le_right (f17_pos (Nat.pow_pos hp.pos)).le hb)
  have ht':= (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k)).trans_lt hq
  have hp' : (0:ℚ)<p:=by exact_mod_cast hp.pos
  rw [f17_pp hp,pponeF17 hp,←mul_div_assoc,div_lt_iff₀ (by positivity)] at ht'
  push_cast at ht'
  exact_mod_cast (by linarith only [ht'] : (k:ℚ)<2*p)

theorem fourth_local18 {p e : ℕ} (hp : p.Prime) (ho : Odd p)
    (hs : ¬(2:ℤ)∣S (p^e)) (hf : ¬(2:ℤ)∣F (p^e)) : 4∣e := by
  obtain ⟨t,ht⟩:=oddEX17 hp ho hs
  rcases Nat.even_or_odd t with ⟨a,ha⟩|⟨a,ha⟩
  · exact ⟨a,by omega⟩
  · exact (hf (by rw [show e=4*a+2 by omega];exact evenF17 hp ho a)).elim

theorem Hit18.twin {k m : ℕ} (h : Hit18 k m) (hs : ¬(2:ℤ)∣S m) : ¬(2:ℤ)∣F m := by
  have hh:=(show (2:ℤ)∣2^(k+1) from dvd_pow_self _ (by omega)).trans (dyadic_obstruction k h.odd h.eq)
  intro hf;exact hs (by simpa using dvd_sub hf hh)

theorem Hit18.notpower {k m : ℕ} (h : Hit18 k m) : ¬∃ i : ℕ, 2^k*m=2^i := by
  rintro ⟨i,hi⟩
  obtain ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd h.big.ne'
  have hu : p∣2^i:=hi ▸ (hd.trans (dvd_mul_left _ _))
  have h2 : p=2:=(Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hu) |>.resolve_left hp.ne_one
  have ho:=Nat.odd_iff.mp h.odd
  subst p;omega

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

theorem stripN19 {s m : ℕ} (h : s.Coprime m) {x:ℤ} (hd : (s:ℤ)∣x*m) : (s:ℤ)∣x := by
  have hh:=Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hh
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (h.dvd_of_dvd_mul_right hh))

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

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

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

set_option maxHeartbeats 3200000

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

structure Hit20 (p q x e b:ℕ) : Prop where
  he : 0<e
  hb : 0<b
  eq : a (p^e*(q^b*x))=(σ 1 (p^e*(q^b*x)):ℤ)

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

theorem bern21 (q n : ℕ) (hn : n≤q+1) :
    (q+1-n)*(q+1)^n ≤ (q+1)*q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ q,←mul_assoc,←mul_assoc]
    have hh : (q+1-(n+1))*(q+1) ≤ (q+1-n)*q := by
      have h : q+1-n = (q+1-(n+1))+1 := by omega
      rw [h]
      nlinarith [show q+1-(n+1)≤q by omega]
    calc
      _ = ((q+1-(n+1))*(q+1))*(q+1)^n := by ring
      _ ≤ ((q+1-n)*q)*(q+1)^n := Nat.mul_le_mul_right _ hh
      _ = (q+1-n)*(q+1)^n*q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (ih (by omega))

theorem doubling21 (q n : ℕ) (hn : 2*n≤q+1) :
    (q+1)^n ≤ 2*q^n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
  have h := bern21 q n (by omega)
  nlinarith [Nat.mul_le_mul_right ((q+1)^n) (by omega : q+1≤2*(q+1-n))]

theorem exchange_step21 {p q : ℕ} (hp : 3≤p) (hq : p≤q) :
    (q+1)^p ≤ q^p*p := by
  rcases eq_or_lt_of_le hp with h|h
  · subst p
    obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hq
    rw [hv]
    nlinarith [Nat.zero_le (v^2),Nat.zero_le (v^3)]
  · have ha := doubling21 q (p/2) (by omega)
    have hb := doubling21 q (p-p/2) (by omega)
    calc
      _ = (q+1)^(p/2)*(q+1)^(p-p/2) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
      _ ≤ (2*q^(p/2))*(2*q^(p-p/2)) := Nat.mul_le_mul ha hb
      _ = (q^(p/2)*q^(p-p/2))*4 := by ring
      _ = q^p*4 := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
      _ ≤ _ := Nat.mul_le_mul_left _ h

theorem exchange21 {p q : ℕ} (hp : 3≤p) (hq : p≤q) :
    q^p ≤ p^q := by
  induction q, hq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hq ih =>
    rw [pow_succ p]
    exact (exchange_step21 hp hq).trans (Nat.mul_le_mul_right _ ih)

theorem high_shift21 {p q j l:ℕ} (hp:2≤p) (hpq:p<q) (hl:2≤l) (hd:q∣j)
    (hj:0<j) (hc:l≤p-1) : 2*q^l ≤ p^j := by
  have hq:=Nat.le_of_dvd hj hd
  have h0 : 2*q^l≤q^(l+1):=by rw [pow_succ,Nat.mul_comm];exact Nat.mul_le_mul_left _ (by omega)
  exact h0.trans ((Nat.pow_le_pow_right (by omega) (by omega:l+1≤p)).trans
    ((exchange21 (by omega) hpq.le).trans (Nat.pow_le_pow_right (by omega) hq)))

theorem low_shift21 {p q j l:ℕ} (hp:2≤p) (hpq:p<q) (hl:2≤l) (hd:q∣l)
    (hc:j≤q-1) : 2*p^j ≤ q^l := by
  have hq:=Nat.le_of_dvd (show 0<l by omega) hd
  have h0 : 2*p^j≤p^(j+1):=by rw [pow_succ,Nat.mul_comm];exact Nat.mul_le_mul_left _ hp
  exact h0.trans ((Nat.pow_le_pow_left hpq.le _).trans (Nat.pow_le_pow_right (by omega) (by omega)))

set_option maxHeartbeats 3200000

structure Pair21 (p q x e b:ℕ) extends Hit20 p q x e b where
  hp:p.Prime
  hq:q.Prime
  lt:p<q
  pos:0<x
  cop:(p*q).Coprime x

theorem Pair21.q3 {p q x e b:ℕ} (v:Pair21 p q x e b) : 3≤q := by
  have:=v.hp.two_le;have:=v.lt;omega

theorem Pair21.pq {p q x e b:ℕ} (v:Pair21 p q x e b) : p.Coprime q :=
  (Nat.coprime_primes v.hp v.hq).mpr v.lt.ne

theorem Pair21.px {p q x e b:ℕ} (v:Pair21 p q x e b) : p.Coprime x :=
  v.cop.of_dvd_left (dvd_mul_right _ _)

theorem Pair21.qx {p q x e b:ℕ} (v:Pair21 p q x e b) : q.Coprime x :=
  v.cop.of_dvd_left (dvd_mul_left _ _)

theorem Pair21.big {p q x e b:ℕ} (v:Pair21 p q x e b) : 1<x := by
  by_contra! hx
  have h1:x=1:=by have:=v.pos;omega
  subst x
  have ha:=v.eq
  rw [Nat.mul_one] at ha
  have hqo:=odds17 v.hq v.q3
  by_cases h:p=2
  · subst p;exact exclude_one_odd_prime e v.hq hqo v.hb ha
  · obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero v.he.ne'
    obtain ⟨c,rfl⟩:=Nat.exists_eq_succ_of_ne_zero v.hb.ne'
    exact (odd_two_prime_strict v.hp v.hq (v.hp.odd_of_ne_two h) hqo v.lt a c).ne' ha

theorem ratio21 {x:ℕ} (hx:1<x) : 3*S x≤2*F x := by
  obtain ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd hx.ne'
  obtain ⟨e,y,v⟩:=split17 (by omega:x>0) hp
  have he:=v.powpos hd
  have hi : 3*S (p^e)≤2*F (p^e):=by
    by_cases h:e=1
    · subst e;rw [pponeS17 hp,pponeF17 hp];have:=hp.two_le;omega
    have hs:=s5_pos (Nat.pow_pos hp.pos (n:=e))
    have hu:=(mul_le_mul_of_nonneg_right (show (2:ℤ)≤e by omega) hs.le).trans_lt
      (fp5_exponent20 hp e)
    linarith
  rw [v.s,v.f,←mul_assoc,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right hi (s5_pos v.pos).le).trans
    (mul_le_mul_of_nonneg_left (fs5 v.pos) (mul_nonneg (by norm_num) (f5_pos (Nat.pow_pos hp.pos)).le))

theorem F_exact21 {p:ℕ} (hp:p.Prime) (e:ℕ) :
    ((p:ℤ)-1)^2*F (p^e)=(p:ℤ)^(e+1)*(((p:ℤ)-1)*((e:ℤ)+1)-1)+1 := by
  have h:=coefficient20 hp 1 0 e
  rw [W20] at h;linarith only [h]

def T21 (p e:ℕ):ℤ:=((p:ℤ)-1)*((e:ℤ)+1)

def R21 (p q:ℕ):ℤ:=((p:ℤ)-1)*((q:ℤ)-1)

def K21 (p q x:ℕ):ℤ:=(p:ℤ)*q*F x

def N21 (p q x:ℕ):ℤ:=(p:ℤ)*q*R21 p q*S x

def Z21 (p q x e b:ℕ):ℤ:=
  K21 p q x*(T21 p e-1)*(T21 q b-1)+N21 p q x-
    2*(R21 p q)^2*P x*((e:ℤ)+1)*((b:ℤ)+1)

theorem T21.low {p:ℕ} (hp:p.Prime) {e:ℕ} (he:0<e) : 2*((p:ℤ)-1)≤T21 p e := by
  rw [T21,mul_comm]
  exact mul_le_mul_of_nonneg_left (by omega) (by have:=hp.two_le;omega)

set_option maxHeartbeats 3200000

theorem Pair21.cancel {p q x e b:ℕ} (v:Pair21 p q x e b) :
    (p:ℤ)^(e+1)*q^(b+1)*Z21 p q x e b+
    (K21 p q x*(T21 q b-1)-N21 p q x)*q^(b+1)+
    (K21 p q x*(T21 p e-1)-N21 p q x)*p^(e+1)+K21 p q x+N21 p q x=0 := by
  have hn:0<p^e*(q^b*x):=Nat.mul_pos (Nat.pow_pos v.hp.pos) (Nat.mul_pos (Nat.pow_pos v.hq.pos) v.pos)
  have hh:=equation19 hn v.eq
  have h1:=(v.pq.pow_right b).mul_right v.px |>.pow_left e
  have h2:=v.qx.pow_left b
  rw [F_mul h1,S_mul h1,P_mul h1,F_mul h2,S_mul h2,P_mul h2,P_pp v.hp,P_pp v.hq] at hh
  have hs :
      K21 p q x*(((p:ℤ)-1)^2*F (p^e))*(((q:ℤ)-1)^2*F (q^b))+
      N21 p q x*(((p:ℤ)-1)*S (p^e))*(((q:ℤ)-1)*S (q^b))=
      2*(R21 p q)^2*P x*((e:ℤ)+1)*((b:ℤ)+1)*p^(e+1)*q^(b+1) := by
    rw [pow_succ (p:ℤ) e,pow_succ (q:ℤ) b,N21,K21,R21]
    linarith only [congrArg (fun z:ℤ=>p*q*((p:ℤ)-1)^2*((q:ℤ)-1)^2*z) hh]
  rw [F_exact21 v.hp,F_exact21 v.hq,S_geom v.hp,S_geom v.hq,←T21,←T21] at hs
  unfold Z21
  linarith only [hs]

theorem Pair21.posK {p q x e b:ℕ} (v:Pair21 p q x e b) : 0<K21 p q x :=
  mul_pos (mul_pos (Int.natCast_pos.mpr v.hp.pos) (Int.natCast_pos.mpr v.hq.pos)) (f5_pos v.pos)

theorem Pair21.posR {p q x e b:ℕ} (v:Pair21 p q x e b) : 0<R21 p q :=
  mul_pos (sub_pos.mpr (by exact_mod_cast v.hp.one_lt))
    (sub_pos.mpr (by exact_mod_cast v.hq.one_lt))

theorem Pair21.posN {p q x e b:ℕ} (v:Pair21 p q x e b) : 0<N21 p q x :=
  mul_pos (mul_pos (mul_pos (Int.natCast_pos.mpr v.hp.pos)
    (Int.natCast_pos.mpr v.hq.pos)) v.posR) (s5_pos v.pos)

theorem Pair21.capN {p q x e b:ℕ} (v:Pair21 p q x e b) :
    3*N21 p q x ≤ 2*K21 p q x*R21 p q := by
  unfold K21 N21
  have hr:=v.posR
  linarith only [mul_le_mul_of_nonneg_left (ratio21 v.big) (show 0≤(p:ℤ)*q*R21 p q by positivity)]

theorem Pair21.exactQ {p q x e b:ℕ} (v:Pair21 p q x e b) (h:Z21 p q x e b=0) :
    q∣x.divisors.card ∨ q∣e+1 ∨ q∣b+1 := by
  unfold Z21 K21 N21 at h
  have hs : (q:ℤ)∣2*(R21 p q)^2*P x*((e:ℤ)+1)*((b:ℤ)+1):=by
    rw [←sub_eq_zero.mp h]
    have hd : (q:ℤ)∣(p:ℤ)*q:=dvd_mul_left _ _
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have ht : q∣2*((p-1)*(q-1))^2*(x*x.divisors.card)*(e+1)*(b+1):=by
    apply Int.natCast_dvd_natCast.mp
    push_cast [Nat.cast_sub v.hp.one_le,Nat.cast_sub v.hq.one_le]
    exact hs
  have hq2 : ¬q∣2:=by intro hq;have:=Nat.le_of_dvd (by decide:0<2) hq;have:=v.q3;omega
  have hqp : ¬q∣p-1:=by intro hq;have:=Nat.le_of_dvd (Nat.sub_pos_of_lt v.hp.one_lt) hq;have:=v.lt;omega
  have hqq : ¬q∣q-1:=by intro hq;have:=Nat.le_of_dvd (Nat.sub_pos_of_lt v.hq.one_lt) hq;have:=v.q3;omega
  have hqR : ¬q∣((p-1)*(q-1))^2:=fun hh=>hqq ((v.hq.dvd_mul.mp (v.hq.dvd_of_dvd_pow hh)).resolve_left hqp)
  have hqx:=v.hq.coprime_iff_not_dvd.mp v.qx
  rcases v.hq.dvd_mul.mp ht with ht|ht
  · rcases v.hq.dvd_mul.mp ht with ht|ht
    · rcases v.hq.dvd_mul.mp ht with ht|ht
      · exact (hqR ((v.hq.dvd_mul.mp ht).resolve_left hq2)).elim
      · exact Or.inl ((v.hq.dvd_mul.mp ht).resolve_left hqx)
    · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr ht)

set_option maxHeartbeats 3200000

theorem nonzero_single21 {p y e:ℕ} (hp:p.Prime) (hy:1<y) (hc:p.Coprime y) (he:0<e)
    (ha:a (p^e*y)=(σ 1 (p^e*y):ℤ)) :
    (p:ℤ)^e≤|axisC20 p y| := by
  have hy0:0<y:=by omega
  have hne : axisC20 p y ≠ 0 := by
    intro hz
    have h : D (p^e*y)=0 := sub_eq_zero.mpr ha
    rw [prime_ray20 hp hy0 hc,hz,mul_zero,sub_zero] at h
    have hd := (mul_eq_zero.mp h).resolve_left (P_pp_pos hp e).ne'
    apply hy.ne'
    apply (two_solutions_only_dyadic20 (i:=0) (j:=1) hp hy0 hc (by decide) _ _).2
    all_goals apply sub_eq_zero.mp;change D _=0;rw [prime_ray20 hp hy0 hc,hz,hd];ring
  apply Int.le_of_dvd (abs_pos.mpr hne)
  have hh : (p:ℤ)^e∣axisC20 p y:=obstruction20 (show Split17 (p^e*y) p e y from ⟨hp,hy0,hc,rfl⟩) he ha
  rcases le_total 0 (axisC20 p y) with hn|hn
  · rwa [abs_of_nonneg hn]
  · rwa [abs_of_nonpos hn,dvd_neg]

set_option maxHeartbeats 3200000

theorem slope_pos21 {K N T U X Y:ℤ} (hK:0<K) (hN:0<N) (hX:0<X) (hY:0<Y)
    (ht:0≤K*(T-1)-N) (hu:0≤K*(U-1)-N) :
    0<(K*(U-1)-N)*Y+(K*(T-1)-N)*X+K+N := by
  linarith only [mul_nonneg ht hX.le,mul_nonneg hu hY.le,hK,hN]

theorem high_pos21 {K N R T U X Y:ℤ} (hK:0<K) (hN:0<N) (hX:0<X) (hY:0<Y)
    (hr:3*N≤2*K*R) (ht:R+1≤T) (hu:1≤U) (hs:U≤R→2*Y≤X) :
    0<(K*(U-1)-N)*Y+(K*(T-1)-N)*X+K+N := by
  have h1: N≤2*(K*(T-1)-N):=by
    linarith only [hr,mul_le_mul_of_nonneg_left ht hK.le]
  by_cases h2:U≤R
  · have h3:=mul_le_mul_of_nonneg_left (hs h2) hN.le
    have h4:=mul_le_mul_of_nonneg_right h1 hX.le
    have h5:=mul_nonneg (mul_nonneg hK.le (sub_nonneg.mpr hu)) hY.le
    linarith only [hK,hN,h3,h4,h5]
  have h3:R+1≤U:=by omega
  exact slope_pos21 hK hN hX hY (by omega) (by
    linarith only [hr,hN,mul_le_mul_of_nonneg_left h3 hK.le])

theorem Pair21.notzero {p q x e b:ℕ} (v:Pair21 p q x e b) : Z21 p q x e b≠0 := by
  intro hz
  have hp:=v.hp.two_le
  have hq:=v.q3
  have hl:=v.lt
  have he:=v.he
  have hb:=v.hb
  have hX : 0<(p:ℤ)^(e+1):=by positivity
  have hY : 0<(q:ℤ)^(b+1):=by positivity
  have ht:=T21.low v.hp he
  have hu:=T21.low v.hq hb
  have hh:=v.cancel
  rw [hz,mul_zero,zero_add] at hh
  apply (ne_of_gt _ : _≠(0:ℤ)) hh
  rcases v.exactQ hz with hd|hd|hd
  · have h1:=tau_prime_forces_ratio20 v.hq v.pos hd
    have h2 : N21 p q x < K21 p q x*((p:ℤ)-1) := by
      unfold N21 K21 R21
      linarith only [mul_lt_mul_of_pos_left h1 (show 0<(p:ℤ)*q*((p:ℤ)-1)
        by exact mul_pos (by positivity) (by omega))]
    exact slope_pos21 v.posK v.posN hX hY
      (sub_nonneg.mpr (h2.le.trans (mul_le_mul_of_nonneg_left (by omega) v.posK.le)))
      (sub_nonneg.mpr (h2.le.trans (mul_le_mul_of_nonneg_left (by omega) v.posK.le)))
  · apply high_pos21 v.posK v.posN hX hY v.capN _ (by omega)
    · intro hr
      have hr' : b+1≤p-1:=by
        rw [T21,R21,mul_comm ((p:ℤ)-1)] at hr
        have h3:=le_of_mul_le_mul_left hr (show 0<(q:ℤ)-1 by omega)
        omega
      exact_mod_cast high_shift21 hp hl (by omega) hd (by omega) hr'
    · have h1 : (q:ℤ)≤e+1:=by exact_mod_cast Nat.le_of_dvd (Nat.succ_pos e) hd
      rw [R21,T21];linarith only [mul_le_mul_of_nonneg_left h1 (show 0≤(p:ℤ)-1 by omega),
        (show 2≤(p:ℤ) by omega)]
  · rw [add_comm ((K21 p q x*(T21 q b-1)-N21 p q x)*(q:ℤ)^(b+1))]
    apply high_pos21 v.posK v.posN hY hX v.capN _ (by omega)
    · intro hr
      have hr' : e+1≤q-1:=by
        rw [T21,R21] at hr
        have h3:=le_of_mul_le_mul_left hr (show 0<(p:ℤ)-1 by omega)
        omega
      exact_mod_cast low_shift21 hp hl (by omega) hd hr'
    · have h1 : (p:ℤ)≤b+1:=by exact_mod_cast hl.le.trans (Nat.le_of_dvd (Nat.succ_pos b) hd)
      rw [R21,T21];linarith only [mul_le_mul_of_nonneg_left h1 (show 0≤(q:ℤ)-1 by omega),
        (show 2≤(q:ℤ) by omega)]

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 3200000

section

set_option maxHeartbeats 3200000

def slope22 (s : Finset ℕ) (w : ℕ → ℤ) := ∑ i ∈ s, ∏ t ∈ s.erase i, w t

theorem slope_insert22 {s : Finset ℕ} {i:ℕ} (hi:i∉s) (w:ℕ→ℤ) :
    slope22 (insert i s) w = ∏ t ∈ s,w t + w i * slope22 s w := by
  unfold slope22
  rw [sum_insert hi,erase_insert hi,mul_sum]
  congr 1
  refine sum_congr rfl (fun t ht=>?_)
  have he:i≠t:=by intro h;subst t;exact hi ht
  rw [erase_insert_of_ne he,prod_insert (by simpa [he] using hi)]

theorem tangent22 {s:Finset ℕ} {w:ℕ→ℤ} (hw:∀ t∈s,0≤w t) :
    ∏ t∈s,w t + slope22 s w ≤ ∏ t∈s,(w t + 1) ∧
    ∏ t∈s,(w t + 1) ≤ ∏ t∈s,w t + slope22 s (fun t=>w t+1) := by
  induction s using Finset.induction_on with
  | empty => simp [slope22]
  | @insert i s hi ih =>
    have ha:=hw i (mem_insert_self _ _)
    have hb:∀ t∈s,0≤w t:=fun t ht=>hw t (mem_insert_of_mem ht)
    obtain ⟨hl,hu⟩:=ih hb
    have hp:∏ t∈s,w t ≤ ∏ t∈s,(w t+1):=prod_le_prod hb (fun t _=>by omega)
    have hz:0≤slope22 s (fun t=>w t+1):=by
      exact sum_nonneg (fun _ _=>prod_nonneg fun t ht=>by have:=hb t (mem_of_mem_erase ht);omega)
    rw [prod_insert hi,prod_insert hi,slope_insert22 hi,slope_insert22 hi]
    constructor
    · linarith only [hp,mul_le_mul_of_nonneg_left hl ha]
    · linarith only [hz,mul_le_mul_of_nonneg_left hu ha]

theorem scale_slope22 {s:Finset ℕ} {w:ℕ→ℤ} {M:ℤ} (hw:∀ t∈s,0≤w t)
    (hm:∀ t∈s,M≤w t) :
    M*slope22 s w≤(s.card:ℤ)*∏ t∈s,w t := by
  unfold slope22
  rw [mul_sum]
  calc
    _ ≤ ∑ _∈s, ∏ t∈s,w t :=by
      refine sum_le_sum fun i hi=>?_
      conv_rhs => rw [←mul_prod_erase s w hi]
      exact mul_le_mul_of_nonneg_right (hm i hi)
        (prod_nonneg (fun t ht=>hw t (mem_of_mem_erase ht)))
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end

section

set_option maxHeartbeats 3200000

def rad22 (s:Finset ℕ) := ∏ p∈s,p

def size22 (s:Finset ℕ) (e:ℕ→ℕ) := ∏ p∈s,p^e p

def tau22 (s:Finset ℕ) (e:ℕ→ℕ) := ∏ p∈s,(e p+1)

def tot22 (s:Finset ℕ) := ∏ p∈s,(p-1)

def b22 (p:ℕ) : ℤ := (p:ℤ)-1

def u22 (e:ℕ→ℕ) (p:ℕ) := b22 p*((e p:ℤ)+1)-1

def y22 (e:ℕ→ℕ) (p:ℕ) := (p:ℤ)^(e p+1)

def w22 (e:ℕ→ℕ) (p:ℕ) := u22 e p*y22 e p

def k22 (s:Finset ℕ) (x:ℕ) := (rad22 s:ℤ)*F x

def c22 (s:Finset ℕ) (x:ℕ) := (rad22 s:ℤ)*S x*∏ p∈s,b22 p

def d22 (s:Finset ℕ) (e:ℕ→ℕ) (x:ℕ) := 2*P x*(tot22 s:ℤ)^2*tau22 s e

def z22 (s:Finset ℕ) (e:ℕ→ℕ) (x:ℕ) :=
  k22 s x*∏ p∈s,u22 e p + c22 s x - d22 s e x

structure Block22 (s:Finset ℕ) (e:ℕ→ℕ) (x:ℕ) where
  hp:∀ p∈s, Nat.Prime p
  he:∀ p∈s, 0<e p
  hx:0<x
  cop:∀ p∈s, Nat.Coprime p x

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}

theorem Block22.pr (v:Block22 s e x) : 0<rad22 s :=
  prod_pos fun i hi=>(v.hp i hi).pos

theorem Block22.pn (v:Block22 s e x) : 0<size22 s e :=
  prod_pos fun i hi=>Nat.pow_pos (v.hp i hi).pos

theorem Block22.pb (v:Block22 s e x) (i:ℕ) (hi:i∈s) : 0<b22 i := by
  unfold b22
  have:=(v.hp i hi).two_le;omega

theorem Block22.pu (v:Block22 s e x) (i:ℕ) (hi:i∈s) :
    b22 i * (e i:ℤ)≤u22 e i := by
  unfold u22
  linarith only [v.pb i hi]

theorem Block22.bu (v:Block22 s e x) (i:ℕ) (hi:i∈s) : b22 i≤u22 e i :=
  (le_mul_of_one_le_right (v.pb i hi).le (by have:=v.he i hi;omega)).trans (v.pu i hi)

theorem Block22.py (v:Block22 s e x) (i:ℕ) (hi:i∈s) : 0<y22 e i :=
  pow_pos (Int.natCast_pos.mpr (v.hp i hi).pos) _

theorem Block22.pw (v:Block22 s e x) (i:ℕ) (hi:i∈s) : y22 e i≤w22 e i :=
  le_mul_of_one_le_left (v.py i hi).le (by have:=v.pb i hi;have:=v.bu i hi;omega)

theorem Block22.pk (v:Block22 s e x) : 0<k22 s x :=
  mul_pos (Int.natCast_pos.mpr v.pr) (f5_pos v.hx)

theorem Block22.pc (v:Block22 s e x) : 0<c22 s x :=
  mul_pos (mul_pos (Int.natCast_pos.mpr v.pr) (s5_pos v.hx)) (prod_pos v.pb)

theorem Block22.rest (v:Block22 s e x) (_hp:p∈s) : Block22 (s.erase p) e x :=
  ⟨fun i hi=>v.hp i (mem_of_mem_erase hi),fun i hi=>v.he i (mem_of_mem_erase hi),
    v.hx,fun i hi=>v.cop i (mem_of_mem_erase hi)⟩

theorem Block22.split (v:Block22 s e x) (hp:p∈s) : Block22 (s.erase p) e (p^e p*x) := by
  refine ⟨(v.rest hp).hp,(v.rest hp).he,Nat.mul_pos (Nat.pow_pos (v.hp p hp).pos) v.hx,?_⟩
  intro i hi
  exact (((Nat.coprime_primes ((v.rest hp).hp i hi) (v.hp p hp)).mpr
    (mem_erase.mp hi).1).pow_right _).mul_right ((v.rest hp).cop i hi)

theorem cut22 (hp:p∈s) (e:ℕ→ℕ) (x:ℕ) : size22 s e*x=size22 (s.erase p) e*(p^e p*x) := by
  rw [←mul_assoc]; unfold size22; rw [prod_erase_mul _ _ hp]

theorem Block22.tot (v:Block22 s e x) : (tot22 s:ℤ) = ∏ i∈s,b22 i := by
  rw [tot22,Nat.cast_prod]
  exact prod_congr rfl fun i hi=>Nat.cast_sub (v.hp i hi).one_le |>.trans (by simp [b22])

end

section

set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}

theorem Block22.mult (v:Block22 s e x) (f:ℕ→ℤ)
    (hm:∀ {m n:ℕ}, m.Coprime n → f (m*n)=f m*f n) :
    f (size22 s e*x)= f x * ∏ i∈s,f (i^e i) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [size22]
  | @insert i s hi ih =>
    have h:=mem_insert_self i s
    have hv:=v.split h
    have he:=cut22 h e x
    rw [erase_insert hi] at hv he
    rw [he,ih hv,hm ((v.cop i h).pow_left _),prod_insert hi]
    ring

theorem Block22.tau (v:Block22 s e x) :
    (size22 s e*x).divisors.card=x.divisors.card*tau22 s e := by
  have hm:=v.mult P P_mul
  have hu:∏ i∈s,P (i^e i)=(size22 s e:ℤ)*tau22 s e:=by
    rw [size22,tau22,Nat.cast_prod,Nat.cast_prod,←prod_mul_distrib]
    exact prod_congr rfl fun i hi=>by rw [P_pp (v.hp i hi)];push_cast;rfl
  rw [hu,P,P,Nat.cast_mul] at hm
  apply Nat.cast_injective (R:=ℤ)
  rw [Nat.cast_mul]
  apply mul_left_cancel₀ (show (size22 s e:ℤ)*x≠0 by
    have:=v.pn;have:=v.hx;positivity)
  linarith only [hm]

theorem Block22.ay (_v:Block22 s e x) :
    ∏ i∈s,y22 e i=(size22 s e:ℤ)*rad22 s := by
  rw [size22,rad22,Nat.cast_prod,Nat.cast_prod,←prod_mul_distrib]
  exact prod_congr rfl fun i _=>by simp [y22,pow_succ]

theorem Block22.lhs (v:Block22 s e x) :
    d22 s e x * ∏ i∈s,y22 e i =
      (rad22 s:ℤ)*(tot22 s:ℤ)^2*(2*P (size22 s e*x)) := by
  rw [v.ay,d22,P,P,v.tau,Nat.cast_mul,Nat.cast_mul];ring

theorem Block22.rightF (v:Block22 s e x) :
    k22 s x * ∏ i∈s,(w22 e i+1) =
      (rad22 s:ℤ)*(tot22 s:ℤ)^2*F (size22 s e*x) := by
  have hw:∏ i∈s,(w22 e i+1)=(tot22 s:ℤ)^2 * ∏ i∈s,F (i^e i):=by
    rw [v.tot,←prod_pow,←prod_mul_distrib]
    exact prod_congr rfl fun i hi=>by
      unfold w22 u22 b22
      rw [F_exact21 (v.hp i hi)]; unfold y22; ring
  rw [hw,k22,v.mult F F_mul];ring

theorem Block22.rightS (v:Block22 s e x) :
    c22 s x * ∏ i∈s,(y22 e i-1) =
      (rad22 s:ℤ)*(tot22 s:ℤ)^2*S (size22 s e*x) := by
  have hw:∏ i∈s,(y22 e i-1)=(tot22 s:ℤ) * ∏ i∈s,S (i^e i):=by
    rw [v.tot,←prod_mul_distrib]
    exact prod_congr rfl fun i hi=>(S_geom (v.hp i hi) _).symm
  rw [hw,c22,←v.tot,v.mult S S_mul];ring

theorem Block22.cancel (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ)) :
    k22 s x * ∏ i∈s,(w22 e i+1) + c22 s x * ∏ i∈s,(y22 e i-1) =
      d22 s e x * ∏ i∈s,y22 e i := by
  rw [v.rightF,v.rightS,v.lhs,equation19 (Nat.mul_pos v.pn v.hx) ha,mul_add]

end

section

set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}

theorem Block22.force (v:Block22 s e x) {q:ℕ} (hq:q∈s) (h3:3≤q)
    (hb:∀ p∈s,p≤q) (hz:z22 s e x=0) :
    q∣x.divisors.card ∨ ∃ j∈s, q≤e j+1 := by
  have hp:=v.hp q hq
  have hd:(q:ℤ)∣(rad22 s:ℤ):=Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun z:ℕ=>z) hq)
  have ht:(q:ℤ)∣d22 s e x:=by
    unfold z22 at hz
    rw [←sub_eq_zero.mp hz]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have ht':q∣2*(x*x.divisors.card)*(tot22 s)^2*tau22 s e := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ht
  have hn2:¬ q∣2:=fun hd=>by have:=Nat.le_of_dvd (by decide:0<2) hd;omega
  have hnx:=hp.coprime_iff_not_dvd.mp (v.cop q hq)
  have hnb:¬ q∣(tot22 s)^2:=by
    have hc:q.Coprime (tot22 s):=by
      apply Nat.Coprime.prod_right
      intro i hi
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have:=Nat.le_of_dvd (Nat.sub_pos_of_lt (v.hp i hi).one_lt) hd
      have:=hb i hi;omega
    exact hp.coprime_iff_not_dvd.mp (hc.pow_right _)
  rcases hp.dvd_mul.mp ht' with h|h
  · have hr:=(hp.dvd_mul.mp h).resolve_right hnb
    exact Or.inl ((hp.dvd_mul.mp ((hp.dvd_mul.mp hr).resolve_left hn2)).resolve_left hnx)
  · right
    by_contra! hn
    have hc:q.Coprime (tau22 s e):=by
      apply Nat.Coprime.prod_right
      intro i hi
      apply hp.coprime_iff_not_dvd.mpr
      exact fun hh=>(hn i hi).not_ge (Nat.le_of_dvd (Nat.succ_pos _) hh)
    exact hp.coprime_iff_not_dvd.mp hc h

def core22 (s:Finset ℕ) (e:ℕ→ℕ) (x i:ℕ) :=
  k22 s x * ∏ j∈s.erase i,u22 e j

def gain22 (s:Finset ℕ) (e:ℕ→ℕ) (x i:ℕ) :=
  (core22 s e x i-c22 s x) * ∏ j∈s.erase i,y22 e j

theorem Block22.core (v:Block22 s e x) (i:ℕ) (hi:i∈s) :
    0<core22 s e x i :=
  mul_pos v.pk (prod_pos fun j hj=>((v.rest hi).pb j hj).trans_le ((v.rest hi).bu j hj))

theorem Block22.ub (v:Block22 s e x) :
    ∏ i∈s,b22 i≤ ∏ i∈s,u22 e i :=
  prod_le_prod (fun i hi=>(v.pb i hi).le) v.bu

theorem Block22.forceTau (v:Block22 s e x) {q:ℕ} (hq:q∈s)
    (hb:∀ p∈s,p≤q) (ht:q∣x.divisors.card) (i:ℕ) (hi:i∈s) :
    0<gain22 s e x i := by
  have h1: b22 i*S x<F x :=
    (mul_le_mul_of_nonneg_right (show b22 i≤(q:ℤ)-1 by unfold b22;have:=hb i hi;omega)
      (s5_pos v.hx).le).trans_lt (tau_prime_forces_ratio20 (v.hp q hq) v.hx ht)
  have h2:=mul_lt_mul_of_pos_left h1 (Int.natCast_pos.mpr v.pr)
  have h3:=mul_lt_mul_of_pos_right h2 (prod_pos (v.rest hi).pb)
  have h4:=mul_le_mul_of_nonneg_left (v.rest hi).ub v.pk.le
  unfold gain22
  refine mul_pos (sub_pos.mpr ?_) (prod_pos (v.rest hi).py)
  unfold c22 core22
  rw [←mul_prod_erase s b22 hi]
  unfold k22 at *
  linarith only [h3,h4]

end

section

set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}

theorem Block22.tangent (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ)) (hz:z22 s e x=0) :
    ∑ i∈s,gain22 s e x i≤0 := by
  have hf:=(tangent22 (s:=s) (w:=w22 e)
    (fun i hi=>((v.py i hi).trans_le (v.pw i hi)).le)).1
  have hl:=(tangent22 (s:=s) (w:=fun i=>y22 e i-1)
    (fun i hi=>by have:=v.py i hi;omega)).2
  simp only [sub_add_cancel] at hl
  have h1:=mul_le_mul_of_nonneg_left hf v.pk.le
  have h2:=mul_le_mul_of_nonneg_left hl v.pc.le
  have h3:=v.cancel ha
  have h4:=congrArg (fun z:ℤ=>z*∏ i∈s,y22 e i) (sub_eq_zero.mp hz)
  have h5:∏ i∈s,w22 e i = (∏ i∈s,u22 e i)*∏ i∈s,y22 e i:=prod_mul_distrib
  have h6:∑ i∈s,gain22 s e x i=k22 s x*slope22 s (w22 e)-c22 s x*slope22 s (y22 e) := by
    rw [slope22,slope22,mul_sum,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun i _=>by
      unfold gain22 core22 w22;rw [prod_mul_distrib];ring
  rw [h5] at h1
  rw [h6]
  linarith only [h1,h2,h3,h4]

end

section

set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}

theorem Block22.boost (v:Block22 s e x) (hp:p∈s) {a:ℤ}
    (hu:a * ∏ i∈s.erase p,b22 i≤ ∏ i∈s.erase p,u22 e i) :
    (e p:ℤ)*a*∏ i∈s,b22 i ≤ ∏ i∈s,u22 e i := by
  rw [←mul_prod_erase s b22 hp,←mul_prod_erase s (u22 e) hp]
  have h1:=mul_le_mul_of_nonneg_left hu (mul_nonneg (v.pb p hp).le (Int.natCast_nonneg (e p)))
  have h2:=mul_le_mul_of_nonneg_right (v.pu p hp)
    (prod_pos (fun i hi=>((v.rest hp).pb i hi).trans_le ((v.rest hp).bu i hi))).le
  linarith only [h1,h2]

theorem Block22.singleBoost (v:Block22 s e x) (hp:p∈s) :
    (e p:ℤ)*∏ i∈s,b22 i ≤ ∏ i∈s,u22 e i := by
  simpa using v.boost hp (a:=1) (by simpa using (v.rest hp).ub)

theorem Block22.crux (v:Block22 s e x) (hp:p∈s) {a:ℤ}
    (hu:a*b22 p * ∏ i∈s.erase p,b22 i ≤ ∏ i∈s.erase p,u22 e i) :
    a*c22 s x≤core22 s e x p := by
  unfold core22 c22 k22
  rw [←mul_prod_erase s b22 hp]
  have h1:=mul_le_mul_of_nonneg_left hu
    (mul_nonneg (Int.natCast_nonneg (rad22 s)) (s5_pos v.hx).le)
  have h2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fs5 v.hx)
    (Int.natCast_nonneg (rad22 s)))
    (prod_pos (fun i hi=>((v.rest hp).pb i hi).trans_le ((v.rest hp).bu i hi))).le
  linarith only [h1,h2]

theorem Block22.bad (v:Block22 s e x) {i j:ℕ} (hi:i∈s) (hj:j∈s) (hij:i≠j)
    (h:core22 s e x j<c22 s x) : e i+1<j := by
  by_contra! hn
  have hu:=(v.rest hj).singleBoost (mem_erase.mpr ⟨hij,hi⟩)
  have ht:=v.crux hj (a:=1) ((mul_le_mul_of_nonneg_right
    (show 1*b22 j ≤ (e i:ℤ) by unfold b22;omega) (prod_pos (v.rest hj).pb).le).trans hu)
  linarith only [h,ht]

theorem Block22.oddBoost (v:Block22 s e x) (hp:p∈s) (ho:3≤p) :
    3 * ∏ i∈s,b22 i ≤ 2*∏ i∈s,u22 e i := by
  have hk:b22 p≤b22 p*(e p:ℤ) :=le_mul_of_one_le_right (v.pb p hp).le (by have:=v.he p hp;omega)
  have hb:2≤b22 p:=by unfold b22;omega
  have hl:3*b22 p≤2*u22 e p:=by unfold u22;linarith only [hk,hb]
  rw [←mul_prod_erase s b22 hp,←mul_prod_erase s (u22 e) hp]
  have h1:=mul_le_mul_of_nonneg_right hl (prod_pos (v.rest hp).pb).le
  have h2:=mul_le_mul_of_nonneg_left (v.rest hp).ub ((v.pb p hp).le.trans (v.bu p hp))
  linarith only [h1,h2]

theorem Block22.good (v:Block22 s e x) {i j t:ℕ} (hi:i∈s) (hj:j∈s) (hij:i≠j)
    (ht:t∈s) (hti:t≠i) (htj:t≠j) (hto:3≤t) (hb:i≤e j+1) :
    3*c22 s x≤2*core22 s e x i := by
  have hj':j∈s.erase i:=mem_erase.mpr ⟨hij.symm,hj⟩
  have r:=(v.rest hi).rest hj'
  have h1:=r.oddBoost (mem_erase.mpr ⟨htj,mem_erase.mpr ⟨hti,ht⟩⟩) hto
  have h2:b22 i*b22 j≤u22 e j:=
    (mul_le_mul_of_nonneg_right (show b22 i≤(e j:ℤ) by unfold b22;omega) (v.pb j hj).le).trans
      (by rw [mul_comm];exact v.pu j hj)
  have h3:3*b22 i * ∏ k∈s.erase i,b22 k ≤ 2*∏ k∈s.erase i,u22 e k:=by
    rw [←mul_prod_erase (s.erase i) b22 hj',←mul_prod_erase (s.erase i) (u22 e) hj']
    have h4:=mul_le_mul_of_nonneg_left h1 (mul_nonneg (v.pb i hi).le (v.pb j hj).le)
    have h5:=mul_le_mul_of_nonneg_right h2
      (prod_pos (fun k hk=>(r.pb k hk).trans_le (r.bu k hk))).le
    linarith only [h4,h5]
  unfold core22 c22 k22
  rw [←mul_prod_erase s b22 hi]
  have h4:=mul_le_mul_of_nonneg_left h3
    (mul_nonneg (Int.natCast_nonneg (rad22 s)) (s5_pos v.hx).le)
  have h5:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fs5 v.hx)
    (Int.natCast_nonneg (rad22 s)))
    (prod_pos (fun k hk=>((v.rest hi).pb k hk).trans_le ((v.rest hi).bu k hk))).le
  linarith only [h4,h5]

end

section

set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}

theorem Block22.swap (v:Block22 s e x) {i j:ℕ} (hi:i∈s) (hj:j∈s) (hij:i≠j)
    {t:ℕ} (ht:t∈s) (hti:t≠i) (htj:t≠j) (hto:3≤t) {q:ℕ} (hq:∀ t∈s,t≤q) (hb:q≤e j+1) :
    0<gain22 s e x i+gain22 s e x j := by
  have hg:=v.good hi hj hij ht hti htj hto ((hq i hi).trans hb)
  have hgi:=mul_le_mul_of_nonneg_right
    (show c22 s x ≤ 2*(core22 s e x i - c22 s x) by omega) (prod_pos (v.rest hi).py).le
  unfold gain22
  by_cases hh:c22 s x≤core22 s e x j
  · exact add_pos_of_pos_of_nonneg (mul_pos (by have:=v.pc;omega) (prod_pos (v.rest hi).py))
      (mul_nonneg (sub_nonneg.mpr hh) (prod_pos (v.rest hj).py).le)
  have hji:=v.bad hi hj hij (lt_of_not_ge hh)
  have hy:2*y22 e i ≤ y22 e j:=by
    unfold y22
    have hq1:0<q:=(v.hp j hj).pos.trans_le (hq j hj)
    have hj3:3≤j:=by have:=v.he i hi;omega
    have h0:2*i^(e i+1)≤ i^(e i+1+1):=by
      rw [pow_succ' i (e i+1)]; exact Nat.mul_le_mul_right _ (v.hp i hi).two_le
    exact_mod_cast h0.trans ((Nat.pow_le_pow_left (hq i hi) (e i+1+1)).trans
      ((Nat.pow_le_pow_right hq1 hji).trans ((exchange21 hj3 (hq j hj)).trans
        (Nat.pow_le_pow_right (v.hp j hj).pos hb))))
  have hcomp:2*∏ t∈s.erase j,y22 e t ≤ ∏ t∈s.erase i,y22 e t:=by
    apply le_of_mul_le_mul_left _ (v.py i hi)
    rw [←mul_assoc,mul_comm (y22 e i) 2]
    exact (mul_le_mul_of_nonneg_right hy (prod_pos (v.rest hj).py).le).trans
      (by rw [mul_prod_erase _ _ hi,mul_prod_erase _ _ hj])
  have hr:=mul_le_mul_of_nonneg_left hcomp v.pc.le
  have hs':=mul_pos (v.core j hj) (prod_pos (v.rest hj).py)
  linarith only [hr,hgi,hs']

theorem Block22.forceIndex (v:Block22 s e x) {j:ℕ} (hj:j∈s)
    (hs:3≤s.card) {q:ℕ} (hq:∀ t∈s,t≤q) (hb:q≤e j+1) :
    0<∑ i∈s,gain22 s e x i := by
  have htwo:1<(s.erase j).card:=by rw [card_erase_of_mem hj];omega
  obtain ⟨t,ht,ht2⟩:=exists_mem_ne htwo 2
  obtain ⟨i,hi,hit⟩:=exists_mem_ne htwo t
  obtain ⟨htj,ht⟩:=mem_erase.mp ht
  obtain ⟨hij,hi⟩:=mem_erase.mp hi
  have hto:3≤t:=by have:=(v.hp t ht).two_le;omega
  have hu:∀ t∈s.erase j,0≤gain22 s e x t:=by
    intro t ht
    obtain ⟨htj,ht⟩:=mem_erase.mp ht
    have hh:c22 s x≤core22 s e x t:=le_of_not_gt (fun h=>
      (v.bad hj ht htj.symm h).not_ge ((hq t ht).trans hb))
    exact mul_nonneg (sub_nonneg.mpr hh) (prod_pos (v.rest ht).py).le
  have hr:=single_le_sum hu (mem_erase.mpr ⟨hij,hi⟩)
  rw [←sum_erase_add s _ hj]
  exact (v.swap hi hj hij ht hit.symm htj hto hq hb).trans_le (add_le_add_left hr _)

theorem Block22.notzero (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    (hs:3≤s.card) :
    z22 s e x≠0 := by
  intro hz
  have hn:s.Nonempty:=card_pos.mp (by omega)
  let q:=s.max' hn
  have hq:q∈s:=max'_mem s hn
  have hb:∀ t∈s,t≤q:=fun t ht=>le_max' s t ht
  have h3:3≤q:=by
    obtain ⟨i,hi,hneq⟩:=exists_mem_ne (by omega:1<s.card) q
    have:=(v.hp i hi).two_le;have:=hb i hi;omega
  apply (v.tangent ha hz).not_gt
  rcases v.force hq h3 hb hz with h|⟨j,hj,h⟩
  · exact sum_pos (v.forceTau hq hb h) hn
  · exact v.forceIndex hj hs hb h

end

section

set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}

theorem Block22.radLe (v:Block22 s e x) : rad22 s≤tot22 s*tau22 s e := by
  rw [tot22,tau22,←prod_mul_distrib]
  refine prod_le_prod (fun _ _=>Nat.zero_le _) ?_
  intro i hi
  have h:=(v.hp i hi).two_le
  exact (show i≤(i-1)*2 by omega).trans (Nat.mul_le_mul_left _ (by have:=v.he i hi;omega))

theorem Block22.cLe (v:Block22 s e x) : c22 s x≤d22 s e x := by
  have h1:=(s5_pos v.hx).le
  have h2:=mul_le_mul_of_nonneg_right (show (rad22 s:ℤ)≤(tot22 s:ℤ)*tau22 s e
    by exact_mod_cast v.radLe) h1
  have h3:=mul_le_mul_of_nonneg_left (S_le_P x)
    (show 0≤(tot22 s:ℤ)*tau22 s e by positivity)
  have h4:=mul_le_mul_of_nonneg_right (h2.trans h3) (Int.natCast_nonneg (tot22 s))
  unfold c22 d22
  rw [←v.tot]
  linarith only [h4,show 0≤P x*(tot22 s:ℤ)^2*tau22 s e by have:=p5_pos v.hx;positivity]

end

section

set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}

theorem singleton22 (v:Block22 {p} e x)
    (ha:a (size22 {p} e*x)=(σ 1 (size22 {p} e*x):ℤ))
    (hn:¬ ∃ t:ℕ, size22 {p} e*x=2^t) :
    z22 {p} e x≠0 := by
  intro hz
  have h1:=v.cancel ha
  have hp:=v.hp p (mem_singleton_self _)
  simp only [size22,prod_singleton] at ha hn
  have hx:1<x:=by
    by_contra! hu
    have hx:=v.hx
    have hx1:x=1:=by omega
    subst x
    apply hn
    exact (conjecture_two_times_prime_pow 0 hp (e p)).mp (by simpa using ha) |>.imp
      (fun j hj=>by simpa using hj)
  have h2:=nonzero_single21 hp hx (v.cop p (mem_singleton_self _)) (v.he p (mem_singleton_self _)) ha
  simp only [z22,prod_singleton] at hz
  simp only [prod_singleton,w22] at h1
  have h3:k22 {p} x = c22 {p} x:=by
    linarith only [h1,congrArg (fun t:ℤ=> t*y22 e p) hz]
  simp only [k22,c22,rad22,prod_singleton,b22] at h3
  have h4:axisC20 p x=0:=by
    apply mul_left_cancel₀ (Int.natCast_pos.mpr hp.pos).ne'
    unfold axisC20;linarith only [h3]
  rw [h4,abs_zero] at h2
  exact (pow_pos (Int.natCast_pos.mpr hp.pos) (e p)).not_ge h2

theorem doubleton22 {q:ℕ} (hpq:p<q) (v:Block22 {p,q} e x)
    (ha:a (size22 {p,q} e*x)=(σ 1 (size22 {p,q} e*x):ℤ)) :
    z22 {p,q} e x≠0 := by
  have hp:p∈({p,q}:Finset ℕ):=by simp
  have hq:q∈({p,q}:Finset ℕ):=by simp
  have hn:p∉({q}:Finset ℕ):=by simp [hpq.ne]
  have h:Pair21 p q x (e p) (e q) := by
    refine ⟨⟨v.he p hp,v.he q hq,?_⟩,v.hp p hp,v.hp q hq,hpq,v.hx,(v.cop p hp).mul_left (v.cop q hq)⟩
    simpa only [size22,prod_insert hn,prod_singleton,mul_assoc] using ha
  have hei:(p:ℤ)-1=(↑(p-1):ℤ):=by rw [Nat.cast_sub h.hp.one_le];norm_num
  have hej:(q:ℤ)-1=(↑(q-1):ℤ):=by rw [Nat.cast_sub h.hq.one_le];norm_num
  have hz:z22 {p,q} e x=Z21 p q x (e p) (e q):=by
    simp only [z22,k22,c22,d22,rad22,tau22,tot22,u22,b22,prod_insert hn,prod_singleton,
      Z21,K21,N21,T21,R21,Nat.cast_mul,Nat.cast_add,Nat.cast_one,←hei,←hej]
    ring
  rw [hz];exact h.notzero

theorem Block22.universal (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    (hn:¬ ∃ t:ℕ, size22 s e*x=2^t) (hs:s.Nonempty) :
    z22 s e x≠0 := by
  have hc:=card_pos.mpr hs
  by_cases h:3≤s.card
  · exact v.notzero ha h
  by_cases h1:s.card=1
  · obtain ⟨p,rfl⟩:=Finset.card_eq_one.mp h1;exact singleton22 v ha hn
  obtain ⟨p,q,hpq,rfl⟩:=Finset.card_eq_two.mp (by omega:s.card=2)
  rcases lt_or_gt_of_ne hpq with hlt|hlt
  · exact doubleton22 hlt v ha
  · rw [Finset.pair_comm] at v ha ⊢
    exact doubleton22 hlt v ha

end

section

set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}

theorem Block22.d (v:Block22 s e x) :
    d22 s e x=↑(2*x*(size22 s e*x).divisors.card*(tot22 s)^2:ℕ) := by
  rw [d22,P,v.tau]; push_cast;ring

end

section

set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}

theorem Block22.tot_pos (v:Block22 s e x) : 0<tot22 s :=
  prod_pos fun i hi=>Nat.sub_pos_of_lt (v.hp i hi).one_lt

theorem Block22.tot_drop (v:Block22 s e x) (hp:p∈s) : tot22 (s.erase p)≤tot22 s := by
  have hu:tot22 (s.erase p)*(p-1)=tot22 s:=prod_erase_mul s (fun t=>t-1) hp
  exact (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt (v.hp p hp).one_lt)).trans_eq hu

theorem full22 (n:ℕ) : Block22 n.primeFactors n.factorization 1 :=
  ⟨fun _ hi=>(Nat.mem_primeFactors.mp hi).1,fun _ hi=>support_pos hi,
    by decide,fun _ _=>Nat.coprime_one_right _⟩

end

section

set_option maxHeartbeats 3200000

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}

theorem local_weight22 {K:ℕ} (hK:0<K) {q:ℕ} (hq:2≤q) (j:ℕ) :
    (j+1)^K≤K^K*q^j := by
  have h1:j+1≤K*2^(j/K):=(Nat.lt_mul_div_succ j hK).trans_le
    (Nat.mul_le_mul_left _ (show j/K+1≤2^(j/K) from Nat.lt_two_pow_self))
  calc
    _ ≤ (K*2^(j/K))^K:=Nat.pow_le_pow_left h1 K
    _ = K^K*2^(j/K*K):=by rw [mul_pow,←pow_mul]
    _ ≤ _:=Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hq _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self _ _)))

theorem Block22.weight (v:Block22 s e x) {K:ℕ} (hK:0<K) :
    (tau22 s e)^K ≤ (K^s.card)^K*size22 s e := by
  have h1:∏ i∈s,(e i+1)^K≤∏ i∈s,(K^K*i^e i):=
    prod_le_prod (fun _ _=>Nat.zero_le _) fun i hi=>local_weight22 hK (v.hp i hi).two_le _
  rw [prod_mul_distrib,prod_const,prod_pow,←pow_mul,Nat.mul_comm K s.card,pow_mul] at h1
  exact h1

end

section

set_option maxHeartbeats 3200000

def num23 (s u:Finset ℕ) (e:ℕ→ℕ) (x:ℕ) := (size22 s e*x)*size22 u e

structure State23 (s u:Finset ℕ) (e:ℕ→ℕ) (x:ℕ) where
  near:Block22 s e x
  far:Block22 u e x
  dis:Disjoint s u

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}

theorem Block22.primes (v:Block22 s e x) : (size22 s e).primeFactors=s := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp,hd,_⟩
    by_contra h
    have hc:p.Coprime (size22 s e):=by
      apply Nat.Coprime.prod_right;intro q hq
      exact ((Nat.coprime_primes hp (v.hp q hq)).mpr
        (by intro he;subst q;exact h hq)).pow_right _
    exact hp.coprime_iff_not_dvd.mp hc hd
  · intro hp
    exact ⟨v.hp p hp,(dvd_pow_self _ (v.he p hp).ne').trans
      (dvd_prod_of_mem (fun i=>i^e i) hp),v.pn.ne'⟩

theorem Block22.unit (v:Block22 s e x) : Block22 s e 1 :=
  ⟨v.hp,v.he,by decide,fun _ _=>Nat.coprime_one_right _⟩

theorem Block22.copx (v:Block22 s e x) : (size22 s e).Coprime x :=
  Nat.Coprime.prod_left fun i hi=>(v.cop i hi).pow_left _

theorem Block22.tc (v:Block22 s e x) : (size22 s e).divisors.card=tau22 s e := by
  simpa using v.unit.tau

theorem Block22.tau_pos (_v:Block22 s e x) : 0<tau22 s e :=
  prod_pos fun _ _=>Nat.succ_pos _

theorem Block22.tau_two (v:Block22 s e x) (hs:s.Nonempty) : 2≤tau22 s e := by
  rw [←v.tc]
  have hb:=tau_floor6 v.pn
  rw [v.primes] at hb
  exact (show 2^1≤2^s.card from Nat.pow_le_pow_right (by decide) (card_pos.mpr hs)).trans hb

theorem State23.cop (v:State23 s u e x) : (size22 s e*x).Coprime (size22 u e) := by
  refine Nat.Coprime.mul_left ?_ v.far.copx.symm
  apply Nat.Coprime.prod_left
  intro i hi
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.prod_right
  intro j hj
  exact ((Nat.coprime_primes (v.near.hp i hi) (v.far.hp j hj)).mpr
    (by intro he;subst j;exact Finset.disjoint_left.mp v.dis hi hj)).pow_right _

theorem State23.pos (v:State23 s u e x) : 0<num23 s u e x :=
  Nat.mul_pos (Nat.mul_pos v.near.pn v.near.hx) v.far.pn

theorem State23.tau (v:State23 s u e x) :
    (num23 s u e x).divisors.card=(size22 s e*x).divisors.card*tau22 u e := by
  rw [num23,v.cop.card_divisors_mul,v.far.tc]

theorem State23.absorb (v:State23 s u e x) (hp:p∈s) :
    State23 (s.erase p) u e (p^e p*x) := by
  refine ⟨v.near.split hp,⟨v.far.hp,v.far.he,(v.near.split hp).hx,?_⟩,
    Disjoint.mono_left (erase_subset _ _) v.dis⟩
  intro i hi
  exact (((Nat.coprime_primes (v.far.hp i hi) (v.near.hp p hp)).mpr
    (by intro hh;subst i;exact Finset.disjoint_left.mp v.dis hp hi)).pow_right _).mul_right
      (v.far.cop i hi)

theorem State23.n_absorb (_v:State23 s u e x) (hp:p∈s) :
    num23 (s.erase p) u e (p^e p*x)=num23 s u e x := by
  rw [num23,num23,cut22 hp]

theorem State23.fresh (v:State23 s u e x) (hp:p∈u) : p∉s:=
  fun h=>Finset.disjoint_left.mp v.dis h hp

theorem State23.notice (v:State23 s u e x) (hp:p∈u) :
    State23 (insert p s) (u.erase p) e x := by
  have aux:∀ {f:ℕ→Prop}, f p→(∀ i∈s,f i)→∀ i∈insert p s,f i:=by
    intro f h1 h2 i hi
    rcases mem_insert.mp hi with rfl|hh
    · exact h1
    · exact h2 i hh
  refine ⟨⟨aux (v.far.hp p hp) v.near.hp,aux (v.far.he p hp) v.near.he,
    v.near.hx,aux (v.far.cop p hp) v.near.cop⟩,v.far.rest hp,?_⟩
  rw [Finset.disjoint_left]
  intro i hi hj
  exact (mem_insert.mp hi).elim (mem_erase.mp hj).1
    (fun h=>Finset.disjoint_left.mp v.dis h (mem_of_mem_erase hj))

theorem State23.n_notice (v:State23 s u e x) (hp:p∈u) :
    num23 (insert p s) (u.erase p) e x=num23 s u e x := by
  rw [num23,num23,size22,prod_insert (v.fresh hp)]
  have h:size22 u e=p^e p*size22 (u.erase p) e:=(mul_prod_erase _ (fun i=>i^e i) hp).symm
  rw [h];unfold size22;ring

end

section

set_option maxHeartbeats 3200000

theorem tailS23 {M:ℤ} {n:ℕ} (hn:0<n) (hm:∀ p∈n.primeFactors,M≤p) :
    M*(S n-n) ≤ (n.primeFactors.card:ℤ)*S n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [S]
  | prime_pow p e hp he =>
    rw [Nat.primeFactors_prime_pow he.ne' hp] at hm ⊢
    have h0:=hm p (mem_singleton_self _)
    have h1:=mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr (sigma_base6 hn))
    rw [card_singleton,Nat.cast_one,one_mul]
    have h2:=S_geom hp e
    rw [pow_succ] at h2
    push_cast at h1
    push_cast
    linarith only [h1,h2]
  | coprime x y hx hy hc ix iy =>
    have hx':0<x:=by omega
    have hy':0<y:=by omega
    rw [Nat.primeFactors_mul hx'.ne' hy'.ne'] at hm ⊢
    rw [card_union_of_disjoint hc.disjoint_primeFactors,Nat.cast_add,Nat.cast_mul,S_mul hc]
    have h1:=mul_le_mul_of_nonneg_right (ix hx' (fun p hp=>hm p (mem_union_left _ hp))) (s5_pos hy').le
    have h2:=mul_le_mul_of_nonneg_right (iy hy' (fun p hp=>hm p (mem_union_right _ hp))) (Int.natCast_nonneg x)
    have h3:=mul_le_mul_of_nonneg_right (sigma_base6 hx')
      (mul_nonneg (Int.natCast_nonneg y.primeFactors.card) (s5_pos hy').le)
    linarith only [h1,h2,h3]

theorem tailF23 {M:ℤ} (hM:0≤M) {n:ℕ} (hn:0<n) (hm:∀ p∈n.primeFactors,M≤p) :
    M*(F n-P n) ≤ (n.primeFactors.card:ℤ)*F n := by
  have hd : F n≤(n.divisors.card:ℤ)*S n := by
    rw [F,S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hl:=Finset.card_le_card (Nat.divisors_subset_of_dvd hn.ne' (Nat.dvd_of_mem_divisors hi))
    rw [P,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (Int.natCast_nonneg _)
  apply le_of_mul_le_mul_right _ (s5_pos hn)
  rw [P]
  have h1:=mul_le_mul_of_nonneg_right (tailS23 hn hm) (f5_pos hn).le
  have h2:=mul_le_mul_of_nonneg_right hd (mul_nonneg hM (Int.natCast_nonneg n))
  linarith only [h1,h2]

end

section

set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}

def gap23 (y t:ℕ) := 2*P y*t - F y*t - S y

def res23 (s:Finset ℕ) (e:ℕ→ℕ) (x t:ℕ) :=
  (t:ℤ)*d22 s e x*∏ i∈s,y22 e i -
  (t:ℤ)*k22 s x*∏ i∈s,(w22 e i+1) - c22 s x*∏ i∈s,(y22 e i-1)

def z23 (s:Finset ℕ) (e:ℕ→ℕ) (x t:ℕ) :=
  (t:ℤ)*k22 s x*∏ i∈s,u22 e i + c22 s x - (t:ℤ)*d22 s e x

theorem gap_eq23 {y z:ℕ} (hy:0<y) (hz:0<z) (hc:y.Coprime z)
    (ha:a (y*z)=(σ 1 (y*z):ℤ)) (ht:z.divisors.card=t) :
    (z:ℤ)*gap23 y t=F y*(F z-P z)+S y*(S z-z) := by
  have h:=equation19 (Nat.mul_pos hy hz) ha
  rw [F_mul hc,S_mul hc,P_mul hc] at h
  subst t;unfold gap23 P at *
  linarith only [h]

theorem Block22.resEq (v:Block22 s e x) (t:ℕ) :
    res23 s e x t=(rad22 s:ℤ)*(tot22 s:ℤ)^2*gap23 (size22 s e*x) t:=by
  unfold res23 gap23
  linarith only [congrArg (fun z:ℤ=>(t:ℤ)*z) v.lhs,
    congrArg (fun z:ℤ=>(t:ℤ)*z) v.rightF,v.rightS]

theorem State23.res (v:State23 s u e x) (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ)) :
    0≤res23 s e x (tau22 u e) := by
  have hy:=Nat.mul_pos v.near.pn v.near.hx
  have hz:=v.far.pn
  have h1:=gap_eq23 hy hz v.cop ha v.far.tc
  rw [v.near.resEq]
  refine mul_nonneg (by positivity) (nonneg_of_mul_nonneg_right ?_ (Int.natCast_pos.mpr hz))
  rw [h1]
  exact add_nonneg (mul_nonneg (f5_pos hy).le (sub_nonneg.mpr (P_le_F hz)))
    (mul_nonneg (s5_pos hy).le (sub_nonneg.mpr (sigma_base6 hz)))

theorem State23.strict (v:State23 s u e x) (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    (hu:u.Nonempty) : 0<res23 s e x (tau22 u e) := by
  have hy:=Nat.mul_pos v.near.pn v.near.hx
  have hz:=v.far.pn
  have h1:=gap_eq23 hy hz v.cop ha v.far.tc
  have h2:1<size22 u e:=Nat.nonempty_primeFactors.mp (by rw [v.far.primes];exact hu)
  have h3:=H_pos h2
  rw [v.near.resEq]
  have h4:=v.near.pr
  have h5:=v.near.tot_pos
  refine mul_pos (by positivity) (pos_of_mul_pos_right ?_ (Int.natCast_nonneg (size22 u e)))
  rw [h1]
  exact add_pos_of_pos_of_nonneg (mul_pos (f5_pos hy) h3)
    (mul_nonneg (s5_pos hy).le (sub_nonneg.mpr (sigma_base6 hz)))

theorem State23.far_bound (v:State23 s u e x) (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    {M:ℤ} (hM:0≤M) (hm:∀ p∈u,M≤p) :
    M*res23 s e x (tau22 u e) ≤
      (u.card:ℤ)*tau22 u e*d22 s e x*∏ i∈s,y22 e i := by
  have hy:=Nat.mul_pos v.near.pn v.near.hx
  have hz:=v.far.pn
  have h1:=gap_eq23 hy hz v.cop ha v.far.tc
  have hms:∀ p∈(size22 u e).primeFactors,M≤p:=by rwa [v.far.primes]
  have h2:=mul_le_mul_of_nonneg_left (tailF23 hM hz hms) (f5_pos hy).le
  have h3:=mul_le_mul_of_nonneg_left (tailS23 hz hms) (s5_pos hy).le
  rw [v.far.primes] at h2 h3
  have h4:=equation19 v.pos ha
  rw [num23,P_mul v.cop,F_mul v.cop,S_mul v.cop,
    show P (size22 u e)=(size22 u e:ℤ)*tau22 u e by rw [P,v.far.tc]] at h4
  have h5:M*gap23 (size22 s e*x) (tau22 u e) ≤
      (u.card:ℤ)*2*P (size22 s e*x)*tau22 u e:=by
    apply le_of_mul_le_mul_left _ (Int.natCast_pos.mpr hz)
    linarith only [h2,h3,congrArg (fun z:ℤ=>M*z) h1,congrArg (fun z:ℤ=>(u.card:ℤ)*z) h4]
  rw [v.near.resEq,mul_assoc ((u.card:ℤ)*tau22 u e),v.near.lhs]
  linarith only [mul_le_mul_of_nonneg_left h5 (show 0≤(rad22 s:ℤ)*(tot22 s:ℤ)^2 by positivity)]

end

section

set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}

def gain23 (s:Finset ℕ) (e:ℕ→ℕ) (x t i:ℕ) :=
  ((t:ℤ)*core22 s e x i-c22 s x) * ∏ j∈s.erase i,y22 e j

theorem Block22.force23 (v:Block22 s e x) {q:ℕ} (hq:q∈s) (h3:3≤q)
    (hb:∀ p∈s,p≤q) (hz:z23 s e x t=0) :
    q∣t ∨ q∣x.divisors.card ∨ ∃ j∈s, q∣e j+1 := by
  have hp:=v.hp q hq
  have hd:(q:ℤ)∣(rad22 s:ℤ):=Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun z:ℕ=>z) hq)
  have ht:(q:ℤ)∣(t:ℤ)*d22 s e x:=by
    unfold z23 at hz
    rw [←sub_eq_zero.mp hz]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have hj:q∣t*(2*(x*x.divisors.card)*(tot22 s)^2*tau22 s e) := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ht
  rcases hp.dvd_mul.mp hj with h|ht'
  · exact Or.inl h
  right
  have hn2:¬ q∣2:=fun hd=>by have:=Nat.le_of_dvd (by decide:0<2) hd;omega
  have hnx:=hp.coprime_iff_not_dvd.mp (v.cop q hq)
  have hnb:¬ q∣(tot22 s)^2:=by
    have hc:q.Coprime (tot22 s):=by
      apply Nat.Coprime.prod_right
      intro i hi
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have:=Nat.le_of_dvd (Nat.sub_pos_of_lt (v.hp i hi).one_lt) hd
      have:=hb i hi;omega
    exact hp.coprime_iff_not_dvd.mp (hc.pow_right _)
  rcases hp.dvd_mul.mp ht' with h|h
  · have hr:=(hp.dvd_mul.mp h).resolve_right hnb
    exact Or.inl ((hp.dvd_mul.mp ((hp.dvd_mul.mp hr).resolve_left hn2)).resolve_left hnx)
  · right
    by_contra! hn
    have hc:q.Coprime (tau22 s e):=by
      apply Nat.Coprime.prod_right
      intro i hi
      exact hp.coprime_iff_not_dvd.mpr (hn i hi)
    exact hp.coprime_iff_not_dvd.mp hc h

theorem Block22.tangent23 (v:Block22 s e x)
    (hr:0<res23 s e x t) (hz:z23 s e x t=0) :
    ∑ i∈s,gain23 s e x t i<0 := by
  have hf:=(tangent22 (s:=s) (w:=w22 e)
    (fun i hi=>((v.py i hi).trans_le (v.pw i hi)).le)).1
  have hl:=(tangent22 (s:=s) (w:=fun i=>y22 e i-1)
    (fun i hi=>by have:=v.py i hi;omega)).2
  simp only [sub_add_cancel] at hl
  have h1:=mul_le_mul_of_nonneg_left hf (mul_nonneg (Int.natCast_nonneg t) v.pk.le)
  have h2:=mul_le_mul_of_nonneg_left hl v.pc.le
  unfold res23 at hr
  have h4:=congrArg (fun z:ℤ=>z*∏ i∈s,y22 e i) (sub_eq_zero.mp hz)
  have h5:∏ i∈s,w22 e i = (∏ i∈s,u22 e i)*∏ i∈s,y22 e i:=prod_mul_distrib
  have h6:∑ i∈s,gain23 s e x t i=(t:ℤ)*k22 s x*slope22 s (w22 e)-c22 s x*slope22 s (y22 e) := by
    rw [slope22,slope22,mul_sum,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun i _=>by
      unfold gain23 core22 w22;rw [prod_mul_distrib];ring
  rw [h5] at h1
  rw [h6]
  linarith only [h1,h2,hr,h4]

theorem Block22.inc23 (v:Block22 s e x) (ht:1≤t) (i:ℕ) (hi:i∈s) :
    gain22 s e x i ≤ gain23 s e x t i:=by
  unfold gain22 gain23
  have h0:=le_mul_of_one_le_left (v.core i hi).le (show 1≤(t:ℤ) by exact_mod_cast ht)
  exact mul_le_mul_of_nonneg_right (by omega) (prod_pos (v.rest hi).py).le

end

section

set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}

theorem Block22.nonneg23 (v:Block22 s e x) {i j:ℕ} (hi:i∈s) (hj:j∈s) (hij:i≠j)
    (ht:2≤t) (hb:i≤e j+1) :
    c22 s x*∏ z∈s.erase i,y22 e z ≤ gain23 s e x t i := by
  have hh:c22 s x≤core22 s e x i:=
    le_of_not_gt (fun h=>(v.bad hj hi hij.symm h).not_ge hb)
  have hg:=mul_le_mul_of_nonneg_right (show (2:ℤ)≤t by exact_mod_cast ht) (v.core i hi).le
  exact mul_le_mul_of_nonneg_right (by omega) (prod_pos (v.rest hi).py).le

theorem Block22.pair23 (v:Block22 s e x) {i j:ℕ} (hi:i∈s) (hj:j∈s) (hij:i≠j)
    (ht:2≤t) {q:ℕ} (hq:∀ z∈s,z≤q) (hb:q≤e j+1) :
    0≤gain23 s e x t i+gain23 s e x t j := by
  have hgi:=v.nonneg23 hi hj hij ht ((hq i hi).trans hb)
  have hge:0≤gain23 s e x t i:=(mul_pos v.pc (prod_pos (v.rest hi).py)).le.trans hgi
  by_cases hh:c22 s x≤core22 s e x j
  · have h0:=le_mul_of_one_le_left (v.core j hj).le (show 1≤(t:ℤ) by omega)
    exact add_nonneg hge (mul_nonneg (sub_nonneg.mpr (hh.trans h0)) (prod_pos (v.rest hj).py).le)
  have hji:=v.bad hi hj hij (lt_of_not_ge hh)
  have hy:2*y22 e i ≤ y22 e j:=by
    unfold y22
    have hq1:0<q:=(v.hp j hj).pos.trans_le (hq j hj)
    have hj3:3≤j:=by have:=v.he i hi;omega
    have h0:2*i^(e i+1)≤ i^(e i+1+1):=by
      rw [pow_succ' i (e i+1)]; exact Nat.mul_le_mul_right _ (v.hp i hi).two_le
    exact_mod_cast h0.trans ((Nat.pow_le_pow_left (hq i hi) (e i+1+1)).trans
      ((Nat.pow_le_pow_right hq1 hji).trans ((exchange21 hj3 (hq j hj)).trans
        (Nat.pow_le_pow_right (v.hp j hj).pos hb))))
  have hcomp:2*∏ t∈s.erase j,y22 e t ≤ ∏ t∈s.erase i,y22 e t:=by
    apply le_of_mul_le_mul_left _ (v.py i hi)
    rw [←mul_assoc,mul_comm (y22 e i) 2]
    exact (mul_le_mul_of_nonneg_right hy (prod_pos (v.rest hj).py).le).trans
      (by rw [mul_prod_erase _ _ hi,mul_prod_erase _ _ hj])
  have hr:=mul_le_mul_of_nonneg_left hcomp v.pc.le

  have hs':=mul_nonneg (mul_nonneg (Int.natCast_nonneg t) (v.core j hj).le) (prod_pos (v.rest hj).py).le
  have hpos:=mul_pos v.pc (prod_pos (v.rest hj).py)
  unfold gain23 at *
  linarith only [hr,hgi,hs',hpos]

theorem Block22.bad23 (v:Block22 s e x) (hr:0<res23 s e x t) (hz:z23 s e x t=0)
    (ht:2≤t) :
    ∃ q, s={q} ∧ q∣e q+1 ∧ (t:ℤ)*F x < b22 q*S x := by
  have hg:=v.tangent23 hr hz
  obtain ⟨i,hi,hn⟩:∃ i∈s,gain23 s e x t i<0:=by
    by_contra! h;exact hg.not_ge (sum_nonneg h)
  have hl:(t:ℤ)*core22 s e x i<c22 s x:=by
    by_contra! h
    exact hn.not_ge (mul_nonneg (sub_nonneg.mpr h) (prod_pos (v.rest hi).py).le)
  have hs:s.Nonempty:=⟨i,hi⟩
  let q:=s.max' hs
  have hq:q∈s:=max'_mem s hs
  have hb:∀ z∈s,z≤q:=fun z hz=>le_max' s z hz
  have hi':t< i:=by
    by_contra! h
    have h0:=mul_le_mul_of_nonneg_left (v.rest hi).ub (mul_nonneg (Int.natCast_nonneg t) v.pk.le)
    have h1:=mul_le_mul (fs5 v.hx) (show b22 i≤(t:ℤ) by unfold b22;omega)
      (v.pb i hi).le (f5_pos v.hx).le
    have h2:=mul_le_mul_of_nonneg_right h1 (mul_nonneg (Int.natCast_nonneg (rad22 s))
      (prod_pos (v.rest hi).pb).le)
    unfold core22 c22 k22 at hl
    rw [←mul_prod_erase s b22 hi] at hl
    unfold k22 at h0
    linarith only [hl,h0,h2]
  have h3:3≤q:=by have:=hb i hi;omega
  rcases v.force23 hq h3 hb hz with htq|hxq|⟨j,hj,hd⟩
  · have:=Nat.le_of_dvd (by omega:0<t) htq;have:=hb i hi;omega
  · exact (hn.not_ge ((v.forceTau hq hb hxq i hi).le.trans (v.inc23 (by omega) i hi))).elim
  have hmax:=Nat.le_of_dvd (Nat.succ_pos _) hd
  by_cases hm:1<s.card
  · obtain ⟨k,hk,hkj⟩:=exists_mem_ne hm j
    have hu:∀ z∈s.erase j,0≤gain23 s e x t z:=by
      intro z hz
      obtain ⟨hzj,hz⟩:=mem_erase.mp hz
      exact (mul_pos v.pc (prod_pos (v.rest hz).py)).le.trans
        (v.nonneg23 hz hj hzj ht ((hb z hz).trans hmax))
    have hh:=single_le_sum hu (mem_erase.mpr ⟨hkj,hk⟩)
    rw [←sum_erase_add s _ hj] at hg
    exact (hg.not_ge ((v.pair23 hk hj hkj ht hb hmax).trans (add_le_add_left hh _))).elim
  have hs':s={q}:=eq_singleton_iff_unique_mem.mpr
    ⟨hq,fun z hz=>card_le_one_iff.mp (by omega:s.card≤1) hz hq⟩
  have hjq:=card_le_one_iff.mp (by omega:s.card≤1) hj hq
  have hiq:=card_le_one_iff.mp (by omega:s.card≤1) hi hq
  rw [hjq] at hd
  rw [hiq,hs'] at hl
  simp only [core22,c22,k22,erase_singleton,prod_empty,mul_one,prod_singleton,rad22] at hl
  refine ⟨q,hs',hd,?_⟩
  apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg q)
  linarith only [hl]

end

section

set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}

structure Resonance23 (p H t x:ℕ) : Prop where
  pr:p.Prime
  div:p∣H
  hpos:0<H
  far:2≤t
  xpos:0<x
  cop:p.Coprime x
  slope:(t:ℤ)*F x<b22 p*S x
  eq:(p:ℤ)*t*((b22 p*H-1)*F x) + (p:ℤ)*b22 p*S x =
    2*P x*(b22 p)^2*H*t

variable {H:ℕ}

theorem one23 (v:Block22 {p} e x) (ht:2≤t) (hd:p∣e p+1)
    (hs:(t:ℤ)*F x<b22 p*S x) (hz:z23 {p} e x t=0) :
    Resonance23 p (e p+1) t x := by
  have h:=mem_singleton_self p
  have hp:=v.hp p h
  refine ⟨hp,hd,Nat.succ_pos _,ht,v.hx,v.cop p h,hs,?_⟩
  have hi:(↑(p-1):ℤ)=b22 p:=by rw [Nat.cast_sub hp.one_le];simp [b22]
  simp only [z23,k22,d22,c22,rad22,tau22,tot22,u22,prod_singleton,hi] at hz
  push_cast at hz ⊢
  linarith only [hz]

theorem Resonance23.tp (v:Resonance23 p H t x) : t+1<p := by
  have h1:=mul_le_mul_of_nonneg_left (fs5 v.xpos) (Int.natCast_nonneg t)
  have h2:=lt_of_mul_lt_mul_right (h1.trans_lt v.slope) (s5_pos v.xpos).le
  unfold b22 at h2;omega

theorem Resonance23.bp (v:Resonance23 p H t x) : 0<b22 p:=by
  unfold b22;have:=v.tp;omega

theorem Resonance23.gap (v:Resonance23 p H t x) :
    b22 p*H*t*(2*b22 p*P x - (p:ℤ)*F x) =
      (p:ℤ)*(b22 p*S x - (t:ℤ)*F x) := by
  linarith only [v.eq]

theorem Resonance23.delta (v:Resonance23 p H t x) :
    (p:ℤ)*F x < 2*b22 p*P x := by
  have h1:=mul_pos (Int.natCast_pos.mpr v.pr.pos) (sub_pos.mpr v.slope)
  rw [←v.gap] at h1
  exact sub_pos.mp (pos_of_mul_pos_right h1 (by have:=v.bp;positivity))

theorem Resonance23.small (v:Resonance23 p H t x) :
    (t*x.divisors.card)≤2*(p-2) := by
  have h1:=abundancy_square5 v.xpos
  have h2:=mul_lt_mul_of_pos_right v.delta (f5_pos v.xpos)
  have h3:S x*(x.divisors.card:ℤ)*p<2*b22 p*F x:=by
    apply lt_of_mul_lt_mul_right _ (p5_pos v.xpos).le
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg x)
    have hf:=mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg p)
    have hg:=mul_lt_mul_of_pos_right h2 (Int.natCast_pos.mpr v.xpos)
    unfold P at *
    linarith only [hf,hg]
  have h4:=mul_lt_mul_of_pos_right h3 (Int.natCast_pos.mpr (by have:=v.far;omega:0<t))
  have h5:=mul_lt_mul_of_pos_right v.slope (v.bp)
  have h6:(t:ℤ)*x.divisors.card*p<2*(b22 p)^2:=by
    apply lt_of_mul_lt_mul_right _ (s5_pos v.xpos).le
    linarith only [h4,h5]
  have hp:2<(p:ℤ):=by have:=v.tp;have:=v.far;omega
  have h7:(t:ℤ)*x.divisors.card < 2*((p:ℤ)-2)+1:=by
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg p)
    unfold b22 at h6
    linarith only [h6,hp]
  have hh:(↑(t*x.divisors.card):ℤ)≤↑(2*(p-2):ℕ):=by
    push_cast [Nat.cast_sub v.pr.two_le];omega
  exact_mod_cast hh

end

section

set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}

theorem State23.min (v:State23 s u e x)
    (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ)) (hz:z23 s e x (tau22 u e)≠0)
    {m:ℤ} (hm:0≤m) (hy:∀ i∈s,m≤y22 e i) (hu:∀ i∈u,m≤ i) :
    m ≤ ((s.card:ℤ)+u.card)*tau22 u e*d22 s e x := by
  have r:=v.near
  let t:=tau22 u e
  have ht:0<(t:ℤ):=Int.natCast_pos.mpr v.far.tau_pos
  have hpk:=mul_pos ht r.pk
  have hpd:=r.pc.trans_le r.cLe
  have hres:=v.res ha
  have hfar:=v.far_bound ha hm hu
  change 0≤res23 s e x t at hres
  change m*res23 s e x t ≤
    (u.card:ℤ)*t*d22 s e x*∏ i∈s,y22 e i at hfar
  change z23 s e x t≠0 at hz
  change m≤((s.card:ℤ)+u.card)*t*d22 s e x
  have hpa:∀ i∈s, 0≤w22 e i:=fun i hi=>((r.py i hi).trans_le (r.pw i hi)).le
  have hpb:∀ i∈s, 0≤y22 e i-1:=fun i hi=>by have:=r.py i hi;omega
  have hu:∏ i∈s,w22 e i=(∏ i∈s,u22 e i)*∏ i∈s,y22 e i:=prod_mul_distrib
  have h0:=prod_pos r.py
  unfold res23 at hres hfar
  have h2:=mul_nonneg r.pc.le (prod_nonneg hpb)
  apply le_of_mul_le_mul_right _ h0
  unfold z23 at hz
  rcases lt_or_gt_of_ne hz with hn|hn
  · have he:=mul_le_mul_of_nonneg_right (show (t:ℤ)*k22 s x*∏ i∈s,u22 e i+c22 s x+1≤(t:ℤ)*d22 s e x
      by omega) h0.le
    have h3:=mul_le_mul_of_nonneg_left (tangent22 hpa).2 hpk.le
    rw [hu] at h3
    have h4:=mul_le_mul_of_nonneg_left (prod_le_prod hpb
      (fun i _=>show y22 e i-1≤y22 e i by omega)) r.pc.le
    have h5:∏ i∈s,y22 e i≤res23 s e x t+(t:ℤ)*k22 s x * slope22 s (fun i=>w22 e i+1):=by
      unfold res23;linarith only [he,h3,h4]
    have hh:=mul_le_mul_of_nonneg_left h5 hm
    unfold res23 at hh
    have h6:=scale_slope22 (s:=s) (w:=fun i=>w22 e i+1) (M:=m)
      (fun i hi=>by have:=hpa i hi;omega) (fun i hi=>by have:=hy i hi;have:=r.pw i hi;omega)
    have h7:=mul_le_mul_of_nonneg_left h6 hpk.le
    have h8:=mul_le_mul_of_nonneg_left (show (t:ℤ)*k22 s x*∏ i∈s,(w22 e i+1)≤(t:ℤ)*d22 s e x*∏ i∈s,y22 e i
      by linarith only [hres,h2]) (Int.natCast_nonneg s.card)
    linarith only [hh,h7,h8,hfar]
  · have he:=mul_le_mul_of_nonneg_right (show (t:ℤ)*d22 s e x+1≤(t:ℤ)*k22 s x*∏ i∈s,u22 e i+c22 s x
      by omega) h0.le
    have h3:=mul_le_mul_of_nonneg_left (prod_le_prod hpa
      (fun i _=>show w22 e i≤w22 e i+1 by omega)) hpk.le
    rw [hu] at h3
    have h4:=(tangent22 hpb).2
    simp only [sub_add_cancel] at h4
    have h5:∏ i∈s,y22 e i≤c22 s x*slope22 s (y22 e):=by
      linarith only [he,hres,h3,mul_le_mul_of_nonneg_left h4 r.pc.le]
    have hh:=mul_le_mul_of_nonneg_left h5 hm
    have h6:=scale_slope22 (fun i hi=>(r.py i hi).le) hy
    have h7:=mul_le_mul_of_nonneg_left h6 r.pc.le
    have h8:=mul_le_mul_of_nonneg_right (r.cLe.trans (le_mul_of_one_le_left hpd.le (show 1≤(t:ℤ) by omega)))
      (mul_nonneg (Int.natCast_nonneg s.card) h0.le)
    linarith only [hh,h7,h8,mul_nonneg (Int.natCast_nonneg u.card) (mul_nonneg (mul_nonneg ht.le hpd.le) h0.le)]

end

section

set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}

structure Special23 (n p:ℕ) : Prop where
  mem:p∈n.primeFactors
  div:p∣n.factorization p + 1
  small:n.divisors.card ≤ 2*(p-2)*(n.factorization p+1)
  exact:∃ x z:ℕ, 1<z ∧ (p^n.factorization p*x).Coprime z ∧
    n=p^n.factorization p*x*z ∧ Resonance23 p (n.factorization p+1) z.divisors.card x

def Except23 (n:ℕ) := ∃ p:ℕ, Special23 n p

theorem State23.singleton (v:State23 {p} u e x) (hu:u.Nonempty)
    (h:Resonance23 p (e p+1) (tau22 u e) x) :
    Special23 (num23 {p} u e x) p := by
  have hprime:=v.near.hp p (mem_singleton_self _)
  have hpp:0<p^e p:=Nat.pow_pos hprime.pos
  have hu':1<size22 u e:=Nat.nonempty_primeFactors.mp (by rw [v.far.primes];exact hu)
  have hx:=h.xpos
  have hp1:¬p∣size22 u e:=by
    intro hd
    have hm:p∈(size22 u e).primeFactors:=Nat.mem_primeFactors.mpr ⟨hprime,hd,v.far.pn.ne'⟩
    rw [v.far.primes] at hm
    exact v.fresh hm (mem_singleton_self _)
  have h1:(num23 {p} u e x).factorization p=e p:=by
    rw [num23,show size22 {p} e=p^e p by simp [size22],
      Nat.factorization_mul (Nat.mul_pos hpp hx).ne' v.far.pn.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hp1,add_zero,
      Nat.factorization_mul hpp.ne' hx.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hprime.coprime_iff_not_dvd.mp h.cop),
      add_zero,hprime.factorization_pow,Finsupp.single_eq_same]
  constructor
  · rw [num23,Nat.primeFactors_mul (Nat.mul_pos v.near.pn hx).ne' v.far.pn.ne',
      Nat.primeFactors_mul v.near.pn.ne' hx.ne',v.near.primes]
    simp
  · rw [h1];exact h.div
  · rw [h1,v.tau,v.near.tau,show tau22 {p} e=e p+1 by simp [tau22]]
    linarith only [Nat.mul_le_mul_right (e p+1) h.small]
  · rw [h1]
    refine ⟨x,size22 u e,hu',?_,?_,by rw [v.far.tc];exact h⟩
    · simpa only [size22,prod_singleton] using v.cop
    · simp [num23,size22]

theorem State23.separate (v:State23 s u e x) (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    (hn:¬∃ k:ℕ,num23 s u e x=2^k) (he:¬Except23 (num23 s u e x))
    (h:s.Nonempty ∨ u.Nonempty) : z23 s e x (tau22 u e)≠0 := by
  rcases u.eq_empty_or_nonempty with hu|hu
  · subst u
    simp only [num23,show size22 ∅ e=1 by simp [size22],mul_one] at ha hn
    have hs:s.Nonempty:=h.resolve_right (by simp)
    simpa [z23,z22,tau22] using v.near.universal ha hn hs
  intro hz
  have ht:=v.far.tau_two hu
  obtain ⟨p,hp,hd,hs⟩:=v.near.bad23 (v.strict ha hu) hz ht
  subst s
  exact he ⟨p,v.singleton hu (one23 v.near ht hd hs hz)⟩

theorem State23.move (v:State23 s u e x) (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    (hn:¬∃ k:ℕ,num23 s u e x=2^k) (he:¬Except23 (num23 s u e x))
    (h:s.Nonempty ∨ u.Nonempty)
    {C:ℕ} (hc:2*(s.card+u.card)*(num23 s u e x).divisors.card≤C) :
    (∃ p∈s,p^(e p+1)≤C*x*(tot22 s)^2) ∨ (∃ p∈u,p≤C*x*(tot22 s)^2) := by
  by_contra! hb
  obtain ⟨hl,hr⟩:=hb
  let m:=C*x*(tot22 s)^2+1
  have hy:∀ i∈s,(m:ℤ)≤y22 e i:=by
    intro i hi
    unfold y22
    exact_mod_cast (show m≤ i^(e i+1) from hl i hi)
  have hu:∀ i∈u,(m:ℤ)≤ i:=by
    intro i hi
    exact_mod_cast (show m≤ i from hr i hi)
  have hh:=v.min ha (v.separate ha hn he h) (Int.natCast_nonneg m) hy hu
  rw [v.near.d] at hh
  have hh':m≤(s.card+u.card)*tau22 u e*(2*x*(size22 s e*x).divisors.card*(tot22 s)^2)
    :=by exact_mod_cast hh
  rw [v.tau] at hc
  have hw:=Nat.mul_le_mul_right (x*(tot22 s)^2) hc
  unfold m at hh'
  linarith only [hh',hw]

end

section

set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}

theorem State23.cascade (v:State23 s u e x)
    (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    (hn:¬∃ k:ℕ,num23 s u e x=2^k) (he:¬Except23 (num23 s u e x))
    {C:ℕ} (hc:0<C) (hd:2*(s.card+u.card)*(num23 s u e x).divisors.card≤C) :
    num23 s u e x≤(C*x*(tot22 s)^2)^(2^s.card*6^u.card) := by
  generalize hk:s.card+2*u.card=k
  induction k using Nat.strong_induction_on generalizing s u x with
  | h k ih =>
    by_cases h:s.Nonempty ∨ u.Nonempty
    · rcases v.move ha hn he h hd with ⟨p,hp,hb⟩|⟨p,hp,hb⟩
      · have h1:=v.n_absorb hp
        have hs:0<s.card:=card_pos.mpr ⟨p,hp⟩
        have h2:(s.erase p).card+2*u.card<k:=by rw [card_erase_of_mem hp];omega
        have h3:2*((s.erase p).card+u.card)*(num23 (s.erase p) u e (p^e p*x)).divisors.card≤C:=by
          rw [h1,card_erase_of_mem hp]
          exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega:s.card-1+u.card≤s.card+u.card))).trans hd
        have low:=ih _ h2 (v.absorb hp) (by rw [h1];exact ha) (by rw [h1];exact hn)
          (by rw [h1];exact he) h3 rfl
        have h4:C*(p^e p*x)*(tot22 (s.erase p))^2≤(C*x*(tot22 s)^2)^2:=by
          have h5:=Nat.mul_le_mul_left (C*(p^e p*x)) (Nat.pow_le_pow_left (v.near.tot_drop hp) 2)
          have h6:=(Nat.pow_le_pow_right (v.near.hp p hp).pos (Nat.le_succ (e p))).trans hb
          exact h5.trans (by linarith only [Nat.mul_le_mul_right (C*x*(tot22 s)^2) h6])
        rw [h1] at low
        refine low.trans ((Nat.pow_le_pow_left h4 _).trans_eq ?_)
        rw [←pow_mul,←Nat.mul_assoc,card_erase_of_mem hp,←pow_succ' 2,
          show s.card-1+1=s.card by omega]
      · have h1:=v.n_notice hp
        have hu:0<u.card:=card_pos.mpr ⟨p,hp⟩
        have h2:(insert p s).card+2*(u.erase p).card<k:=by
          rw [card_erase_of_mem hp,card_insert_of_notMem (v.fresh hp)];omega
        have h3:2*((insert p s).card+(u.erase p).card)*
            (num23 (insert p s) (u.erase p) e x).divisors.card≤C:=by
          rw [h1,card_erase_of_mem hp,card_insert_of_notMem (v.fresh hp),
            show s.card+1+(u.card-1)=s.card+u.card by omega];exact hd
        have low:=ih _ h2 (v.notice hp) (by rw [h1];exact ha) (by rw [h1];exact hn)
          (by rw [h1];exact he) h3 rfl
        have h4:C*x*(tot22 (insert p s))^2≤(C*x*(tot22 s)^2)^3:=by
          have hh:tot22 (insert p s)=(p-1)*tot22 s:=prod_insert (v.fresh hp)
          rw [hh,mul_pow]
          have h5:=Nat.pow_le_pow_left ((Nat.sub_le p 1).trans hb) 2
          linarith only [Nat.mul_le_mul_right (C*x*(tot22 s)^2) h5]
        rw [h1] at low
        refine low.trans ((Nat.pow_le_pow_left h4 _).trans_eq ?_)
        rw [←pow_mul,card_insert_of_notMem (v.fresh hp),pow_succ 2,card_erase_of_mem hp]
        have hh:6^u.card=6^(u.card-1)*6:=by rw [←pow_succ,show u.card-1+1=u.card by omega]
        rw [hh];ring
    · push Not at h
      obtain ⟨hs,hu⟩:=h
      subst s;subst u
      simpa [num23,size22,tot22] using Nat.le_mul_of_pos_left x hc

theorem cascade23 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ))
    (hn:¬∃ k:ℕ,n=2^k) (he:¬Except23 n) :
    n≤(2*n.primeFactors.card*n.divisors.card)^(6^n.primeFactors.card) := by
  have v:State23 ∅ n.primeFactors n.factorization 1:=
    ⟨⟨by simp,by simp,by decide,by simp⟩,full22 n,by simp⟩
  have hi:num23 ∅ n.primeFactors n.factorization 1=n:=by
    simp only [num23,size22,prod_empty,mul_one,one_mul]
    exact (Nat.prod_primeFactors_pow_factorization h.ne').symm
  have h1:=three_blocks6 h hn ha
  have h2:0<n.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,h.ne'⟩⟩
  have h3:=v.cascade (by rwa [hi]) (by rwa [hi]) (by rwa [hi])
    (C:=2*n.primeFactors.card*n.divisors.card) (by positivity) (by simp [hi])
  simpa [hi,tot22] using h3

end

section

set_option maxHeartbeats 3200000

variable {n p q:ℕ}

theorem tau_erase23 {s:Finset ℕ} (h:s⊆n.primeFactors) :
    2^s.card≤tau22 s n.factorization := by
  rw [←prod_const]
  exact prod_le_prod (fun _ _=>by decide) (fun i hi=>by have:=support_pos (h hi);omega)

theorem Special23.base (v:Special23 n p) :
    2^(n.primeFactors.card-1) ≤ 2*(p-2) := by
  have h:=v.mem
  have hd:=v.small
  rw [Nat.card_divisors (Nat.mem_primeFactors.mp h).2.2,
    ←prod_erase_mul n.primeFactors _ h] at hd
  have h1:=tau_erase23 (n:=n) (erase_subset p n.primeFactors)
  rw [card_erase_of_mem h] at h1
  exact h1.trans (Nat.le_of_mul_le_mul_right hd (Nat.succ_pos _))

theorem Special23.heavy (v:Special23 n p) (hr:3≤n.primeFactors.card) :
    2^(n.primeFactors.card-2)+2≤p ∧ p≤n.factorization p+1 := by
  have h:=v.base
  rw [show n.primeFactors.card-1=(n.primeFactors.card-2)+1 by omega,pow_succ] at h
  have hp:=(Nat.mem_primeFactors.mp v.mem).1.two_le
  exact ⟨by omega,Nat.le_of_dvd (Nat.succ_pos _) v.div⟩

theorem Special23.others (v:Special23 n p) (hr:3≤n.primeFactors.card)
    (hq:q∈n.primeFactors) (hqp:q≠p) :
    n.factorization q+1≤p-2 := by
  have hp:=v.mem
  have hq':q∈n.primeFactors.erase p:=mem_erase.mpr ⟨hqp,hq⟩
  have hd:=v.small
  rw [Nat.card_divisors (Nat.mem_primeFactors.mp hp).2.2,
    ←prod_erase_mul n.primeFactors _ hp,←prod_erase_mul (n.primeFactors.erase p) _ hq'] at hd
  have h1:=tau_erase23 (n:=n) ((erase_subset q (n.primeFactors.erase p)).trans (erase_subset p _))
  have h2:2≤tau22 ((n.primeFactors.erase p).erase q) n.factorization:=by
    refine le_trans (show 2^1≤2^((n.primeFactors.erase p).erase q).card from ?_) h1
    exact Nat.pow_le_pow_right (by decide) (by rw [card_erase_of_mem hq',card_erase_of_mem hp];omega)
  have h3:=(Nat.le_of_mul_le_mul_right hd (Nat.succ_pos _))
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ h2).trans h3) (by decide:0<2)

theorem Special23.unique (v:Special23 n p) (w:Special23 n q) (hr:3≤n.primeFactors.card) :
    p=q := by
  by_contra h
  have:=v.others hr w.mem (Ne.symm h)
  have:=w.others hr v.mem h
  have:=(v.heavy hr).2
  have:=(w.heavy hr).2
  omega

end

section

set_option maxHeartbeats 3200000

def index23 (r:ℕ) := 2*6^r

def cap23 (r:ℕ) := (2*r*(index23 r)^r)^(index23 r)

theorem bound23 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k) (he:¬Except23 n) :
    n≤cap23 n.primeFactors.card := by
  let r:=n.primeFactors.card
  let K:=index23 r
  have hw:=(full22 n).weight (K:=K) (by unfold K index23;positivity)
  have hu:size22 n.primeFactors n.factorization=n:=
    (Nat.prod_primeFactors_pow_factorization h.ne').symm
  rw [←(full22 n).tc,hu] at hw
  have h1:=Nat.pow_le_pow_left (cascade23 h ha hn he) 2
  rw [←pow_mul,Nat.mul_comm (6^n.primeFactors.card),mul_pow (2*n.primeFactors.card)] at h1
  apply Nat.le_of_mul_le_mul_right _ h
  rw [←sq]
  exact h1.trans ((Nat.mul_le_mul_left ((2*r)^K) hw).trans_eq
    (by rw [←mul_assoc,←mul_pow];rfl))

end

section

set_option maxHeartbeats 3200000

variable {p H t x:ℕ}

def u23 (x:ℕ) := 2*P x-F x

def delta23 (p x:ℕ) := b22 p*u23 x-F x

theorem Resonance23.U (v:Resonance23 p H t x) : 0<u23 x ∧ 0<delta23 p x := by
  have h:=v.delta
  have h1:0<delta23 p x:=by
    unfold delta23 u23 b22;unfold b22 at h;linarith only [h]
  have h2:0<b22 p*u23 x:=(f5_pos v.xpos).trans (sub_pos.mp h1)
  exact ⟨pos_of_mul_pos_right h2 v.bp.le,h1⟩

theorem Resonance23.yDiv (v:Resonance23 p H t x) : b22 p∣(t:ℤ)*F x := by
  have h1:b22 p∣(p:ℤ)*(b22 p*S x-(t:ℤ)*F x) := by
    rw [←v.gap]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  obtain ⟨a,ha⟩:=h1
  refine ⟨(p:ℤ)*S x-(t:ℤ)*F x-a,?_⟩
  unfold b22 at *
  linarith only [ha]

theorem Resonance23.algebra (v:Resonance23 p H t x) :
    ∃ w d:ℕ, 0<w ∧ 0<d ∧ H=p*w ∧
      (t:ℤ)*delta23 p x = b22 p*d ∧
      S x - (t:ℤ)*u23 x = ((w:ℤ)*b22 p-1)*d ∧
      (p:ℤ)*S x - 2*t*P x = ((H:ℤ)*b22 p-1)*d ∧
      (t:ℤ)*F x = b22 p*((t:ℤ)*u23 x-d) ∧
      (w:ℤ)*b22 p*d<S x := by
  obtain ⟨w,hw⟩:=v.div
  have hw0:0<w:=by
    by_contra! hh
    rw [show w=0 by omega,mul_zero] at hw
    have:=v.hpos;omega
  obtain ⟨c,hc⟩:=v.yDiv
  have h0: b22 p*((t:ℤ)*u23 x-c)=(t:ℤ)*delta23 p x := by
    unfold delta23;linarith only [hc]
  have ht:0<(t:ℤ):=by have:=v.far;omega
  have hd:0<(t:ℤ)*u23 x-c:=pos_of_mul_pos_right
    (h0.trans_gt (mul_pos ht v.U.2)) v.bp.le
  let d:=((t:ℤ)*u23 x-c).toNat
  have he:(d:ℤ)=(t:ℤ)*u23 x-c:=Int.toNat_of_nonneg hd.le
  have hd0:0<d:=Int.natCast_pos.mp (he.trans_gt hd)
  have h1:(t:ℤ)*delta23 p x=b22 p*d:=by rw [he,h0]
  have h2:(t:ℤ)*F x=b22 p*((t:ℤ)*u23 x-d):=by rw [he,sub_sub_cancel,hc]
  have h3: b22 p*S x-(t:ℤ)*F x=(w:ℤ)*b22 p^2*d:=by
    apply mul_left_cancel₀ (Int.natCast_pos.mpr v.pr.pos).ne'
    have h4:=v.gap
    have h5:=congrArg (fun z:ℤ=>(p:ℤ)*w*b22 p*z) h1
    rw [hw,Nat.cast_mul] at h4
    have h6:delta23 p x=2*b22 p*P x-(p:ℤ)*F x:=by unfold delta23 u23 b22;ring
    rw [h6] at h5
    linarith only [h4,h5]
  have h4:S x-(t:ℤ)*u23 x=((w:ℤ)*b22 p-1)*d:=by
    apply mul_left_cancel₀ v.bp.ne'
    linarith only [h2,h3]
  refine ⟨w,d,hw0,hd0,hw,h1,h4,?_,h2,?_⟩
  · rw [hw,Nat.cast_mul]
    have h5:=congrArg (fun z:ℤ=>(p:ℤ)*z) h4
    unfold b22 u23 at *
    linarith only [h2,h5]
  · have h5:0<(t:ℤ)*u23 x-d:=
      pos_of_mul_pos_right (h2.symm.trans_gt (mul_pos ht (f5_pos v.xpos))) v.bp.le
    linarith only [h4,h5]

end

section

set_option maxHeartbeats 3200000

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

end

section

set_option maxHeartbeats 3200000

variable {n p:ℕ}

theorem Special23.four (v:Special23 n p) : 4≤n.primeFactors.card := by
  obtain ⟨x,z,hz,hc,hn,r⟩:=v.exact
  have hpp:=Nat.pow_pos r.pr.pos (n:=n.factorization p)
  have hz0:0<z:=by omega
  have hu:=r.support
  have he:=support_pos v.mem
  have hv:=card_pos.mpr (Nat.nonempty_primeFactors.mpr hz)
  let H:=n.factorization p
  have hh:n.primeFactors.card=(p^H*x*z).primeFactors.card:=congrArg
    (fun m:ℕ=>m.primeFactors.card) hn
  rw [hh,Nat.primeFactors_mul (Nat.mul_pos hpp r.xpos).ne' hz0.ne',
    card_union_of_disjoint hc.disjoint_primeFactors,Nat.primeFactors_mul hpp.ne' r.xpos.ne',
    card_union_of_disjoint (r.cop.pow_left _).disjoint_primeFactors,
    Nat.primeFactors_prime_pow he.ne' r.pr,card_singleton]
  omega

theorem dichotomy23 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k) :
    n≤cap23 n.primeFactors.card ∨
    (4≤n.primeFactors.card ∧ ∃! p:ℕ,Special23 n p) := by
  by_cases he:Except23 n
  · obtain ⟨p,v⟩:=he
    exact Or.inr ⟨v.four,p,v,fun q w=>w.unique v (by have:=v.four;omega)⟩
  exact Or.inl (bound23 h ha hn he)

theorem three23 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hc:n.primeFactors.card≤3) : n≤cap23 3 := by
  rcases dichotomy23 h ha hn with hv|⟨h4,_⟩
  · rw [show n.primeFactors.card=3 by have:=three_blocks6 h hn ha;omega] at hv
    exact hv
  · omega

end

section

set_option maxHeartbeats 3200000

variable {p e:ℕ}

theorem F_double25 (hp:p.Prime) (a:ℕ) :
    F (p^(2*a+1))=(1+(p:ℤ)^(a+1))*F (p^a)+
      ((a:ℤ)+1)*(p:ℤ)^(a+1)*S (p^a) := by
  have h0:0<(p:ℤ)-1:=by have:=hp.two_le;omega
  apply mul_left_cancel₀ (sq_pos_of_pos h0).ne'
  have h1:=F_exact21 hp (2*a+1)
  rw [show 2*a+1+1=(a+1)+(a+1) by omega,pow_add (p:ℤ)] at h1
  push_cast at h1
  have h2:=congrArg (fun z:ℤ=>(1+(p:ℤ)^(a+1))*z) (F_exact21 hp a)
  have h3:=congrArg (fun z:ℤ=>((a:ℤ)+1)*(p:ℤ)^(a+1)*((p:ℤ)-1)*z) (S_geom hp a)
  linarith only [h1,h2,h3]

theorem odd_square25 {u:ℤ} (hu:Odd u) : ∃ m:ℤ,1+u^2=2*m ∧ Odd m := by
  obtain ⟨a,ha⟩:=hu
  exact ⟨2*(a^2+a)+1,by rw [ha];ring,⟨a^2+a,rfl⟩⟩

theorem odd_gain25 (hp:p.Prime) (ho:Odd p) (he:Odd e) :
    ∃ c m:ℤ, 0<c ∧ Odd m ∧ F (p^e)=c*m ∧ 2*c∣S (p^e) ∧ 2*c∣((e:ℤ)+1) := by
  have hop:Odd (p:ℤ):=by rw [Int.odd_iff];rw [Nat.odd_iff] at ho;omega
  induction e using Nat.strong_induction_on with
  | h e ih =>
    obtain ⟨a,rfl⟩:=he
    rcases Nat.even_or_odd a with ha|ha
    · have hf:= (F_mod_two hp ho a).2
      have hs:= S_odd_power hp ho a
      refine ⟨1,F (p^(2*a+1)),by decide,?_,by ring,?_,?_⟩
      · rw [Int.odd_iff,Nat.even_iff] at *
        omega
      · rw [mul_one];exact even_iff_two_dvd.mp hs
      · omega
    obtain ⟨c,m,hc,hm,hf,hs,he⟩:=ih a (by omega) ha
    obtain ⟨t,ht⟩:=ha
    obtain ⟨z,hz,hzo⟩:=odd_square25 (hop.pow : Odd ((p:ℤ)^(t+1)))
    rw [←pow_mul,show (t+1)*2=a+1 by omega] at hz
    have h1:S (p^(2*a+1))=(1+(p:ℤ)^(a+1))*S (p^a):=by
      rw [show 2*a+1=a+a+1 by omega,S_block hp];ring
    obtain ⟨d,hd⟩:=hs
    obtain ⟨g,hg⟩:=he
    refine ⟨2*c,z*m+((a:ℤ)+1)*(p:ℤ)^(a+1)*d,by positivity,
      (hzo.mul hm).add_even ((show Even ((a:ℤ)+1) from ⟨(t:ℤ)+1,by omega⟩).mul_right _ |>.mul_right _),?_,?_,?_⟩
    · rw [F_double25 hp,hz,hf,hd];ring
    · exact ⟨z*d,by rw [h1,hz,hd];ring⟩
    · exact ⟨g,by push_cast;linarith only [hg]⟩

end

section

set_option maxHeartbeats 3200000

variable {p H x ℓ a:ℕ}

theorem odd_binary25 (k:ℕ) : Odd (F (2^k)) := by
  rw [F_two,pow_succ]
  exact ⟨(k:ℤ)*2^k,by ring⟩

end

section

set_option maxHeartbeats 3200000

variable {p H t x:ℕ}

theorem two_prime_parts25 {m:ℕ} (h:m.primeFactors.card=2) :
    ∃ u v a b:ℕ, u.Prime ∧ v.Prime ∧ u<v ∧ m=u^(a+1)*v^(b+1) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at h
  | one => simp at h
  | prime_pow p e hp he => rw [Nat.primeFactors_prime_pow he.ne' hp,card_singleton] at h;omega
  | coprime x y hx hy hc _ _ =>
    rw [Nat.primeFactors_mul (by omega : x≠0) (by omega : y≠0),
        Finset.card_union_of_disjoint hc.disjoint_primeFactors] at h
    have h0:= Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hx)
    have h1:= Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hy)
    obtain ⟨u,a,hu,rfl⟩ := one_block6 hx (by omega)
    obtain ⟨v,b,hv,rfl⟩ := one_block6 hy (by omega)
    have hnep : u≠v:= by
      intro he
      subst v
      have hnot := Finset.disjoint_left.mp hc.disjoint_primeFactors
        (show u ∈ (u^(a+1)).primeFactors by rw [Nat.primeFactors_prime_pow (by omega) hu];simp)
      exact hnot (by rw [Nat.primeFactors_prime_pow (by omega) hu];simp)
    rcases lt_or_gt_of_ne hnep with hn|hn
    · exact ⟨u,v,a,b,hu,hv,hn,rfl⟩
    · exact ⟨v,u,b,a,hv,hu,hn,mul_comm _ _⟩

end

section

set_option maxHeartbeats 3200000

def band26 (f:ℕ→Bool) : ℕ→Bool
  | 0 => true
  | n+1 => (f n) && band26 f n

end

section

set_option maxHeartbeats 3200000

theorem band26_sound {f:ℕ→Bool} {n j:ℕ} (hb:band26 f n=true) (hj:j<n) : f j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [band26,Bool.and_eq_true] at hb
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hn
    · exact hb.1
    · exact ih hb.2 hn

end

section

set_option maxHeartbeats 3200000

set_option maxHeartbeats 0

end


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

/-! ### Trace -/
section
set_option maxHeartbeats 3200000

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x:ℕ}
theorem State23.focus29 (v:State23 s u e x)
    (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    (hn:¬∃ k:ℕ,num23 s u e x=2^k) (he:¬Except23 (num23 s u e x))
    {C:ℕ} (_hc:0<C) (hd:2*(s.card+u.card)*(num23 s u e x).divisors.card≤C)
    {r:ℕ} (hr:r∈s ∨ r∈u) :
    (r^(e r+1))^2≤(C*x*(tot22 s)^2)^(2^s.card*6^u.card) := by
  generalize hk:s.card+2*u.card=k
  induction k using Nat.strong_induction_on generalizing s u x with
  | h k ih =>
    by_cases h:s.Nonempty ∨ u.Nonempty
    · rcases v.move ha hn he h hd with ⟨p,hp,hb⟩|⟨p,hp,hb⟩
      · have h1:=v.n_absorb hp
        have hs:0<s.card:=card_pos.mpr ⟨p,hp⟩
        have h2:(s.erase p).card+2*u.card<k:=by rw [card_erase_of_mem hp];omega
        have h3:2*((s.erase p).card+u.card)*(num23 (s.erase p) u e (p^e p*x)).divisors.card≤C:=by
          rw [h1,card_erase_of_mem hp]
          exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega:s.card-1+u.card≤s.card+u.card))).trans hd
        by_cases hx:r=p
        · subst r
          have ht:2≤2^s.card*6^u.card:=
            (show 2≤2^s.card by exact Nat.le_self_pow (by omega) _).trans
              (Nat.le_mul_of_pos_right _ (by positivity))
          exact (Nat.pow_le_pow_left hb 2).trans (Nat.pow_le_pow_right
            ((Nat.pow_pos (v.near.hp p hp).pos).trans_le hb) ht)
        have hr':r∈s.erase p ∨ r∈u:=hr.imp_left (fun hm=>mem_erase.mpr ⟨hx,hm⟩)
        have low:=ih _ h2 (v.absorb hp) (by rw [h1];exact ha) (by rw [h1];exact hn)
          (by rw [h1];exact he) h3 hr' rfl
        have h4:C*(p^e p*x)*(tot22 (s.erase p))^2≤(C*x*(tot22 s)^2)^2:=by
          have h5:=Nat.mul_le_mul_left (C*(p^e p*x)) (Nat.pow_le_pow_left (v.near.tot_drop hp) 2)
          have h6:=(Nat.pow_le_pow_right (v.near.hp p hp).pos (Nat.le_succ (e p))).trans hb
          exact h5.trans (by linarith only [Nat.mul_le_mul_right (C*x*(tot22 s)^2) h6])
        refine low.trans ((Nat.pow_le_pow_left h4 _).trans_eq ?_)
        rw [←pow_mul,←Nat.mul_assoc,card_erase_of_mem hp,←pow_succ' 2,
          show s.card-1+1=s.card by omega]
      · have h1:=v.n_notice hp
        have hu:0<u.card:=card_pos.mpr ⟨p,hp⟩
        have h2:(insert p s).card+2*(u.erase p).card<k:=by
          rw [card_erase_of_mem hp,card_insert_of_notMem (v.fresh hp)];omega
        have h3:2*((insert p s).card+(u.erase p).card)*
            (num23 (insert p s) (u.erase p) e x).divisors.card≤C:=by
          rw [h1,card_erase_of_mem hp,card_insert_of_notMem (v.fresh hp),
            show s.card+1+(u.card-1)=s.card+u.card by omega];exact hd
        have hr':r∈insert p s ∨ r∈u.erase p:=by
          by_cases h0:r=p
          · exact Or.inl (mem_insert.mpr (Or.inl h0))
          exact hr.imp (fun h=>mem_insert.mpr (Or.inr h)) (fun h=>mem_erase.mpr ⟨h0,h⟩)
        have low:=ih _ h2 (v.notice hp) (by rw [h1];exact ha) (by rw [h1];exact hn)
          (by rw [h1];exact he) h3 hr' rfl
        have h4:C*x*(tot22 (insert p s))^2≤(C*x*(tot22 s)^2)^3:=by
          have hh:tot22 (insert p s)=(p-1)*tot22 s:=prod_insert (v.fresh hp)
          rw [hh,mul_pow]
          have h5:=Nat.pow_le_pow_left ((Nat.sub_le p 1).trans hb) 2
          linarith only [Nat.mul_le_mul_right (C*x*(tot22 s)^2) h5]
        refine low.trans ((Nat.pow_le_pow_left h4 _).trans_eq ?_)
        rw [←pow_mul,card_insert_of_notMem (v.fresh hp),pow_succ 2,card_erase_of_mem hp]
        have hh:6^u.card=6^(u.card-1)*6:=by rw [←pow_succ,show u.card-1+1=u.card by omega]
        rw [hh];ring
    · exact (h (hr.imp (fun h=>⟨r,h⟩) (fun h=>⟨r,h⟩))).elim

theorem State23.focuscut29 (v:State23 s u e x)
    (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    (hn:¬∃ k:ℕ,num23 s u e x=2^k) (he:¬Except23 (num23 s u e x))
    {C:ℕ} (hc:0<C) (hd:2*(s.card+u.card)*(num23 s u e x).divisors.card≤C)
    {r:ℕ} (hr:r∈s ∨ r∈u) {N:ℕ} (hN:2^s.card*6^u.card=N*2) :
    r^(e r+1)≤(C*x*(tot22 s)^2)^N := by
  have h1:=v.focus29 ha hn he hc hd hr
  rw [hN,pow_mul] at h1
  by_contra! hl
  exact (Nat.pow_lt_pow_left hl (by decide:2≠0)).not_ge h1

end

/-! ### Base -/
section
set_option maxHeartbeats 3200000

structure Binary29 (k p i q j:ℕ) : Prop where
  hk:0<k
  hi:0< i
  hj:0<j
  hp:p.Prime
  hq:q.Prime
  op:Odd p
  oq:Odd q
  pq:p<q
  hit:Hit18 k (p^i*q^j)

def ex29 (k p i j:ℕ) (r:ℕ):ℕ := if r=2 then k else if r=p then i else j
def c29 (k i j:ℕ) := 6*((k+1)*((i+1)*(j+1)))
def w29 (k p i j:ℕ) := c29 k i j*(p-1)^2

variable {k p i q j:ℕ}

theorem Binary29.p3 (v:Binary29 k p i q j) : 3≤p:=by
  have:=v.hp.two_le;have:=Nat.odd_iff.mp v.op;omega

theorem Binary29.q5 (v:Binary29 k p i q j) : 5≤q:=by
  have:=v.p3;have:=v.pq;have:=Nat.odd_iff.mp v.oq;omega

theorem Binary29.ktop (v:Binary29 k p i q j) : k<2*p :=
  v.hit.pmin v.hp (dvd_mul_of_dvd_left (dvd_pow_self p v.hi.ne') _)

theorem Binary29.copr (v:Binary29 k p i q j) : (p^i).Coprime (q^j) :=
  ((Nat.coprime_primes v.hp v.hq).mpr v.pq.ne).pow i j

theorem Binary29.card (v:Binary29 k p i q j) : (2^k*(p^i*q^j)).primeFactors.card=3:=by
  have h0:=Nat.pow_pos v.hp.pos (n:=i)
  have h1:=Nat.pow_pos v.hq.pos (n:=j)
  rw [Nat.primeFactors_mul (by positivity) v.hit.pos.ne',
    card_union_of_disjoint ((Nat.coprime_two_left.mpr v.hit.odd).pow_left _).disjoint_primeFactors,
    Nat.primeFactors_prime_pow v.hk.ne' Nat.prime_two,Nat.primeFactors_mul h0.ne' h1.ne',
    card_union_of_disjoint v.copr.disjoint_primeFactors,Nat.primeFactors_prime_pow v.hi.ne' v.hp,
    Nat.primeFactors_prime_pow v.hj.ne' v.hq,card_singleton,card_singleton,card_singleton]

theorem Binary29.noexcept (v:Binary29 k p i q j) : ¬Except23 (2^k*(p^i*q^j)):=by
  rintro ⟨r,h⟩
  have:=h.four;have:=v.card;omega

theorem Binary29.cc (v:Binary29 k p i q j) :
    c29 k i j=6*(2^k*(p^i*q^j)).divisors.card:=by
  rw [c29,((Nat.coprime_two_left.mpr v.hit.odd).pow_left _).card_divisors_mul,
    v.copr.card_divisors_mul,Nat.divisors_prime_pow (Nat.prime_two),Nat.divisors_prime_pow v.hp,
    Nat.divisors_prime_pow v.hq]
  simp

theorem Binary29.state (v:Binary29 k p i q j) :
    Nonempty (State23 {2,p} {q} (ex29 k p i j) 1) := by
  have hp:p≠2:=by have:=v.p3;omega
  have hq:q≠2:=by have:=v.q5;omega
  have hq':=v.pq.ne'
  refine ⟨⟨⟨?_,?_,by decide,by simp⟩,⟨?_,?_,by decide,by simp⟩,?_⟩⟩
  · simpa using (And.intro Nat.prime_two v.hp)
  · simp [ex29,hp,v.hk,v.hi]
  · simpa using v.hq
  · simp [ex29,hq,hq',v.hj]
  · simp [hq,hq']

theorem Binary29.number (v:Binary29 k p i q j) :
    num23 {2,p} {q} (ex29 k p i j) 1=2^k*(p^i*q^j) := by
  have hp:p≠2:=by have:=v.p3;omega
  have hq:q≠2:=by have:=v.q5;omega
  have hq':=v.pq.ne'
  simp [num23,size22,ex29,hp,hp.symm,hq,hq',mul_assoc]

end

/-! ### Slope -/
section
set_option maxHeartbeats 3200000

variable {k p i q j:ℕ}

theorem Hit18.line29 {m:ℕ} (v:Hit18 k m) :
    ((k:ℤ)+1)*H m<L m ∧ L m≤((k:ℤ)+2)*H m:=by
  have h:=v.weight
  have h0:D (2^k*m)=0:=sub_eq_zero.mpr v.eq
  rw [ray k v.odd] at h0
  have hp: (k:ℤ)+2≤2^(k+1):=by exact_mod_cast
    (show k+2≤2^(k+1) from Nat.lt_two_pow_self (n:=k+1))
  have hb:=mul_le_mul_of_nonneg_right hp (H_pos v.big).le
  constructor
  · unfold H L at *;linarith only [h]
  apply le_of_mul_le_mul_left _ (show 0<(2:ℤ)^(k+1)-1 by omega)
  linarith only [hb,h0]

theorem Binary29.form (v:Binary29 k p i q j) :
    L (p^i*q^j)=p*H (p^i)*S (q^j)+q*H (q^j)*S (p^i)+p*q*H (p^i)*H (q^j) ∧
    H (p^i*q^j)=H (p^i)*S (q^j)+H (q^j)*S (p^i)+((p:ℤ)+q-1)*H (p^i)*H (q^j) := by
  have hs {d e:ℕ} (hd:d.Prime) : F (d^e)=d*H (d^e)+S (d^e) := by
    have ht:=L_pp hd e;unfold L at ht;linarith only [ht]
  have ht {d e:ℕ} (hd:d.Prime):P (d^e)=((d:ℤ)-1)*H (d^e)+S (d^e):=by
    linarith only [H_coeff hd e]
  rw [L,show H (p^i*q^j)=F (p^i*q^j)-P (p^i*q^j) by rfl,F_mul v.copr,S_mul v.copr,P_mul v.copr,hs v.hp,hs v.hq,ht v.hp,ht v.hq]
  constructor <;> ring

theorem Binary29.ptop (v:Binary29 k p i q j) : p<2*(k+2) := by
  have h:=v.hit.line29.2
  have h1:=H_pos (Nat.one_lt_pow v.hi.ne' v.hp.one_lt)
  have h2:=H_pos (Nat.one_lt_pow v.hj.ne' v.hq.one_lt)
  have hs:=s5_pos (Nat.pow_pos v.hp.pos (n:=i))
  have ht:=s5_pos (Nat.pow_pos v.hq.pos (n:=j))
  have pq:(p:ℤ)<q:=by exact_mod_cast v.pq
  have hp:=v.hp.pos
  have h3:(p:ℤ)*H (p^i*q^j)<2*L (p^i*q^j):=by
    rw [v.form.1,v.form.2]
    have h4:(0:ℤ)<2*q-p:=by omega
    have h5:(0:ℤ)<(q:ℤ)-p+1:=by omega
    linarith only [show (0:ℤ)<p*H (p^i)*S (q^j) by positivity,
      mul_pos h4 (mul_pos h2 hs),
      show 0<((q:ℤ)-p+1)*p*H (p^i)*H (q^j) by positivity]
  have hu:=lt_of_mul_lt_mul_right (show (p:ℤ)*H (p^i*q^j)<2*((k:ℤ)+2)*H (p^i*q^j)
    by linarith only [h,h3]) (H_pos v.hit.big).le
  omega

end

/-! ### Power -/
section
set_option maxHeartbeats 3200000

variable {k p i q j:ℕ}

theorem Binary29.positive (v:Binary29 k p i q j) : 0<c29 k i j:=by
  rw [v.cc]
  have hc:0<(2^k*(p^i*q^j)).divisors.card:=card_pos.mpr
    ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v.hit.full.ne'⟩⟩
  positivity

theorem Binary29.block (v:Binary29 k p i q j) {s u:Finset ℕ} {x:ℕ}
    (z:State23 s u (ex29 k p i j) x) (he:num23 s u (ex29 k p i j) x=2^k*(p^i*q^j))
    (hc:s.card+u.card≤3) {N:ℕ} (hn:2^s.card*6^u.card=N*2) {r:ℕ} (hr:r∈s ∨ r∈u) :
    r^(ex29 k p i j r+1)≤(c29 k i j*x*(tot22 s)^2)^N:=by
  apply z.focuscut29 (by rw [he];exact v.hit.eq) (by rw [he];exact v.hit.notpower)
    (by rw [he];exact v.noexcept) v.positive _ hr hn
  rw [he,v.cc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Binary29.budget (v:Binary29 k p i q j) :
    2^(k+1)≤(w29 k p i j)^12 ∧ p^(i+1)≤(w29 k p i j)^12 ∧ q^(j+1)≤(w29 k p i j)^12:=by
  obtain ⟨z⟩:=v.state
  have hp:p≠2:=by have:=v.p3;omega
  have hq:q≠2:=by have:=v.q5;omega
  have hq':=v.pq.ne'
  have hw {r:ℕ} (hr:r∈({2,p}:Finset ℕ) ∨ r∈({q}:Finset ℕ)):=
    v.block z v.number (by simp [hp.symm]) (N:=12) (by simp [hp.symm]) hr
  have h1:=hw (r:=2) (by simp)
  have h2:=hw (r:=p) (by simp)
  have h3:=hw (r:=q) (by simp)
  simpa [tot22,hp,hp.symm,hq,hq',ex29,w29] using And.intro h1 (And.intro h2 h3)


end

/-! ### Cap -/
section
set_option maxHeartbeats 3200000

set_option exponentiation.threshold 16384
variable {k p i q j:ℕ}

def basic29 (m:ℕ):ℕ := (6*(m*(m*m))*(2*(m+1))^2)^12

theorem Binary29.bound29 (v:Binary29 k p i q j) {m:ℕ} (ly:k+1≤m) (li:i+1≤m) (lj:j+1≤m) :
    (w29 k p i j)^12≤basic29 m:=by
  have hp:p-1≤2*(m+1):=by have:=v.ptop;omega
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left 6
    (Nat.mul_le_mul ly (Nat.mul_le_mul li lj))) (Nat.pow_le_pow_left hp 2)) 12

theorem Binary29.raise (v:Binary29 k p i q j) {m r:ℕ} (h:k<m ∧ i<m ∧ j<m)
    (hn:basic29 m≤2^r) : k<r ∧ i<r ∧ j<r:=by
  have hl:=(v.bound29 h.1 h.2.1 h.2.2).trans hn
  have aux (d e:ℕ) (hd:2≤d) (he:d^(e+1)≤(w29 k p i j)^12) : e<r:=by
    by_contra! hh
    exact (Nat.pow_lt_pow_right (by decide:1<2) (show r<e+1 by omega)).not_ge
      ((Nat.pow_le_pow_left hd (e+1)).trans (he.trans hl))
  exact ⟨aux 2 k le_rfl v.budget.1,aux p i v.hp.two_le v.budget.2.1,
    aux q j v.hq.two_le v.budget.2.2⟩

theorem Binary29.seed (v:Binary29 k p i q j) : k<12500 ∧ i<12500 ∧ j<12500:=by
  have hh:2^k*(p^i*q^j)<2^12500:=
    (three23 v.hit.full v.hit.eq v.hit.notpower v.card.le).trans_lt
      (by decide +kernel:cap23 3<2^12500)
  have hp:=Nat.pow_pos v.hp.pos (n:=i)
  have hq:=Nat.pow_pos v.hq.pos (n:=j)
  have hm:=Nat.le_mul_of_pos_left (p^i*q^j) (by positivity:0<2^k)
  have aux (d e:ℕ) (hd:2≤d) (he:d^e≤2^k*(p^i*q^j)) : e<12500:=by
    by_contra! hh'
    exact hh.not_ge ((Nat.pow_le_pow_right (by decide:0<2) hh').trans
      ((Nat.pow_le_pow_left hd e).trans he))
  exact ⟨aux 2 k le_rfl (Nat.le_mul_of_pos_right _ (Nat.mul_pos hp hq)),
    aux p i v.hp.two_le ((Nat.le_mul_of_pos_right _ hq).trans hm),
    aux q j v.hq.two_le ((Nat.le_mul_of_pos_left _ hp).trans hm)⟩

theorem Binary29.cap (v:Binary29 k p i q j) : k<620 ∧ i<620 ∧ j<620:=by
  have h1:=v.raise v.seed (r:=880) (by decide +kernel)
  have h2:=v.raise h1 (r:=650) (by decide +kernel)
  exact v.raise h2 (by decide +kernel)


end

/-! ### Recover -/
section
set_option maxHeartbeats 3200000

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

theorem recoverNat29 {Q E T:ℕ} (hE:0<E)
    (h1:((Q:ℤ)-1)*E<T) (h2:(T:ℤ)≤Q*E) (hQ:0<Q) :
    Q=(T-1)/E+1:=by
  have h3:(Q-1)*E<T:=by
    exact_mod_cast (show ((Q-1:ℕ):ℤ)*E<T by rw [Nat.cast_sub hQ,Nat.cast_one];exact h1)
  have h4:T≤Q*E:=by exact_mod_cast h2
  have h5:Q-1≤(T-1)/E:=(Nat.le_div_iff_mul_le hE).mpr (by omega)
  have h6:(T-1)/E<Q:=(Nat.div_lt_iff_lt_mul hE).mpr (by omega)
  omega


end

/-! ### Rational -/
section
set_option maxHeartbeats 3200000

variable {k p i q j:ℕ}

theorem pow_min29 (k:ℕ) (h:0<k) : 3*((k:ℤ)+1)≤2*(2^(k+1)-1:ℤ):=by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hz|hz
    · subst k;norm_num
    have hw:=ih hz
    rw [Nat.cast_succ,pow_succ (2:ℤ) (k+1)]
    omega

theorem Binary29.ratio (v:Binary29 k p i q j) :
    3*(p*q)≤(3*(k+1)+2)*(p+q-1):=by
  have hx:=pow_min29 k v.hk
  have h0:D (2^k*(p^i*q^j))=0:=sub_eq_zero.mpr v.hit.eq
  rw [ray k v.hit.odd] at h0
  have hh:=H_pos v.hit.big
  have h1:3*L (p^i*q^j)≤(3*((k:ℤ)+1)+2)*H (p^i*q^j):=by
    apply le_of_mul_le_mul_left _ (show 0<(2:ℤ)^(k+1)-1 by omega)
    linarith only [mul_le_mul_of_nonneg_right hx hh.le,h0]
  have hp:=v.p3;have hq:=v.q5
  have h2:(p:ℤ)*q*H (p^i*q^j)≤((p:ℤ)+q-1)*L (p^i*q^j):=by
    rw [v.form.1,v.form.2]
    have ha:=mul_pos (H_pos (Nat.one_lt_pow v.hi.ne' v.hp.one_lt))
      (s5_pos (Nat.pow_pos v.hq.pos (n:=j)))
    have hb:=mul_pos (H_pos (Nat.one_lt_pow v.hj.ne' v.hq.one_lt))
      (s5_pos (Nat.pow_pos v.hp.pos (n:=i)))
    have hpa:(0:ℤ)<p-1:=by omega
    have hqb:(0:ℤ)<q-1:=by omega
    linarith only [mul_pos hpa (mul_pos (Int.natCast_pos.mpr v.hp.pos) ha),
      mul_pos hqb (mul_pos (Int.natCast_pos.mpr v.hq.pos) hb)]
  have hd:3*((p:ℤ)*q)≤(3*((k:ℤ)+1)+2)*((p:ℤ)+q-1):=by
    apply le_of_mul_le_mul_right _ hh
    linarith only [h2,mul_le_mul_of_nonneg_left h1 (show 0≤(p:ℤ)+q-1 by omega)]
  apply Int.ofNat_le.mp
  push_cast [Nat.cast_sub (by omega:1≤p+q)]
  exact hd

def qmax29 (p y:ℕ):ℕ:=(3*y+2)*(p-1)/(3*(p-y)-2)

theorem Binary29.qlow (v:Binary29 k p i q j) (h:k+1<p):q≤qmax29 p (k+1):=by
  have hh:=v.ratio
  have hp:=v.p3
  unfold qmax29
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have h1:3*(p-(k+1))-2+(3*(k+1)+2)=3*p:=by omega
  have h2:p+q-1=p-1+q:=by omega
  rw [h2] at hh
  linarith only [hh,congrArg (fun t:ℕ=>q*t) h1]


end

/-! ### Phase -/
section
set_option maxHeartbeats 3200000

variable {p q i j k:ℕ}

def Clear29 (p i:ℕ) : Prop := ∃ c m:ℤ, 0<c ∧ Odd m ∧ F (p^i)=c*m ∧
    2*c∣S (p^i) ∧ 2*c∣P (p^i)

theorem clear29 (hp:p.Prime) (ho:Odd p) (hi:Odd i) : Clear29 p i:=by
  obtain ⟨c,m,hc,hm,hf,hs,he⟩:=odd_gain25 hp ho hi
  exact ⟨c,m,hc,hm,hf,hs,by rw [P_pp hp];exact dvd_mul_of_dvd_right he _⟩

theorem no_token29 {z c m:ℤ} (hc:0<c) (hm:Odd m) (hf:z=c*m) (he:2*c∣z) : False:=by
  obtain ⟨t,ht⟩:=he
  have hr:m=2*t:=by
    apply mul_left_cancel₀ hc.ne'
    linarith only [hf,ht]
  rw [Int.odd_iff,hr] at hm;omega

theorem one_clear29 (hp:p.Prime) (ho:Odd p) (hi:Odd i)
    (hq:q.Prime) (oq:Odd q) (hj:Even j)
    (he:F (2^k)*F (p^i)*F (q^j)+S (2^k)*S (p^i)*S (q^j)=2*P (2^k)*P (p^i)*P (q^j)) :
    j%4=2 := by
  obtain ⟨c,m,hc,hm,hf,hs,ht⟩:=clear29 hp ho hi
  by_contra hh
  have h0:4∣j:=by rw [Nat.even_iff] at hj;omega
  obtain ⟨d,hd⟩:=h0
  have h1:Odd (F (q^j)):=by
    rw [Int.odd_iff,show j=2*(2*d) by omega,(F_mod_two hq oq _).1]
    omega
  apply no_token29 (z:=F (2^k)*F (p^i)*F (q^j)) hc (((odd_binary25 k).mul hm).mul h1)
    (by rw [hf];ring)
  rw [show F (2^k)*F (p^i)*F (q^j)=2*P (2^k)*P (p^i)*P (q^j)-
    S (2^k)*S (p^i)*S (q^j) by linarith only [he]]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs _) _)

theorem Binary29.phase (v:Binary29 k p i q j) :
    (i%4=0 ∧ j%4=0) ∨ (i%4=2 ∧ j%2=1) ∨ (i%2=1 ∧ j%4=2):=by
  have h0:=equation19 v.hit.full v.hit.eq
  have h2:=(Nat.coprime_two_left.mpr v.hit.odd).pow_left k
  rw [P_mul h2,F_mul h2,S_mul h2,P_mul v.copr,F_mul v.copr,S_mul v.copr] at h0
  have h1:F (2^k)*F (p^i)*F (q^j)+S (2^k)*S (p^i)*S (q^j)=2*P (2^k)*P (p^i)*P (q^j):=by
    linarith only [h0]
  rcases Nat.even_or_odd i with hi|hi <;> rcases Nat.even_or_odd j with hj|hj
  · have ha:Odd (S (p^i)):=by
      obtain ⟨t,ht⟩:=hi;rw [show i=2*t by omega];exact S_even_power v.hp v.op t
    have hb:Odd (S (q^j)):=by
      obtain ⟨t,ht⟩:=hj;rw [show j=2*t by omega];exact S_even_power v.hq v.oq t
    have hs:¬(2:ℤ)∣S (p^i*q^j):=by
      rw [S_mul v.copr];have:=Int.odd_iff.mp (ha.mul hb);omega
    have hf:=v.hit.twin hs
    rw [F_mul v.copr] at hf
    have hp:=fourth_local18 v.hp v.op (by rw [Int.odd_iff] at ha;omega)
      (fun h=>hf (dvd_mul_of_dvd_left h _))
    have hq:=fourth_local18 v.hq v.oq (by rw [Int.odd_iff] at hb;omega)
      (fun h=>hf (dvd_mul_of_dvd_right h _))
    exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨one_clear29 (k:=k) v.hq v.oq hj v.hp v.op hi
      (by linarith only [h1]),Nat.odd_iff.mp hj⟩)
  · exact Or.inr (Or.inr ⟨Nat.odd_iff.mp hi,one_clear29 v.hp v.op hi v.hq v.oq hj h1⟩)
  · obtain ⟨c,m,hc,hm,hf,⟨u,hu⟩,⟨r,hr⟩⟩:=clear29 v.hp v.op hi
    obtain ⟨d,n,hd,hn,hg,⟨w,hw⟩,⟨s,hs⟩⟩:=clear29 v.hq v.oq hj
    exfalso
    apply no_token29 (z:=F (2^k)*F (p^i)*F (q^j)) (mul_pos hc hd)
      (((odd_binary25 k).mul hm).mul hn) (by rw [hf,hg];ring)
    refine ⟨4*P (2^k)*r*s-2*S (2^k)*u*w,?_⟩
    rw [hu,hw,hr,hs] at h1
    linarith only [h1]


end

/-! ### Guide -/
section
set_option maxHeartbeats 3200000

variable {k p i q j:ℕ}

theorem Binary29.guide (v:Binary29 k p i q j) {s u:Finset ℕ} {x:ℕ}
    (z:State23 s u (ex29 k p i j) x) (he:num23 s u (ex29 k p i j) x=2^k*(p^i*q^j))
    (hc:s.card+u.card≤3) (hn:s.Nonempty) :
    (∃ r∈s,r^(ex29 k p i j r+1)≤c29 k i j*x*(tot22 s)^2) ∨
    (∃ r∈u,r≤c29 k i j*x*(tot22 s)^2) := by
  apply z.move (by rw [he];exact v.hit.eq) (by rw [he];exact v.hit.notpower)
    (by rw [he];exact v.noexcept) (Or.inl hn)
  rw [he,v.cc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Binary29.start (v:Binary29 k p i q j) :
    2^(k+1)≤w29 k p i j ∨ p^(i+1)≤w29 k p i j ∨ q≤w29 k p i j:=by
  obtain ⟨z⟩:=v.state
  have hp:p≠2:=by have:=v.p3;omega
  have h:=v.guide z v.number (by simp [hp.symm]) (by simp)
  simpa [tot22,hp,hp.symm,ex29,w29,or_assoc] using h

theorem Binary29.fullState (v:Binary29 k p i q j) :
    Nonempty (State23 {q,2,p} ∅ (ex29 k p i j) 1) ∧
    num23 {q,2,p} ∅ (ex29 k p i j) 1=2^k*(p^i*q^j) := by
  obtain ⟨z⟩:=v.state
  have hu:=z.notice (p:=q) (by simp)
  have hn:=z.n_notice (p:=q) (by simp)
  rw [erase_singleton] at hu hn
  exact ⟨⟨hu⟩,hn.trans v.number⟩

def wide29 (k p i q j:ℕ) := w29 k p i j*(q-1)^2

def Box29 (X Y Z V:ℕ):Prop := X≤V^4 ∧ Y≤V^4 ∧ Z≤V^4 ∧ (X≤V ∨ Y≤V ∨ Z≤V)

theorem Binary29.fullBox (v:Binary29 k p i q j) :
    Box29 (2^(k+1)) (p^(i+1)) (q^(j+1)) (wide29 k p i q j):=by
  obtain ⟨⟨z⟩,he⟩:=v.fullState
  have hp:p≠2:=by have:=v.p3;omega
  have hq:q≠2:=by have:=v.q5;omega
  have hq':=v.pq.ne'
  have hc:({q,2,p}:Finset ℕ).card=3:=by simp [hp.symm,hq,hq']
  have hw {r:ℕ} (hr:r∈({q,2,p}:Finset ℕ) ∨ r∈(∅:Finset ℕ)):=
    v.block z he (by simp [hc]) (N:=4) (by simp [hc]) hr
  have h1:=hw (r:=2) (by simp)
  have h2:=hw (r:=p) (by simp)
  have h3:=hw (r:=q) (by simp)
  have hd:=v.guide z he (by simp [hc]) (by simp)
  have ht:c29 k i j*1*(tot22 {q,2,p})^2=wide29 k p i q j:=by
    simp [tot22,hp.symm,hq,hq',wide29,w29];ring
  rw [ht] at h1 h2 h3
  simp only [ht] at hd
  simpa [Box29,ex29,hp,hq,hq',or_assoc,or_comm,or_left_comm] using
    And.intro h1 (And.intro h2 (And.intro h3 hd))

theorem Box29.grow {X Y Z V W:ℕ} (v:Box29 X Y Z V) (h:V≤W):Box29 X Y Z W:=by
  have hu:=Nat.pow_le_pow_left h 4
  exact ⟨v.1.trans hu,v.2.1.trans hu,v.2.2.1.trans hu,
    v.2.2.2.imp (fun l=>l.trans h) (fun f=>f.imp (fun l=>l.trans h) (fun l=>l.trans h))⟩

def scale29 (p y w:ℕ):ℕ := if y<p then w*(qmax29 p y)^2 else w^3

theorem Binary29.box (v:Binary29 k p i q j) :
    Box29 (2^(k+1)) (p^(i+1)) (q^(j+1)) (scale29 p (k+1) (w29 k p i j)):=by
  unfold scale29
  split
  next h =>
    exact v.fullBox.grow (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      ((Nat.sub_le q 1).trans (v.qlow h)) 2))
  next _ =>
    by_cases h:q≤w29 k p i j
    · apply v.fullBox.grow
      rw [show 3=2+1 by decide,pow_succ',wide29]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.sub_le q 1).trans h) 2)
    have hw:=v.start
    have ww:w29 k p i j≤(w29 k p i j)^3:=Nat.le_self_pow (by decide) _
    unfold Box29
    rw [←pow_mul]
    exact ⟨v.budget.1,v.budget.2.1,v.budget.2.2,by omega⟩


end

/-! ### Spread -/
section
set_option maxHeartbeats 3200000

variable {k p i q j:ℕ}

theorem Binary29.digit (v:Binary29 k p i q j) :
    ((p:ℤ)-1)*p*H (p^i)=((i:ℤ)*(p-1)-1)*S (p^i)+(i+1:ℤ) := by
  have h1:=S_geom v.hp i
  rw [pow_succ] at h1
  have h2:=L_pp v.hp i
  unfold L H at *
  rw [P_pp v.hp] at h2 ⊢
  linarith only [congrArg (fun z:ℤ=>(i+1:ℤ)*z) h1,h2,
    congrArg (fun z:ℤ=>(p:ℤ)*z) h2]

theorem Binary29.spread (v:Binary29 k p i q j) : (k+1-p)*i≤p:=by
  by_cases hw:k+1≤p
  · rw [Nat.sub_eq_zero_of_le hw,zero_mul];omega
  let s:=k+1-p
  have hs:(s:ℤ)=k+1-(p:ℤ):=by unfold s;omega
  have he:=v.hit.weight
  have hc:=H_coeff v.hp i
  have hh:H (p^i*q^j)=H (p^i)*P (q^j)+F (p^i)*H (q^j):=by
    unfold H;rw [F_mul v.copr,P_mul v.copr];ring
  rw [hh,P_mul v.copr] at he
  have h1:0<F (p^i)*H (q^j):=mul_pos (f5_pos (Nat.pow_pos v.hp.pos))
    (H_pos (Nat.one_lt_pow v.hj.ne' v.hq.one_lt))
  have h2:(s:ℤ)*H (p^i)<S (p^i):=by
    apply lt_of_mul_lt_mul_right _ (P_pp_pos v.hq j).le
    rw [hs]
    linarith only [he,mul_nonneg (Int.natCast_nonneg k) h1.le,s5_pos v.hit.pos,
      congrArg (fun t:ℤ=>t*P (q^j)) hc]
  have hl:=v.p3
  have h3:=mul_lt_mul_of_pos_left h2 (show 0<((p:ℤ)-1)*p by
    exact mul_pos (by omega) (by omega))
  have h4:=congrArg (fun z:ℤ=>(s:ℤ)*z) v.digit
  have h5:(s:ℤ)*((i:ℤ)*(p-1)-1)<((p:ℤ)-1)*p:=by
    apply lt_of_mul_lt_mul_right _ (s5_pos (Nat.pow_pos v.hp.pos (n:=i))).le
    linarith only [h3,h4,show 0≤(s:ℤ)*((i:ℤ)+1) by positivity]
  have hk:=v.ktop
  by_cases ho:i=1
  · rw [ho,mul_one];omega
  have h6:(s:ℤ)<p-1:=by
    by_contra! h
    have ha:(p:ℤ)≤ i*((p:ℤ)-1)-1:=by
      linarith only [mul_le_mul_of_nonneg_right (show (2:ℤ)≤ i by have:=v.hi;omega)
        (show 0≤(p:ℤ)-1 by omega),show (3:ℤ)≤p by omega]
    exact h5.not_ge (mul_le_mul h ha (by omega) (by omega))
  by_contra! h
  change p<s*i at h
  have h7:(p:ℤ)+1≤s*(i:ℤ):=by exact_mod_cast h
  linarith only [h5,h6,mul_le_mul_of_nonneg_right h7 (show 0≤(p:ℤ)-1 by omega)]


end

/-! ### Third -/
section
set_option maxHeartbeats 3200000

theorem third29 {h q X j:ℕ} (_hp:0<h) (hq:0<q)
    (h1:X≤h ∨ q≤h) (h2:X≤h*(q-1)^2 ∨ q^(j+1)≤h*(q-1)^2)
    (h3:X≤h*q^j) : X≤h^3 := by
  rcases h1 with h1|h1
  · exact h1.trans (Nat.le_self_pow (by decide) _)
  have ha:=Nat.mul_le_mul_left h (Nat.pow_le_pow_left (Nat.sub_le q 1) 2)
  have hb:=Nat.mul_le_mul_left h (Nat.pow_le_pow_left h1 2)
  rcases h2 with h2|h2
  · rw [pow_succ'];exact h2.trans (ha.trans hb)
  have h4:q^j≤h*q:=by
    apply Nat.le_of_mul_le_mul_right _ hq
    rw [←pow_succ,mul_assoc,←sq]
    exact h2.trans ha
  rw [pow_succ',sq]
  exact h3.trans (Nat.mul_le_mul_left h (h4.trans (Nat.mul_le_mul_left h h1)))

theorem Binary29.third {k p i q j:ℕ} (v:Binary29 k p i q j) :
    2^(k+1)≤(c29 k i j*p^i)^3 := by
  have hp:p≠2:=by have:=v.p3;omega
  have hq:q≠2:=by have:=v.q5;omega
  have hq':=v.pq.ne'
  obtain ⟨z⟩:=v.state
  have z1:=z.absorb (p:=p) (by simp)
  have e1:=(z.n_absorb (p:=p) (by simp)).trans v.number
  have he:({2,p}:Finset ℕ).erase p={2}:=by
    ext r;simp;constructor
    · intro h;exact h.2.resolve_right h.1
    · rintro rfl;exact ⟨hp.symm,Or.inl rfl⟩
  simp [ex29,hp,he] at z1 e1
  have z2:=z1.notice (p:=q) (by simp)
  have e2:=(z1.n_notice (p:=q) (by simp)).trans e1
  rw [erase_singleton] at z2 e2
  have z3:=z2.absorb (p:=q) (by simp)
  have e3:=(z2.n_absorb (p:=q) (by simp)).trans e2
  simp [ex29,hq,hq'] at z3 e3
  refine third29 (j:=j) (Nat.mul_pos v.positive (Nat.pow_pos v.hp.pos)) v.hq.pos ?_ ?_ ?_
  · have h:=v.guide z1 e1 (by simp) (by simp)
    simpa [tot22,ex29] using h
  · have h:=v.guide z2 e2 (by simp [hq]) (by simp)
    simpa [tot22,ex29,hq,hq',or_comm] using h
  · have h:=v.guide z3 e3 (by simp) (by simp)
    simpa [tot22,ex29,mul_assoc,mul_comm,mul_left_comm] using h


end

/-! ### Check -/
section
set_option maxHeartbeats 3200000

def f29 (p i:ℕ):ℕ := (p^(i+1)*((p-1)*(i+1)-1)+1)/(p-1)^2
def s29 (p i:ℕ):ℕ := (p^(i+1)-1)/(p-1)

def A29 (p y i:ℕ):ℕ := ((y-1)*2^y+1)*f29 p i
def B29 (p y i:ℕ):ℕ := (2^y-1)*s29 p i
def T29 (p y i:ℕ):ℕ := y*2^y*(p^i*(i+1))

def root29 (A B E j:ℕ):ℕ := (j*A+B-1)/E+1

def reject29 (p A B T j q:ℕ):Bool :=
  Nat.ble q p || (Nat.beq (Nat.mod (A+B) q) 0).not ||
  (Nat.beq (A*f29 q j+B*s29 q j) (T*(q^j*(j+1)))).not

def leaf29 (p A B T j:ℕ):Bool :=
  let E := (j+1)*(T-A)-B
  Nat.beq E 0 || reject29 p A B T j (root29 A B E j)

def fit29 (p n:ℕ) : ℕ→ℕ→ℕ
  | 0,b => b
  | k+1,b => let t:=b+2^k; if Nat.ble (p^t) n then fit29 p n k t else fit29 p n k b

def log29 (p n:ℕ):ℕ :=
  let h:=fit29 p n 10 0
  if Nat.ble (p^(h+1)) n then Nat.div (Nat.log2 n) (Nat.log2 p) else h

def tail29 (p A B T i h:ℕ):Bool :=
  if Nat.beq (Nat.mod i 2) 1 then band26 (fun d=>leaf29 p A B T (4*d+2)) ((h+1)/4)
  else if Nat.beq (Nat.mod i 4) 2 then band26 (fun d=>leaf29 p A B T (2*d+1)) (h/2)
  else band26 (fun d=>leaf29 p A B T (4*d+4)) ((h-1)/4)

def width29 (p y m:ℕ):ℕ := scale29 p y (6*(y*(m*m))*(p-1)^2)
def shrink29 (p y m:ℕ):ℕ := log29 p ((width29 p y m)^4)
def reach29 (p y:ℕ):ℕ := shrink29 p y (shrink29 p y 620)
def first29 (p y m:ℕ):ℕ :=
  if Nat.ble y p then m-1 else min (m-1) (p/(y-p))

def row29 (p y m V i:ℕ):Bool :=
  let X:=2^y
  let R:=p^i
  let h:=if Nat.ble X V || Nat.ble (R*p) V then m else log29 p V
  (Nat.ble X ((6*(y*((i+1)*m))*R)^3)).not ||
    tail29 p (A29 p y i) (B29 p y i) (T29 p y i) i h

def plane29 (p y:ℕ):Bool :=
  let m:=reach29 p y
  let V:=width29 p y m
  (Nat.ble (2^y) (V^4)).not ||
    band26 (fun r=>row29 p y m V (r+1)) (first29 p y m)

def sieve29 (p:ℕ):Bool :=
  band26 (fun s=>(Nat.beq (Nat.mod p (s+2)) 0).not) (min (p-2) 34)

def stripe29 (p:ℕ):Bool :=
  let beg:=max 2 (p/2)
  let fin:=min 620 (2*p)
  (sieve29 p).not || band26 (fun b=>plane29 p (beg+b)) (fin+1-beg)

def area29 (s count:ℕ):Bool :=
  band26 (fun t=>stripe29 (2*(s+t)+3)) count


end

/-! ### Part0 -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 20000000

theorem cert29_0 : area29 0 11=true:=by decide +kernel

end

/-! ### Part11 -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 20000000

theorem cert29_11 : area29 11 12=true:=by decide +kernel

end

/-! ### Part23 -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 20000000

theorem cert29_23 : area29 23 13=true:=by decide +kernel

end

/-! ### Part36 -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 20000000

theorem cert29_36 : area29 36 15=true:=by decide +kernel

end

/-! ### Part51 -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 20000000

theorem cert29_51 : area29 51 17=true:=by decide +kernel

end

/-! ### Part68 -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 20000000

theorem cert29_68 : area29 68 15=true:=by decide +kernel

end

/-! ### Part83 -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 20000000

theorem cert29_83 : area29 83 13=true:=by decide +kernel

end

/-! ### Part96 -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 20000000

theorem cert29_96 : area29 96 17=true:=by decide +kernel

end

/-! ### Part113 -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 20000000

theorem cert29_113 : area29 113 12=true:=by decide +kernel

end

/-! ### Part125 -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 20000000

theorem cert29_125 : area29 125 15=true:=by decide +kernel

end

/-! ### Part140 -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 20000000

theorem cert29_140 : area29 140 28=true:=by decide +kernel

end

/-! ### Part168 -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 20000000

theorem cert29_168 : area29 168 32=true:=by decide +kernel

end

/-! ### Part200 -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 20000000

theorem cert29_200 : area29 200 121=true:=by decide +kernel

end

/-! ### Part321 -/
section
set_option maxHeartbeats 3200000

set_option maxHeartbeats 20000000

theorem cert29_321 : area29 321 299=true:=by decide +kernel

end

/-! ### Numeric -/
section
set_option maxHeartbeats 3200000

variable {p q i j k:ℕ}

theorem Binary29.num (v:Binary29 k p i q j) :
    (A29 p (k+1) i:ℤ)=F (2^k*p^i) ∧
    (B29 p (k+1) i:ℤ)=S (2^k*p^i) ∧
    (T29 p (k+1) i:ℤ)=2*P (2^k*p^i) := by
  have hc:=(Nat.coprime_two_left.mpr (v.op.pow (n:=i))).pow_left k
  have hf:(f29 p i:ℤ)=F (p^i):=cf28 v.hp i
  have hs:(s29 p i:ℤ)=S (p^i):=cs28 v.hp i
  have hw:1≤(2:ℕ)^(k+1):=Nat.pow_pos (by decide)
  rw [F_mul hc,S_mul hc,P_mul hc,F_two,S_two,P_pp Nat.prime_two,P_pp v.hp]
  unfold A29 B29 T29
  rw [Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,hf,hs,Nat.cast_sub hw]
  push_cast
  rw [pow_succ (2:ℤ) k]
  exact ⟨by ring,by ring,by ring⟩

theorem Binary29.rest (v:Binary29 k p i q j) :
    (2^k*p^i).Coprime (q^j) ∧
    a (2^k*p^i*q^j)=(σ 1 (2^k*p^i*q^j):ℤ) :=
  ⟨((Nat.coprime_two_left.mpr (v.oq.pow (n:=j))).pow_left k).mul_left v.copr,
    by rw [Nat.mul_assoc];exact v.hit.eq⟩

theorem Binary29.final (v:Binary29 k p i q j) :
    reject29 p (A29 p (k+1) i) (B29 p (k+1) i) (T29 p (k+1) i) j q=false:=by
  let x:=2^k*p^i
  have hx:0<x:=Nat.mul_pos (by positivity) (Nat.pow_pos v.hp.pos)
  have hc:=v.rest.1
  have ha:=v.rest.2
  have h0:=equation19 (Nat.mul_pos hx (Nat.pow_pos v.hq.pos (n:=j))) ha
  rw [P_mul hc,F_mul hc,S_mul hc] at h0
  have h1:A29 p (k+1) i*f29 q j+B29 p (k+1) i*s29 q j=T29 p (k+1) i*(q^j*(j+1)):=by
    apply Int.ofNat_inj.mp
    have hf:(f29 q j:ℤ)=F (q^j):=cf28 v.hq j
    have hs:(s29 q j:ℤ)=S (q^j):=cs28 v.hq j
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,hf,hs,
      v.num.1,v.num.2.1,v.num.2.2]
    rw [P_pp v.hq] at h0
    linarith only [h0]
  have hc':q.Coprime x:=(Nat.Coprime.coprime_dvd_left (dvd_pow_self q v.hj.ne') hc.symm)
  have h2:Split17 (x*q^j) q j x:=⟨v.hq,hx,hc',Nat.mul_comm _ _⟩
  have h3:=(dvd_pow_self (q:ℤ) v.hj.ne').trans (obstruction20 h2 v.hj ha)
  have h4:q∣A29 p (k+1) i+B29 p (k+1) i:=by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_add,v.num.1,v.num.2.1]
    have h5:=(dvd_add h3 (dvd_mul_right (q:ℤ) (S x)))
    rw [show F (2^k*p^i)+S (2^k*p^i)=F x-((q:ℤ)-1)*S x+(q:ℤ)*S x by unfold x;ring]
    exact h5
  have h5:Nat.ble q p=false:=by
    cases h:Nat.ble q p with
    | true => exact (v.pq.not_ge (Nat.le_of_ble_eq_true h)).elim
    | false => rfl
  have h6:Nat.mod (A29 p (k+1) i+B29 p (k+1) i) q=0:=Nat.mod_eq_zero_of_dvd h4
  rw [reject29,h5,Nat.beq_eq.mpr h6,Nat.beq_eq.mpr h1]
  rfl


end

/-! ### Range -/
section
set_option maxHeartbeats 3200000

variable {k p i q j:ℕ}

theorem log29_high {p a w:ℕ} (hp:2≤p) (h:p^a≤w) : a≤log29 p w:=by
  have hp' : 0<p:=by omega
  have h0:1≤Nat.log2 p:=(Nat.le_log2 hp'.ne').mpr hp
  have hw:0<w:=(Nat.pow_pos hp').trans_le h
  have hu:2^(Nat.log2 p)≤p:=(Nat.le_log2 hp'.ne').mp le_rfl
  unfold log29
  dsimp only
  split
  · apply (Nat.le_div_iff_mul_le h0).mpr
    rw [Nat.mul_comm]
    apply (Nat.le_log2 hw.ne').mpr
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hu a).trans h
  next h' =>
    by_contra! hx
    exact h' (Nat.ble_eq.mpr ((Nat.pow_le_pow_right hp' hx).trans h))

theorem Binary29.flex (v:Binary29 k p i q j) {m:ℕ} (hi:i+1≤m) (hj:j+1≤m) :
    Box29 (2^(k+1)) (p^(i+1)) (q^(j+1)) (width29 p (k+1) m):=by
  have hw:w29 k p i j≤6*((k+1)*(m*m))*(p-1)^2:=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul hi hj)))
  apply v.box.grow
  unfold width29 scale29
  split
  · exact Nat.mul_le_mul_right _ hw
  · exact Nat.pow_le_pow_left hw _

theorem Binary29.shrink (v:Binary29 k p i q j) {m:ℕ} (hi:i+1≤m) (hj:j+1≤m) :
    i+1≤shrink29 p (k+1) m ∧ j+1≤shrink29 p (k+1) m:=by
  have hw:=v.flex hi hj
  exact ⟨log29_high v.hp.two_le hw.2.1,log29_high v.hp.two_le
    ((Nat.pow_le_pow_left v.pq.le (j+1)).trans hw.2.2.1)⟩

theorem Binary29.reach (v:Binary29 k p i q j) :
    i+1≤reach29 p (k+1) ∧ j+1≤reach29 p (k+1):=by
  have hw:=v.shrink v.cap.2.1 v.cap.2.2
  exact v.shrink hw.1 hw.2

theorem Binary29.first (v:Binary29 k p i q j) {m:ℕ} (hi:i+1≤m) :
    i≤first29 p (k+1) m := by
  unfold first29
  by_cases h:k+1≤p
  · rw [if_pos (Nat.ble_eq.mpr h)]
    omega
  rw [if_neg (fun hh=>h (Nat.le_of_ble_eq_true hh))]
  apply le_min (by omega)
  exact (Nat.le_div_iff_mul_le (by omega)).mpr ((Nat.mul_comm i _).trans_le v.spread)

theorem Binary29.beg (v:Binary29 k p i q j) :
    max 2 (p/2)≤k+1 ∧ k+1≤min 620 (2*p) ∧ ∃ t:ℕ,t<620 ∧ p=2*t+3:=by
  have hk:=v.hk;have hh:=v.cap.1;have ht:=v.ktop;have hz:=v.ptop
  have hu:=v.p3;have hw:=Nat.odd_iff.mp v.op
  have h1:p≤1241:=by omega
  exact ⟨by omega,by omega,(p-3)/2,by omega,by omega⟩


end

/-! ### Tail -/
section
set_option maxHeartbeats 3200000

variable {k p i q j A B T h:ℕ}

theorem Binary29.tail (v:Binary29 k p i q j) (hj:j+1≤h) (hc:tail29 p A B T i h=true) :
    leaf29 p A B T j=true := by
  have hj':=v.hj
  have hv:=v.phase
  unfold tail29 at hc
  split at hc
  next hi =>
    have hi':i%2=1:=Nat.beq_eq.mp hi
    have h1:=band26_sound hc (show (j-2)/4<(h+1)/4 by omega)
    rw [show 4*((j-2)/4)+2=j by omega] at h1
    exact h1
  next hi =>
    have hi':i%2≠1:=fun he=>hi (Nat.beq_eq.mpr he)
    split at hc
    next ht =>
      have ht':i%4=2:=Nat.beq_eq.mp ht
      have h1:=band26_sound hc (show (j-1)/2<h/2 by omega)
      rw [show 2*((j-1)/2)+1=j by omega] at h1
      exact h1
    next ht =>
      have ht':i%4≠2:=fun he=>ht (Nat.beq_eq.mpr he)
      have h1:=band26_sound hc (show (j-4)/4<(h-1)/4 by omega)
      rw [show 4*((j-4)/4)+4=j by omega] at h1
      exact h1

theorem band26_all {f:ℕ→Bool} {r:ℕ} (h:∀ i<r,f i=true) : band26 f r=true:=by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [band26,Bool.and_eq_true]
    exact ⟨h r (by omega), ih (fun i hi=>h i (by omega))⟩

theorem sieve29_ok (hp:p.Prime) : sieve29 p=true:=by
  apply band26_all
  intro i hi
  have hn:¬(Nat.mod p (i+2))=0:=by
    intro h
    have hs:=Nat.dvd_prime hp |>.mp (Nat.dvd_of_mod_eq_zero h)
    omega
  rw [show Nat.beq (Nat.mod p (i+2)) 0=false by
    cases h:Nat.beq (Nat.mod p (i+2)) 0 with
    | false=>rfl
    | true=>exact (hn (Nat.beq_eq.mp h)).elim]
  rfl


end

/-! ### Leaf -/
section
set_option maxHeartbeats 3200000

variable {k p i q j:ℕ}

theorem Binary29.root (v:Binary29 k p i q j) {A B T:ℕ}
    (ha:(A:ℤ)=F (2^k*p^i)) (hb:(B:ℤ)=S (2^k*p^i)) (ht:(T:ℤ)=2*P (2^k*p^i)) :
    0<(j+1)*(T-A)-B ∧ q=root29 A B ((j+1)*(T-A)-B) j := by
  have hx:0<2^k*p^i:=Nat.mul_pos (by positivity) (Nat.pow_pos v.hp.pos)
  obtain ⟨h1,h2,h3⟩:=recover29 hx v.hq v.hj v.rest.1 v.rest.2
  let E:=gap23 (2^k*p^i) (j+1)
  have h4:E=((j:ℤ)+1)*((T:ℤ)-A)-B:=by
    rw [ha,hb,ht];unfold E gap23;push_cast;ring
  have h5:0<((j:ℤ)+1)*((T:ℤ)-A):=by
    change 0<E at h1
    linarith only [h4,h1,Int.natCast_nonneg B]
  have h6:A≤T:=by
    have:=pos_of_mul_pos_right h5 (by positivity)
    omega
  have h7:(( (j+1)*(T-A):ℕ ):ℤ)=((j:ℤ)+1)*((T:ℤ)-A):=by
    rw [Nat.cast_mul,Nat.cast_sub h6,Nat.cast_add,Nat.cast_one]
  have h8:B<(j+1)*(T-A):=by
    apply Int.ofNat_lt.mp;rw [h7]
    change 0<E at h1
    linarith only [h1,h4]
  have h9:(((j+1)*(T-A)-B:ℕ):ℤ)=E:=by rw [Nat.cast_sub h8.le,h7,h4]
  refine ⟨Nat.sub_pos_of_lt h8,?_⟩
  unfold root29
  apply recoverNat29 (Nat.sub_pos_of_lt h8) _ _ v.hq.pos
  · rw [h9,Nat.cast_add,Nat.cast_mul,ha,hb]
    exact h2
  · rw [h9,Nat.cast_add,Nat.cast_mul,ha,hb]
    exact h3

theorem Binary29.leaf (v:Binary29 k p i q j) :
    leaf29 p (A29 p (k+1) i) (B29 p (k+1) i) (T29 p (k+1) i) j=false := by
  obtain ⟨hu,hr⟩:=v.root v.num.1 v.num.2.1 v.num.2.2
  unfold leaf29
  dsimp only
  rw [←hr,v.final,noBeq28 hu.ne']
  rfl


end

/-! ### Visit -/
section
set_option maxHeartbeats 3200000

variable {k p i q j:ℕ}

theorem Binary29.row (v:Binary29 k p i q j) {m:ℕ} (hi:i+1≤m) (hj:j+1≤m)
    (hc:row29 p (k+1) m (width29 p (k+1) m) i=true) : False:=by
  have hz:=v.flex hi hj
  have hu:2^(k+1)≤(6*((k+1)*((i+1)*m))*p^i)^3:=
    v.third.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hj)))) 3)
  unfold row29 at hc
  dsimp only at hc
  rw [Nat.ble_eq.mpr hu] at hc
  simp only [Bool.not_true,Bool.false_or] at hc
  have ht:j+1≤(if Nat.ble (2^(k+1)) (width29 p (k+1) m) ||
      Nat.ble (p^i*p) (width29 p (k+1) m) then m else log29 p (width29 p (k+1) m)):=by
    split
    · exact hj
    next hd =>
      have hb:=hz.2.2.2
      rw [Bool.or_eq_true] at hd
      rcases hb with h|h|h
      · exact (hd (Or.inl (Nat.ble_eq.mpr h))).elim
      · exact (hd (Or.inr (Nat.ble_eq.mpr (by rw [←pow_succ];exact h)))).elim
      · exact log29_high v.hp.two_le ((Nat.pow_le_pow_left v.pq.le _).trans h)
  have hh:=v.tail ht hc
  rw [v.leaf] at hh
  contradiction

theorem Binary29.plane (v:Binary29 k p i q j)
    (hc:plane29 p (k+1)=true) : False:=by
  obtain ⟨hi,hj⟩:=v.reach
  have h:=(v.flex hi hj).1
  unfold plane29 at hc
  dsimp only at hc
  rw [Nat.ble_eq.mpr h] at hc
  simp only [Bool.not_true,Bool.false_or] at hc
  have hh:=band26_sound hc (show i-1<first29 p (k+1) (reach29 p (k+1)) by
    have:=v.first hi;have:=v.hi;omega)
  rw [show i-1+1=i by have:=v.hi;omega] at hh
  exact v.row hi hj hh

theorem Binary29.stripe (v:Binary29 k p i q j)
    (hc:stripe29 p=true) : False:=by
  obtain ⟨hu,hv,_⟩:=v.beg
  unfold stripe29 at hc
  dsimp only at hc
  rw [sieve29_ok v.hp] at hc
  simp only [Bool.not_true,Bool.false_or] at hc
  have hh:=band26_sound hc (show k+1-max 2 (p/2)<min 620 (2*p)+1-max 2 (p/2) by omega)
  rw [Nat.add_sub_of_le hu] at hh
  exact v.plane hh


end

/-! ### Coverage -/
section
set_option maxHeartbeats 3200000

theorem area_sound29 {s count t:ℕ} (hc:area29 s count=true)
    (hu:s≤t) (hl:t<s+count) : stripe29 (2*t+3)=true := by
  unfold area29 at hc
  have hv:=band26_sound hc (show t-s<count by omega)
  rw [Nat.add_sub_of_le hu] at hv
  exact hv

theorem Binary29.uncovered {k p i q j:ℕ} (v:Binary29 k p i q j)
    (hc:∀ t:ℕ,t<620→stripe29 (2*t+3)=true) : False:=by
  obtain ⟨t,ht,he⟩:=v.beg.2.2
  exact v.stripe (by rw [he];exact hc t ht)

theorem three_cases29 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ))
    (hn:¬∃ j:ℕ,n=2^j) (hs:n.primeFactors.card≤3) :
    ∃ k p i q j:ℕ, Binary29 k p i q j:=by
  obtain ⟨k,m,ho,he⟩:=Nat.exists_eq_two_pow_mul_odd h.ne'
  have hm0:0<m:=by rw [Nat.odd_iff] at ho;omega
  have hm:1<m:=by
    by_contra! hh
    exact hn ⟨k,by rw [he,show m=1 by omega,mul_one]⟩
  have hk:0<k:=by
    by_contra! hh
    have h0:n=m:=by rw [he,show k=0 by omega,pow_zero,one_mul]
    subst m
    exact hn ((conjecture_odd_three28 n h ho hs).mp ha)
  have hh:n.primeFactors.card=3:=le_antisymm hs (three_blocks6 h hn ha)
  rw [he,Nat.primeFactors_mul (by positivity) hm0.ne',
    card_union_of_disjoint ((Nat.coprime_two_left.mpr ho).pow_left _).disjoint_primeFactors,
    Nat.primeFactors_prime_pow hk.ne' Nat.prime_two,card_singleton] at hh
  obtain ⟨p,q,i,j,hp,hq,hpq,hx⟩:=two_prime_parts25 (m:=m) (by omega)
  rw [hx] at ho hm he
  have op:=ho.of_dvd_nat (dvd_mul_of_dvd_left (dvd_pow_self p (by omega:i+1≠0)) _)
  have oq:=ho.of_dvd_nat (dvd_mul_of_dvd_right (dvd_pow_self q (by omega:j+1≠0)) _)
  rw [he] at ha
  exact ⟨k,p,i+1,q,j+1,hk,Nat.succ_pos i,Nat.succ_pos j,hp,hq,op,oq,hpq,ho,hm,ha⟩


end

/-! ### Main -/
section
set_option maxHeartbeats 3200000

theorem complete29 (t:ℕ) (ht:t<620) : stripe29 (2*t+3)=true:=by
  by_cases h0:t<11
  · exact area_sound29 cert29_0 (by omega) (by omega)
  by_cases h11:t<23
  · exact area_sound29 cert29_11 (by omega) (by omega)
  by_cases h23:t<36
  · exact area_sound29 cert29_23 (by omega) (by omega)
  by_cases h36:t<51
  · exact area_sound29 cert29_36 (by omega) (by omega)
  by_cases h51:t<68
  · exact area_sound29 cert29_51 (by omega) (by omega)
  by_cases h68:t<83
  · exact area_sound29 cert29_68 (by omega) (by omega)
  by_cases h83:t<96
  · exact area_sound29 cert29_83 (by omega) (by omega)
  by_cases h96:t<113
  · exact area_sound29 cert29_96 (by omega) (by omega)
  by_cases h113:t<125
  · exact area_sound29 cert29_113 (by omega) (by omega)
  by_cases h125:t<140
  · exact area_sound29 cert29_125 (by omega) (by omega)
  by_cases h140:t<168
  · exact area_sound29 cert29_140 (by omega) (by omega)
  by_cases h168:t<200
  · exact area_sound29 cert29_168 (by omega) (by omega)
  by_cases h200:t<321
  · exact area_sound29 cert29_200 (by omega) (by omega)
  exact area_sound29 cert29_321 (by omega) (by omega)

theorem Binary29.impossible {k p i q j:ℕ} (v:Binary29 k p i q j):False:=
  v.uncovered complete29

theorem support_four29 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ j:ℕ,n=2^j) :
    4≤n.primeFactors.card := by
  by_contra! hh
  obtain ⟨k,p,i,q,j,v⟩:=three_cases29 h ha hn (by omega)
  exact v.impossible

/-- The unchanged equivalence for all positive n with at most three distinct
prime factors. Exponents and prime values have no a priori restrictions. -/
theorem conjecture_three29 (n : ℕ) (h : 0 < n) (hs : n.primeFactors.card≤3) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k := by
  refine ⟨fun ha=>?_,sufficiency⟩
  by_contra hn
  have:=support_four29 h ha hn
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
#print axioms support_pos
#print axioms s5_pos
#print axioms fs5
#print axioms f5_pos
#print axioms one_block6
#print axioms three_blocks6
#print axioms P_pp_pos
#print axioms S_block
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
#print axioms support_cut6
#print axioms solution_band6
#print axioms sigma_base6
#print axioms f17_pos
#print axioms f17_mul
#print axioms f17_pp
#print axioms f17_mono
#print axioms split17
#print axioms Split17.clear
#print axioms Split17.powpos
#print axioms Split17.s
#print axioms Split17.f
#print axioms pponeS17
#print axioms pponeF17
#print axioms evenS17
#print axioms evenF17
#print axioms odds17
#print axioms oddEX17
#print axioms Hit18.pos
#print axioms Hit18.full
#print axioms M18.raw
#print axioms E18.raw
#print axioms E18.split
#print axioms Hit18.line
#print axioms Hit18.weight
#print axioms Hit18.pmin
#print axioms fourth_local18
#print axioms Hit18.twin
#print axioms Hit18.notpower
#print axioms stripN19
#print axioms equation19
#print axioms cancel_unit20
#print axioms H_unit20
#print axioms coefficient20
#print axioms obstruction20
#print axioms prime_ray20
#print axioms S_pp_lower20
#print axioms det_step20
#print axioms det_pos20
#print axioms two_implies_all20
#print axioms fp5_exponent20
#print axioms tau_prime_forces_ratio20
#print axioms tau5_extract20
#print axioms two_solutions_only_dyadic20
#print axioms bern21
#print axioms doubling21
#print axioms exchange_step21
#print axioms exchange21
#print axioms high_shift21
#print axioms low_shift21
#print axioms Pair21.q3
#print axioms Pair21.pq
#print axioms Pair21.px
#print axioms Pair21.qx
#print axioms Pair21.big
#print axioms ratio21
#print axioms F_exact21
#print axioms T21.low
#print axioms Pair21.cancel
#print axioms Pair21.posK
#print axioms Pair21.posR
#print axioms Pair21.posN
#print axioms Pair21.capN
#print axioms Pair21.exactQ
#print axioms nonzero_single21
#print axioms slope_pos21
#print axioms high_pos21
#print axioms Pair21.notzero
#print axioms slope_insert22
#print axioms tangent22
#print axioms scale_slope22
#print axioms Block22.pr
#print axioms Block22.pn
#print axioms Block22.pb
#print axioms Block22.pu
#print axioms Block22.bu
#print axioms Block22.py
#print axioms Block22.pw
#print axioms Block22.pk
#print axioms Block22.pc
#print axioms Block22.rest
#print axioms Block22.split
#print axioms cut22
#print axioms Block22.tot
#print axioms Block22.mult
#print axioms Block22.tau
#print axioms Block22.ay
#print axioms Block22.lhs
#print axioms Block22.rightF
#print axioms Block22.rightS
#print axioms Block22.cancel
#print axioms Block22.force
#print axioms Block22.core
#print axioms Block22.ub
#print axioms Block22.forceTau
#print axioms Block22.tangent
#print axioms Block22.boost
#print axioms Block22.singleBoost
#print axioms Block22.crux
#print axioms Block22.bad
#print axioms Block22.oddBoost
#print axioms Block22.good
#print axioms Block22.swap
#print axioms Block22.forceIndex
#print axioms Block22.notzero
#print axioms Block22.radLe
#print axioms Block22.cLe
#print axioms singleton22
#print axioms doubleton22
#print axioms Block22.universal
#print axioms Block22.d
#print axioms Block22.tot_pos
#print axioms Block22.tot_drop
#print axioms full22
#print axioms local_weight22
#print axioms Block22.weight
#print axioms Block22.primes
#print axioms Block22.unit
#print axioms Block22.copx
#print axioms Block22.tc
#print axioms Block22.tau_pos
#print axioms Block22.tau_two
#print axioms State23.cop
#print axioms State23.pos
#print axioms State23.tau
#print axioms State23.absorb
#print axioms State23.n_absorb
#print axioms State23.fresh
#print axioms State23.notice
#print axioms State23.n_notice
#print axioms tailS23
#print axioms tailF23
#print axioms gap_eq23
#print axioms Block22.resEq
#print axioms State23.res
#print axioms State23.strict
#print axioms State23.far_bound
#print axioms Block22.force23
#print axioms Block22.tangent23
#print axioms Block22.inc23
#print axioms Block22.nonneg23
#print axioms Block22.pair23
#print axioms Block22.bad23
#print axioms one23
#print axioms Resonance23.tp
#print axioms Resonance23.bp
#print axioms Resonance23.gap
#print axioms Resonance23.delta
#print axioms Resonance23.small
#print axioms State23.min
#print axioms State23.singleton
#print axioms State23.separate
#print axioms State23.move
#print axioms State23.cascade
#print axioms cascade23
#print axioms tau_erase23
#print axioms Special23.base
#print axioms Special23.heavy
#print axioms Special23.others
#print axioms Special23.unique
#print axioms bound23
#print axioms Resonance23.U
#print axioms Resonance23.yDiv
#print axioms Resonance23.algebra
#print axioms Resonance23.values
#print axioms Resonance23.low
#print axioms Resonance23.support
#print axioms Special23.four
#print axioms dichotomy23
#print axioms three23
#print axioms F_double25
#print axioms odd_square25
#print axioms odd_gain25
#print axioms odd_binary25
#print axioms two_prime_parts25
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
#print axioms State23.focus29
#print axioms State23.focuscut29
#print axioms Binary29.p3
#print axioms Binary29.q5
#print axioms Binary29.ktop
#print axioms Binary29.copr
#print axioms Binary29.card
#print axioms Binary29.noexcept
#print axioms Binary29.cc
#print axioms Binary29.state
#print axioms Binary29.number
#print axioms Hit18.line29
#print axioms Binary29.form
#print axioms Binary29.ptop
#print axioms Binary29.positive
#print axioms Binary29.block
#print axioms Binary29.budget
#print axioms Binary29.bound29
#print axioms Binary29.raise
#print axioms Binary29.seed
#print axioms Binary29.cap
#print axioms recover29
#print axioms recoverNat29
#print axioms pow_min29
#print axioms Binary29.ratio
#print axioms Binary29.qlow
#print axioms clear29
#print axioms no_token29
#print axioms one_clear29
#print axioms Binary29.phase
#print axioms Binary29.guide
#print axioms Binary29.start
#print axioms Binary29.fullState
#print axioms Binary29.fullBox
#print axioms Box29.grow
#print axioms Binary29.box
#print axioms Binary29.digit
#print axioms Binary29.spread
#print axioms third29
#print axioms Binary29.third
#print axioms cert29_0
#print axioms cert29_11
#print axioms cert29_23
#print axioms cert29_36
#print axioms cert29_51
#print axioms cert29_68
#print axioms cert29_83
#print axioms cert29_96
#print axioms cert29_113
#print axioms cert29_125
#print axioms cert29_140
#print axioms cert29_168
#print axioms cert29_200
#print axioms cert29_321
#print axioms Binary29.num
#print axioms Binary29.rest
#print axioms Binary29.final
#print axioms log29_high
#print axioms Binary29.flex
#print axioms Binary29.shrink
#print axioms Binary29.reach
#print axioms Binary29.first
#print axioms Binary29.beg
#print axioms Binary29.tail
#print axioms band26_all
#print axioms sieve29_ok
#print axioms Binary29.root
#print axioms Binary29.leaf
#print axioms Binary29.row
#print axioms Binary29.plane
#print axioms Binary29.stripe
#print axioms area_sound29
#print axioms Binary29.uncovered
#print axioms three_cases29
#print axioms complete29
#print axioms Binary29.impossible
#print axioms support_four29
#print axioms conjecture_three29

end OeisA245212
