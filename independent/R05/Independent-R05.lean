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


/- Preliminary estimates from the R26 standalone file. -/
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

namespace IndependentR05
set_option maxHeartbeats 3400000

/-! ### The simultaneous missing residue class forced by a solution -/

def G (e : ℕ) (p : ℤ) : ℤ := ∑ j ∈ Finset.range (e+1), p^j
def W (e : ℕ) (p : ℤ) : ℤ := ∑ j ∈ Finset.range (e+1), p^j*(j+1:ℤ)

theorem local_eval {p : ℕ} (hp : p.Prime) (e : ℕ) :
    S (p^e) = G e p ∧ F (p^e) = W e p := by
  induction e with
  | zero => norm_num [S,F,P,G,W]
  | succ e ih =>
    rw [S_step hp,F_step hp,P_pp hp,ih.1,ih.2]
    unfold G W
    rw [Finset.sum_range_succ (n:=e+1),Finset.sum_range_succ (n:=e+1)]
    exact ⟨rfl,rfl⟩

theorem congruent {p x d : ℤ} (h : p ≡ x [ZMOD d]) (e : ℕ) :
    G e p ≡ G e x [ZMOD d] ∧ W e p ≡ W e x [ZMOD d] := by
  constructor
  · rw [Int.modEq_iff_dvd,G,G,← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun j _ => Int.modEq_iff_dvd.mp (h.pow j))
  · rw [Int.modEq_iff_dvd,W,W,← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun j _ => Int.modEq_iff_dvd.mp ((h.pow j).mul_right _))

theorem block_dvd {n p : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors) :
    F (p^n.factorization p) ∣ F n ∧ S (p^n.factorization p) ∣ S n := by
  have hpr := (Nat.mem_primeFactors.mp hp).1
  let e := n.factorization p
  let y := n / p^e
  have hc : (p^e).Coprime y := (Nat.coprime_ordCompl hpr hn.ne').pow_left _
  have he : p^e*y = n := Nat.ordProj_mul_ordCompl_eq_self _ _
  exact ⟨⟨F y,by rw [← F_mul hc,he]⟩,⟨S y,by rw [← S_mul hc,he]⟩⟩

/-- A single choice depending on q and n works for all blocks, not just one. -/
theorem dichotomy {n q : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hu : ¬(q:ℤ) ∣ 2*P n) :
    ¬(q:ℤ) ∣ F n ∨ ¬(q:ℤ) ∣ S n := by
  have hh : 2*P n = F n + S n := by
    have hd : D n = 0 := sub_eq_zero.mpr ha
    rw [D_eq hn] at hd
    linarith only [hd]
  by_cases hf : (q:ℤ) ∣ F n
  · exact Or.inr (fun hs => hu (by rw [hh]; exact dvd_add hf hs))
  · exact Or.inl hf

def rootChoice (n q u w : ℕ) : ℕ := if (q:ℤ) ∣ F n then u else w

theorem forbidden {n q p u w : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (hu : ¬(q:ℤ) ∣ 2*P n) (hp : p ∈ n.primeFactors) (e : ℕ) (he : n.factorization p = e)
    (hs : (q:ℤ) ∣ G e u) (hf : (q:ℤ) ∣ W e w) :
    ¬ p ≡ rootChoice n q u w [MOD q] := by
  have hpr := (Nat.mem_primeFactors.mp hp).1
  obtain ⟨h₁,h₂⟩ := block_dvd hn hp
  rw [he,(local_eval hpr e).2] at h₁
  rw [he,(local_eval hpr e).1] at h₂
  unfold rootChoice
  split_ifs with h
  · intro hc
    have h₃ := ((congruent (Int.natCast_modEq_iff.mpr hc) e).1.dvd_iff.mpr hs).trans h₂
    exact (dichotomy hn ha hu).resolve_left (fun hh => hh h) h₃
  · intro hc
    exact h (((congruent (Int.natCast_modEq_iff.mpr hc) e).2.dvd_iff.mpr hf).trans h₁)

def target (N n e : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => p ∈ n.primeFactors ∧ n.factorization p=e ∧ p ∉ Q)

def badFamily (n : ℕ) (A : Finset ℕ) (u w : ℕ → ℕ) (q : ℕ) : Finset ℕ :=
  if q ∈ A then {0,rootChoice n q (u q) (w q)} else {0}

def survivors (N : ℕ) (Q : Finset ℕ) (B : ℕ → Finset ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun x => ∀ q ∈ Q, x%q ∉ B q)

structure Input (n e : ℕ) (Q A : Finset ℕ) (u w : ℕ → ℕ) : Prop where
  prime : ∀ q ∈ Q, q.Prime
  subset : A ⊆ Q
  test : ∀ q ∈ A, ¬(q:ℤ) ∣ 2*P n
  gs : ∀ q ∈ A, 0 < u q ∧ u q < q ∧ (q:ℤ) ∣ G e (u q)
  fw : ∀ q ∈ A, 0 < w q ∧ w q < q ∧ (q:ℤ) ∣ W e (w q)

variable {N n e : ℕ} {Q A : Finset ℕ} {u w : ℕ → ℕ}

theorem Input.roots (h : Input n e Q A u w) (q : ℕ) (hq : q ∈ A) :
    0 < rootChoice n q (u q) (w q) ∧ rootChoice n q (u q) (w q) < q := by
  unfold rootChoice
  split_ifs
  · exact ⟨(h.gs q hq).1,(h.gs q hq).2.1⟩
  · exact ⟨(h.fw q hq).1,(h.fw q hq).2.1⟩

theorem Input.sizes (h : Input n e Q A u w) (q : ℕ) (_hq : q ∈ Q) :
    (badFamily n A u w q).card = if q ∈ A then 2 else 1 := by
  by_cases ha : q ∈ A
  · have hv := (h.roots q ha).1.ne
    simp [badFamily,ha,hv]
  · simp [badFamily,ha]

theorem Input.valid (h : Input n e Q A u w) (q : ℕ) (hq : q ∈ Q) :
    badFamily n A u w q ⊆ Finset.range q := by
  intro x hx
  rw [Finset.mem_range]
  unfold badFamily at hx
  split_ifs at hx with ha
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact (h.prime q hq).pos
    · exact (h.roots q ha).2
  · rw [Finset.mem_singleton.mp hx]
    exact (h.prime q hq).pos

theorem sift {N : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ)) (h : Input n e Q A u w) :
    target N n e Q ⊆ survivors N Q (badFamily n A u w) := by
  intro p hp
  obtain ⟨hN,hp,he,hnq⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hN,?_⟩
  intro q hq
  have hu : ¬p%q=0 := by
    intro hz
    have hd := Nat.dvd_of_mod_eq_zero hz
    have heq := ((Nat.mem_primeFactors.mp hp).1.dvd_iff_eq (h.prime q hq).ne_one).mp hd
    exact hnq (heq.symm ▸ hq)
  unfold badFamily
  split_ifs with hq'
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hu,?_⟩
    intro hz
    apply forbidden hn ha (h.test q hq') hp e he (h.gs q hq').2.2 (h.fw q hq').2.2
    exact hz.trans (Nat.mod_eq_of_lt (h.roots q hq').2).symm
  · simpa using hu

/-! ### Exact Chinese-remainder count and interval remainder -/

def period (Q : Finset ℕ) : ℕ := ∏ q ∈ Q, q
def volume (B : ℕ → Finset ℕ) (Q : Finset ℕ) : ℕ := ∏ q ∈ Q, (B q).card

def joint (N : ℕ) (B : ℕ → Finset ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun x => ∀ q ∈ Q, x%q ∈ B q)

structure Valid (Q : Finset ℕ) (B : ℕ → Finset ℕ) : Prop where
  prime : ∀ q ∈ Q, q.Prime
  valid : ∀ q ∈ Q, B q ⊆ Finset.range q

variable {B : ℕ → Finset ℕ}

theorem Valid.restrict (v : Valid Q B) (ha : A ⊆ Q) : Valid A B :=
  ⟨fun q h => v.prime q (ha h), fun q h => v.valid q (ha h)⟩

theorem Valid.pos (v : Valid Q B) : 0 < period Q :=
  Finset.prod_pos (fun q h => (v.prime q h).pos)

theorem divides {p : ℕ} (hp : p ∈ Q) : p ∣ period Q :=
  Finset.dvd_prod_of_mem (fun a => a) hp

theorem joint_mem (x : ℕ) : x ∈ joint N B Q ↔ x < N ∧ ∀ q ∈ Q, x%q ∈ B q := by
  simp only [joint,Finset.mem_filter,Finset.mem_range]

theorem crt_count (v : Valid Q B) : (joint (period Q) B Q).card = volume B Q := by
  induction Q using Finset.induction_on with
  | empty => simp [joint,period,volume]
  | @insert q T hq ih =>
    have hsub : T ⊆ insert q T := Finset.subset_insert _ _
    have vt := v.restrict hsub
    have hpr := v.prime q (Finset.mem_insert_self _ _)
    have hc : q.Coprime (period T) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p hp
      exact (Nat.coprime_primes hpr (vt.prime p hp)).mpr (by rintro rfl; contradiction)
    have hp : period (insert q T) = q*period T := Finset.prod_insert hq
    have hv : volume B (insert q T) = (B q).card * (joint (period T) B T).card := by
      rw [ih vt]
      exact Finset.prod_insert hq
    rw [hp,hv,← Finset.card_product]
    apply Finset.card_bij (fun a _ => (a%q,a%period T))
    · intro a ha
      have h := ((joint_mem a).mp ha).2
      refine Finset.mem_product.mpr ⟨h q (Finset.mem_insert_self _ _),?_⟩
      apply (joint_mem _).mpr
      refine ⟨Nat.mod_lt _ vt.pos,?_⟩
      intro r hr
      rw [Nat.mod_mod_of_dvd _ (divides hr)]
      exact h r (hsub hr)
    · intro x hx y hy he
      have h₁ : x ≡ y [MOD q] := congrArg Prod.fst he
      have h₂ : x ≡ y [MOD period T] := congrArg Prod.snd he
      exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h₁,h₂⟩).eq_of_lt_of_lt
        ((joint_mem x).mp hx).1 ((joint_mem y).mp hy).1
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      obtain ⟨hb',hb''⟩ := (joint_mem b).mp hb
      have ha' : a < q := Finset.mem_range.mp (v.valid q (Finset.mem_insert_self _ _) ha)
      let z := Nat.chineseRemainder hc a b
      have za : z.val % q = a := (show z.val % q = a % q from z.property.1).trans (Nat.mod_eq_of_lt ha')
      have zb : z.val % period T = b := (show z.val % period T = b % period T from z.property.2).trans (Nat.mod_eq_of_lt hb')
      refine ⟨z.val, (joint_mem _).mpr ⟨Nat.chineseRemainder_lt_mul hc a b hpr.ne_zero vt.pos.ne',?_⟩,
        Prod.ext za zb⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl|hr
      · rwa [za]
      · rw [← Nat.mod_mod_of_dvd _ (divides hr),zb]
        exact hb'' r hr

theorem joint_complete (v : Valid Q B) (k : ℕ) :
    (joint (period Q * k) B Q).card = k * volume B Q := by
  conv_rhs => rw [← crt_count v, ← Finset.card_range k, ← Finset.card_product]
  apply Finset.card_bij (fun a _ => (a / period Q, a % period Q))
  · intro x hx
    obtain ⟨h₁,h₂⟩ := (joint_mem x).mp hx
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      exact (Nat.div_lt_iff_lt_mul v.pos).mpr (by rwa [mul_comm])
    · apply (joint_mem _).mpr
      refine ⟨Nat.mod_lt _ v.pos,?_⟩
      intro q hq
      rw [Nat.mod_mod_of_dvd _ (divides hq)]
      exact h₂ q hq
  · intro a _ b _ he
    have hd : a / period Q = b / period Q := congrArg Prod.fst he
    have hm : a % period Q = b % period Q := congrArg Prod.snd he
    exact (Nat.div_add_mod a (period Q)).symm.trans
      (by rw [hd,hm,Nat.div_add_mod])
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hb',hb''⟩ := (joint_mem b).mp hb
    have ha' : a < k := Finset.mem_range.mp ha
    have hz : (b+period Q*a)%period Q = b := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb']
    refine ⟨b+period Q*a, (joint_mem _).mpr ⟨?_,?_⟩,?_⟩
    · have := Nat.mul_le_mul_left (period Q) (show a+1 ≤ k by omega)
      rw [mul_add,mul_one] at this
      omega
    · intro q hq
      rw [← Nat.mod_mod_of_dvd _ (divides hq),hz]
      exact hb'' q hq
    · rw [Nat.add_mul_div_left _ _ v.pos,Nat.div_eq_of_lt hb',zero_add,hz]

theorem joint_mono {M N : ℕ} (h : M ≤ N) : (joint M B Q).card ≤ (joint N B Q).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨h₁,h₂⟩ := (joint_mem x).mp hx
  exact (joint_mem x).mpr ⟨h₁.trans_le h,h₂⟩

/-- The discrepancy in a residue box is at most its number of classes. -/
theorem joint_error (v : Valid Q B) (N : ℕ) :
    |(period Q:ℤ) * (joint N B Q).card - (N:ℤ) * volume B Q| ≤
      (period Q:ℤ) * volume B Q := by
  let k := N / period Q
  have hl : period Q*k ≤ N := Nat.mul_div_le _ _
  have hu : N ≤ period Q*(k+1) := (Nat.lt_mul_div_succ N v.pos).le
  have ha := joint_mono (B:=B) (Q:=Q) hl
  have hb := joint_mono (B:=B) (Q:=Q) hu
  rw [joint_complete v] at ha hb
  have h₁ := Nat.mul_le_mul_left (period Q) ha
  have h₂ := Nat.mul_le_mul_left (period Q) hb
  have h₃ := Nat.mul_le_mul_right (volume B Q) hl
  have h₄ := Nat.mul_le_mul_right (volume B Q) hu
  have hz₁ : (period Q:ℤ)*(k*volume B Q) ≤ (period Q:ℤ)*(joint N B Q).card :=
    by exact_mod_cast h₁
  have hz₂ : (period Q:ℤ)*(joint N B Q).card ≤ (period Q:ℤ)*((k+1)*volume B Q) :=
    by exact_mod_cast h₂
  have hz₃ : (period Q:ℤ)*k*volume B Q ≤ (N:ℤ)*volume B Q := by exact_mod_cast h₃
  have hz₄ : (N:ℤ)*volume B Q ≤ (period Q:ℤ)*(k+1)*volume B Q := by exact_mod_cast h₄
  rw [abs_le]
  constructor <;> linarith only [hz₁,hz₂,hz₃,hz₄]

/-! ### Bonferroni truncation, finite and exact -/

def multiplicity (Q : Finset ℕ) (B : ℕ → Finset ℕ) (x : ℕ) : ℕ :=
  (Q.filter (fun q => x%q ∈ B q)).card
def moment (N : ℕ) (Q : Finset ℕ) (B : ℕ → Finset ℕ) (j : ℕ) : ℤ :=
  ∑ T ∈ Q.powersetCard j, ((joint N B T).card:ℤ)
def alt (k t : ℕ) : ℤ := ∑ j ∈ Finset.range (k+1), (-1:ℤ)^j * t.choose j
def trunc (k N : ℕ) (Q : Finset ℕ) (B : ℕ → Finset ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k+1), (-1:ℤ)^j * moment N Q B j

theorem moment_count (N : ℕ) (Q : Finset ℕ) (B : ℕ → Finset ℕ) (j : ℕ) :
    moment N Q B j = ∑ x ∈ Finset.range N, ((multiplicity Q B x).choose j:ℤ) := by
  unfold moment joint
  simp_rw [← Finset.sum_boole]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_boole,multiplicity,← Finset.card_powersetCard]
  congr 2
  ext T
  simp only [Finset.mem_filter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨fun z hz => Finset.mem_filter.mpr ⟨h₁ hz,h₃ z hz⟩,h₂⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨fun z hz => (Finset.mem_filter.mp (h₁ hz)).1,h₂⟩,
      fun z hz => (Finset.mem_filter.mp (h₁ hz)).2⟩

theorem alt_succ (k t : ℕ) :
    alt k (t+1) = (-1:ℤ)^k * t.choose k := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    unfold alt at *
    rw [Finset.sum_range_succ (n:=k+1),ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring

theorem alt_zero (k : ℕ) : alt k 0 = 1 := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    unfold alt at *
    rw [Finset.sum_range_succ (n:=k+1),ih,Nat.choose_zero_succ]
    simp

theorem alt_bounds {k : ℕ} (hk : Even k) (t : ℕ) :
    (if t=0 then 1 else 0 : ℤ) ≤ alt k t ∧
    alt k t ≤ (if t=0 then 1 else 0 : ℤ) + t.choose (k+1) := by
  cases t with
  | zero => simp [alt_zero]
  | succ t =>
    rw [alt_succ,hk.neg_one_pow,Nat.choose_succ_succ]
    simp

theorem survivor_count (N : ℕ) (Q : Finset ℕ) (B : ℕ → Finset ℕ) :
    ((survivors N Q B).card:ℤ) =
      ∑ x ∈ Finset.range N, (if multiplicity Q B x = 0 then 1 else 0:ℤ) := by
  rw [Finset.sum_boole,survivors]
  congr 2
  ext x
  simp only [Finset.mem_filter,multiplicity,Finset.card_eq_zero,Finset.filter_eq_empty_iff]

theorem trunc_bounds {k : ℕ} (hk : Even k) (N : ℕ) (Q : Finset ℕ) (B : ℕ → Finset ℕ) :
    ((survivors N Q B).card:ℤ) ≤ trunc k N Q B ∧
    trunc k N Q B ≤ (survivors N Q B).card + moment N Q B (k+1) := by
  have ht : trunc k N Q B = ∑ x ∈ Finset.range N, alt k (multiplicity Q B x) := by
    unfold trunc alt
    simp_rw [moment_count,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [ht,survivor_count,moment_count,←Finset.sum_add_distrib]
  exact ⟨Finset.sum_le_sum (fun _ _ => (alt_bounds hk _).1),
    Finset.sum_le_sum (fun _ _ => (alt_bounds hk _).2)⟩

theorem survivor_complete (v : Valid Q B) :
    (survivors (period Q) Q B).card = ∏ q ∈ Q, (q - (B q).card) := by
  let Y := fun q => Finset.range q \ B q
  have vy : Valid Q Y := ⟨v.prime, fun _ _ _ h => (Finset.mem_sdiff.mp h).1⟩
  have hs : survivors (period Q) Q B = joint (period Q) Y Q := by
    ext x
    simp only [survivors,joint,Finset.mem_filter,Y,Finset.mem_sdiff,Finset.mem_range]
    exact and_congr_right (fun _ => ⟨fun h q hq =>
      ⟨Nat.mod_lt _ (v.prime q hq).pos,h q hq⟩,fun h q hq => (h q hq).2⟩)
  rw [hs,crt_count vy]
  apply Finset.prod_congr rfl
  intro q hq
  exact (Finset.card_sdiff_of_subset (v.valid q hq)).trans (by rw [Finset.card_range])

theorem complete_joint (v : Valid Q B) (h : A ⊆ Q) :
    (joint (period Q) B A).card = period (Q \ A) * volume B A := by
  have he : period Q = period A * period (Q \ A) := by
    rw [mul_comm]
    exact (Finset.prod_sdiff h).symm
  rw [he,joint_complete (v.restrict h)]

theorem joint_scaled (v : Valid Q B) (h : A ⊆ Q) (N : ℕ) :
    |(period Q:ℤ) * (joint N B A).card - (N:ℤ) * (joint (period Q) B A).card| ≤
      (period Q:ℤ) * volume B A := by
  have he : period Q = period (Q \ A) * period A := (Finset.prod_sdiff h).symm
  rw [complete_joint v h,he,Nat.cast_mul,Nat.cast_mul,
    show ((period (Q \ A):ℤ)*period A)*(joint N B A).card -
       (N:ℤ)*(period (Q \ A)*volume B A) = (period (Q \ A):ℤ) *
       ((period A:ℤ) * (joint N B A).card - (N:ℤ) * volume B A) by ring,
    abs_mul,abs_of_nonneg (Int.natCast_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (joint_error (v.restrict h) N) (Int.natCast_nonneg _)

/-! ### Pure upper sieve. No asymptotics or analytic hypotheses. -/

def layer (B : ℕ → Finset ℕ) (Q : Finset ℕ) (j : ℕ) : ℤ :=
  ∑ T ∈ Q.powersetCard j, (volume B T:ℤ)

theorem moment_error (v : Valid Q B) (N j : ℕ) :
    |(period Q:ℤ)*moment N Q B j - (N:ℤ)*moment (period Q) Q B j| ≤
      (period Q:ℤ) * layer B Q j := by
  unfold moment layer
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  exact Finset.sum_le_sum (fun T ht => joint_scaled v (Finset.mem_powersetCard.mp ht).1 N)

theorem trunc_error (v : Valid Q B) (N k : ℕ) :
    (period Q:ℤ)*trunc k N Q B - (N:ℤ)*trunc k (period Q) Q B ≤
      (period Q:ℤ) * ∑ j ∈ Finset.range (k+1), layer B Q j := by
  unfold trunc
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [show (period Q:ℤ) * ((-1:ℤ)^j * moment N Q B j) -
       (N:ℤ) * ((-1:ℤ)^j * moment (period Q) Q B j) =
       (-1:ℤ)^j * ((period Q:ℤ)*moment N Q B j - (N:ℤ)*moment (period Q) Q B j) by ring]
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact moment_error v N j

/-- In the usual rational form the three terms are N times the local density,
N times the first omitted elementary symmetric sum, and a pure rounding error.
Stated after clearing the common denominator period Q. -/
theorem pure_sieve {k : ℕ} (v : Valid Q B) (hk : Even k) (N : ℕ) :
    (period Q:ℤ) * (survivors N Q B).card ≤
      (N:ℤ) * ((↑(∏ q ∈ Q, (q - (B q).card)):ℤ) +
        ∑ T ∈ Q.powersetCard (k+1), ((period (Q \ T):ℤ) * volume B T)) +
      (period Q:ℤ) * ∑ j ∈ Finset.range (k+1), layer B Q j := by
  have h₁ := (trunc_bounds hk N Q B).1
  have h₂ := (trunc_bounds hk (period Q) Q B).2
  have h₃ := trunc_error v N k
  have hm : moment (period Q) Q B (k+1) =
      ∑ T ∈ Q.powersetCard (k+1), ((period (Q \ T):ℤ) * volume B T) := by
    apply Finset.sum_congr rfl
    intro T ht
    rw [complete_joint v (Finset.mem_powersetCard.mp ht).1, Nat.cast_mul]
  rw [survivor_complete v,hm] at h₂
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg (period Q)),
    mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg N)]

def numberOfResidues (A : Finset ℕ) (q : ℕ) : ℕ := if q ∈ A then 2 else 1
def localVolume (A T : Finset ℕ) : ℕ := ∏ q ∈ T, numberOfResidues A q

theorem volume_eq (h : Input n e Q A u w) {T : Finset ℕ} (ht : T ⊆ Q) :
    volume (badFamily n A u w) T = localVolume A T :=
  Finset.prod_congr rfl (fun q hq => h.sizes q (ht hq))

/-- Main finite theorem: any root witnesses suffice, and the locations of the
selected missing classes have disappeared from the bound. -/
theorem finite_root_sieve {k : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ)) (h : Input n e Q A u w)
    (hk : Even k) (N : ℕ) :
    (period Q:ℤ) * (target N n e Q).card ≤
      (N:ℤ) * ((↑(∏ q ∈ Q, (q - numberOfResidues A q)):ℤ) +
        ∑ T ∈ Q.powersetCard (k+1), ((period (Q \ T):ℤ) * localVolume A T)) +
      (period Q:ℤ) * ∑ j ∈ Finset.range (k+1),
        ∑ T ∈ Q.powersetCard j, (localVolume A T:ℤ) := by
  have hv : Valid Q (badFamily n A u w) := ⟨h.prime,h.valid⟩
  have hs := pure_sieve hv hk N
  have h₁ := Finset.card_le_card (sift (N:=N) hn ha h)
  apply (mul_le_mul_of_nonneg_left (show ((target N n e Q).card:ℤ) ≤
      (survivors N Q (badFamily n A u w)).card by exact_mod_cast h₁)
      (Int.natCast_nonneg (period Q))).trans
  have hp : (∏ q ∈ Q, (q - (badFamily n A u w q).card)) =
            ∏ q ∈ Q, (q - numberOfResidues A q) := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [h.sizes q hq,numberOfResidues]
  have hm : (∑ T ∈ Q.powersetCard (k+1), ((period (Q \ T):ℤ) * volume (badFamily n A u w) T)) =
      ∑ T ∈ Q.powersetCard (k+1), ((period (Q \ T):ℤ) * localVolume A T) := by
    apply Finset.sum_congr rfl
    intro T ht
    rw [volume_eq h (Finset.mem_powersetCard.mp ht).1]
  have hl (j : ℕ) : layer (badFamily n A u w) Q j =
      ∑ T ∈ Q.powersetCard j, (localVolume A T:ℤ) := by
    apply Finset.sum_congr rfl
    intro T ht
    rw [volume_eq h (Finset.mem_powersetCard.mp ht).1]
  simp_rw [hp,hm,hl] at hs
  exact hs

/-- Length two (exponent one): every odd test prime not dividing 2P(n)
has explicit nonzero roots q−1 and (q−1)/2. -/
theorem first_input (hpr : ∀ q ∈ Q, q.Prime) (ha : A ⊆ Q)
    (ht : ∀ q ∈ A, ¬(q:ℤ) ∣ 2*P n) :
    Input n 1 Q A (fun q => q-1) (fun q => (q-1)/2) := by
  have hv (q : ℕ) (hq : q ∈ A) : 3 ≤ q ∧ q%2=1 := by
    have h := hpr q (ha hq)
    have h₂ : q ≠ 2 := by
      rintro rfl
      exact ht 2 hq (by simp)
    have := Nat.odd_iff.mp (h.odd_of_ne_two h₂)
    have := h.two_le
    omega
  refine ⟨hpr,ha,ht,?_,?_⟩
  · intro q hq
    have := hv q hq
    refine ⟨by omega,by omega,1,?_⟩
    norm_num [G,Finset.sum_range_succ]
    omega
  · intro q hq
    have := hv q hq
    refine ⟨by omega,by omega,1,?_⟩
    norm_num [W,Finset.sum_range_succ]
    omega

/-! ### Concentration of reciprocal mass on short blocks
Arithmetic preliminaries reused from R26 and Independent-R02. -/
theorem S_geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℤ)-1)*S (p^e) = (p:ℤ)^(e+1)-1 := by
  induction e with
  | zero => simp [S]
  | succ e ih =>
    rw [S_step hp, pow_succ (p:ℤ) (e+1)]
    linarith only [ih]

theorem sigma_base6 {n : ℕ} (hn : 0<n) : (n:ℤ) ≤ S n := by
  rw [S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum]
  exact Finset.single_le_sum (f:=fun i : ℕ => (i:ℤ)) (fun i _ => Int.natCast_nonneg i)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩)

def T (n : ℕ) : ℤ := n.divisors.card
def K (n : ℕ) : ℤ := T n * S n - F n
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


set_option maxHeartbeats 3200000

def MassSum (g : ℕ → ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ p ∈ m.primeFactors, g p (m.factorization p)

theorem MassSum.mul (g : ℕ → ℕ → ℚ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    MassSum g (x*y) = MassSum g x + MassSum g y := by
  unfold MassSum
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

theorem MassSum.pp (g : ℕ → ℕ → ℚ) {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    MassSum g (p^e) = g p e := by
  simp only [MassSum, Nat.primeFactors_prime_pow he.ne' hp,
    hp.factorization_pow, Finset.sum_singleton, Finsupp.single_eq_same]
def mass (m : ℕ) : ℚ := MassSum (fun p _ => 1/(p:ℚ)) m
def short (L m : ℕ) : ℚ := MassSum (fun p e => if e+1 ≤ L then 1/(p:ℚ) else 0) m

theorem mass_nonneg (m : ℕ) : 0 ≤ mass m := by
  unfold mass MassSum
  apply Finset.sum_nonneg
  intro p _
  exact div_nonneg (by decide) (Nat.cast_nonneg p)

theorem short_nonneg (L m : ℕ) : 0 ≤ short L m := by
  unfold short MassSum
  apply Finset.sum_nonneg
  intro p _
  dsimp only
  split_ifs <;> positivity

theorem mass_bound {m : ℕ} (hm : 0 < m) : (m:ℚ)*mass m ≤ (S m:ℚ)-m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [mass,MassSum,S]
  | prime_pow p e hp he =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [mass,MassSum.pp _ hp he,S_step hp]
    have hh : (p:ℚ)^t ≤ (S (p^t):ℚ) := by exact_mod_cast sigma_base6 (Nat.pow_pos hp.pos)
    have hz : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast at hh ⊢
    rw [pow_succ,mul_assoc,mul_one_div_cancel hz,mul_one]
    linarith only [hh]
  | coprime x y hx hy hc ix iy =>
    have x0 : 0 < x := by omega
    have y0 : 0 < y := by omega
    have hx' : (x:ℚ) ≤ S x := by exact_mod_cast sigma_base6 x0
    have hy' : (y:ℚ) ≤ S y := by exact_mod_cast sigma_base6 y0
    specialize ix x0
    specialize iy y0
    unfold mass at *
    rw [MassSum.mul _ x0 y0 hc,S_mul hc,Nat.cast_mul,Int.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right ix (Nat.cast_nonneg y),
      mul_le_mul_of_nonneg_left iy (Nat.cast_nonneg x),
      mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]

theorem mass_lt {m : ℕ} (hm : 0 < m) (ha : a m = (σ 1 m:ℤ)) : mass m < 3 := by
  have h : (S m:ℚ) < 4*m := by exact_mod_cast solution_abundancy5 hm ha
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg m : (0:ℚ) ≤ m)
  linarith only [mass_bound hm,h]

theorem ts_pos {m : ℕ} (hm : 0 < m) : 0 < (T m:ℚ)*S m := by
  have ht : 0 < T m := by have := T_pos hm;omega
  exact_mod_cast mul_pos ht (s5_pos hm)

/-- H K ≤ TS(H · mass of short blocks + twice total reciprocal prime mass). -/
theorem concentrate (L : ℕ) {m : ℕ} (hm : 0 < m) :
    (L:ℚ)*K m ≤ (T m:ℚ)*S m*((L:ℚ)*short L m+2*mass m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [mass,short,MassSum,S,T,F,P,K]
  | prime_pow p e hp he =>
    have h₁ : ((p:ℚ)-1)*K (p^e) ≤ (S (p^e):ℚ) := by
      have hh := K_pp hp e
      exact_mod_cast (show ((p:ℤ)-1)*K (p^e) ≤ S (p^e) by omega)
    have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0:ℚ)<p := by exact_mod_cast hp.pos
    have he' : (1:ℚ) ≤ e := by exact_mod_cast he
    have hk : 0 ≤ (K (p^e):ℚ) := by exact_mod_cast K_nonneg hm
    have ht : (T (p^e):ℚ) = (e:ℚ)+1 := by exact_mod_cast T_pp hp e
    have hs := ts_pos hm
    rw [short,mass,MassSum.pp _ hp he,MassSum.pp _ hp he]
    split_ifs with h
    · have hp₂ : (p:ℚ) ≤ ((p:ℚ)-1)*T (p^e) := by
        rw [ht]
        linarith only [hp',mul_nonneg (show 0 ≤ (p:ℚ)-1 by linarith only [hp'])
          (sub_nonneg.mpr he')]
      have hi : (K (p^e):ℚ) ≤ (T (p^e):ℚ)*S (p^e)*(1/(p:ℚ)) := by
        apply le_of_mul_le_mul_right _ hp0
        rw [mul_assoc _ (1/(p:ℚ)),one_div_mul_cancel hp0.ne',mul_one]
        linarith only [mul_le_mul_of_nonneg_right hp₂ hk,mul_le_mul_of_nonneg_right h₁
          (show 0 ≤ (T (p^e):ℚ) by rw [ht]; positivity)]
      linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg L),
        mul_nonneg hs.le (show (0:ℚ) ≤ 1/p by positivity)]
    · have hL : (L:ℚ) ≤ T (p^e) := by rw [ht]; exact_mod_cast (show L ≤ e+1 by omega)
      have hd : (L:ℚ)*p ≤ 2*((p:ℚ)-1)*T (p^e) := by
        linarith only [mul_le_mul_of_nonneg_right hL hp0.le,
          mul_nonneg (sub_nonneg.mpr hp') (show 0 ≤ (T (p^e):ℚ) by rw [ht]; positivity)]
      apply le_of_mul_le_mul_right _ hp0
      rw [mul_zero,zero_add,mul_assoc _ (2*(1/(p:ℚ))),mul_assoc 2,
          one_div_mul_cancel hp0.ne',mul_one]
      linarith only [mul_le_mul_of_nonneg_right hd hk,
        mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (T (p^e):ℚ) by rw [ht]; positivity)]
  | coprime x y hx hy hc ix iy =>
    have x0 : 0 < x := by omega
    have y0 : 0 < y := by omega
    specialize ix x0
    specialize iy y0
    have h₁ := mul_le_mul_of_nonneg_right ix (ts_pos y0).le
    have h₂ := mul_le_mul_of_nonneg_left iy (ts_pos x0).le
    have hf : (F x:ℚ) ≤ T x*(S x:ℚ) := by exact_mod_cast sub_nonneg.mp (K_nonneg x0)
    have h₃ := mul_le_mul_of_nonneg_right hf (show 0 ≤ (L:ℚ)*K y from
      mul_nonneg (Nat.cast_nonneg L) (by exact_mod_cast K_nonneg y0))
    unfold short mass at *
    rw [K_mul hc,T_mul hc,S_mul hc,MassSum.mul _ x0 y0 hc,MassSum.mul _ x0 y0 hc]
    simp only [Int.cast_add,Int.cast_mul]
    linarith only [h₁,h₂,h₃]

/-- For every positive gap ε from abundancy two, the short block prime
reciprocals carry a fixed amount of mass independent of the support size. -/
theorem short_mass {m L : ℕ} {ε : ℚ} (hm : 0 < m) (ha : a m = (σ 1 m:ℤ))
    (he : 0 < ε) (hi : (2+ε)*(m:ℚ) ≤ S m) (hL : 48 ≤ ε*L) :
    ε/8 < short L m := by
  have hd : D m = 0 := sub_eq_zero.mpr ha
  rw [D_eq hm,P_T] at hd
  have h₁ : (K m:ℚ) = T m*((S m:ℚ)-2*m)+S m := by
    exact_mod_cast (show K m = T m*(S m-2*m)+S m by unfold K; linarith only [hd])
  have hs : 0 < (S m:ℚ) := by exact_mod_cast s5_pos hm
  have ht : 0 < (T m:ℚ) := by exact_mod_cast (show 0 < T m by have := T_pos hm;omega)
  have hl : 0 < (L:ℚ) := by by_contra! h;linarith only [hL,mul_nonpos_of_nonneg_of_nonpos he.le h]
  have h₂ : ε*T m*(S m:ℚ) < 4*K m := by
    have hs' : (S m:ℚ) < 4*m := by exact_mod_cast solution_abundancy5 hm ha
    linarith only [h₁,hs,mul_le_mul_of_nonneg_left hi ht.le,
      mul_lt_mul_of_pos_left hs' (mul_pos he ht)]
  by_contra! h
  have h₃ : (L:ℚ)*short L m+2*mass m ≤ ε*L/4 := by
    linarith only [hL,mass_lt hm ha,mul_le_mul_of_nonneg_left h hl.le]
  linarith only [concentrate L hm,mul_lt_mul_of_pos_left h₂ hl,
    mul_le_mul_of_nonneg_left h₃ (ts_pos hm).le]

/-! ### Numerical pure-sieve estimate in conventional rational notation -/
def symmSum (Q : Finset ℕ) (f : ℕ → ℚ) (j : ℕ) : ℚ :=
  ∑ T ∈ Q.powersetCard j, ∏ q ∈ T, f q

theorem symm_insert (f : ℕ → ℚ) (j : ℕ) {q : ℕ} (hq : q ∉ Q) :
    symmSum (insert q Q) f (j+1) = symmSum Q f (j+1) + f q * symmSum Q f j := by
  have hn (t : Finset ℕ) (ht : t ∈ Q.powersetCard j) : q ∉ t :=
    fun h => hq ((Finset.mem_powersetCard.mp ht).1 h)
  have hd : Disjoint (Q.powersetCard (j+1)) ((Q.powersetCard j).image (insert q)) := by
    rw [Finset.disjoint_left]
    intro t ht hi
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
    exact hq ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self _ _))
  have hi : Set.InjOn (insert q) (↑(Q.powersetCard j):Set (Finset ℕ)) := by
    intro x hx y hy he
    have hh := congrArg (fun t : Finset ℕ => t.erase q) he
    simpa only [Finset.erase_insert (hn x hx),Finset.erase_insert (hn y hy)] using hh
  unfold symmSum
  rw [Finset.powersetCard_succ_insert hq,Finset.sum_union hd,Finset.sum_image hi,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun t ht => Finset.prod_insert (hn t ht))

theorem tangent_pow {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    x^(j+1) + (j+1:ℚ)*y*x^j ≤ (y+x)^(j+1) := by
  induction j with
  | zero => simp [add_comm]
  | succ j ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hy hx)
    have h₂ : 0 ≤ (j+1:ℚ)*y^2*x^j := by positivity
    rw [pow_succ (y+x) (j+1),pow_succ x (j+1)]
    push_cast
    simp only [pow_succ] at *
    linarith only [h,h₂]

theorem symm_bound (f : ℕ → ℚ) (hf : ∀ q ∈ Q, 0 ≤ f q) (j : ℕ) :
    (j.factorial:ℚ) * symmSum Q f j ≤ (∑ q ∈ Q, f q)^j := by
  induction Q using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp [symmSum]
    | succ j =>
      have hzero : (∅:Finset ℕ).powersetCard (j+1) = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
      simp [symmSum,hzero]
  | @insert p Q hp ih =>
    have hp' := hf p (Finset.mem_insert_self _ _)
    have hQ : ∀ q ∈ Q, 0 ≤ f q := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    cases j with
    | zero => simp [symmSum]
    | succ j =>
      rw [symm_insert f j hp,Finset.sum_insert hp]
      have h₁ := ih hQ (j+1)
      have h₂ := mul_le_mul_of_nonneg_left (ih hQ j)
        (show 0 ≤ (j+1:ℚ)* f p by positivity)
      apply le_trans _ (tangent_pow (Finset.sum_nonneg hQ) hp' j)
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h₁ ⊢
      linarith only [h₁,h₂]

def localRate (A : Finset ℕ) (q : ℕ) : ℚ := (numberOfResidues A q:ℚ)/q
def density (Q A : Finset ℕ) : ℚ := ∏ q ∈ Q, (1-localRate A q)
def loadSum (Q A : Finset ℕ) : ℚ := ∑ q ∈ Q, localRate A q

theorem res_le_two (A : Finset ℕ) (q : ℕ) : numberOfResidues A q ≤ 2 := by
  unfold numberOfResidues
  split_ifs <;> omega

theorem density_scale (hq : ∀ q ∈ Q, q.Prime) (A : Finset ℕ) :
    (period Q:ℚ) * density Q A = (↑(∏ q ∈ Q, (q-numberOfResidues A q)):ℚ) := by
  unfold period density
  rw [Nat.cast_prod, Nat.cast_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast (hq p hp).ne_zero
  rw [Nat.cast_sub ((res_le_two A p).trans (hq p hp).two_le),localRate,
    mul_sub,mul_one,mul_div_cancel₀ _ hp']

theorem symm_scale (hq : ∀ q ∈ Q, q.Prime) (A : Finset ℕ) (j : ℕ) :
    (period Q:ℚ)*symmSum Q (localRate A) j =
      ∑ T ∈ Q.powersetCard j, (period (Q \ T):ℚ) * localVolume A T := by
  rw [symmSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T ht
  have hh := (Finset.mem_powersetCard.mp ht).1
  have hv : 0 < period T := Finset.prod_pos (fun q hq' => (hq q (hh hq')).pos)
  have hm : period Q = period (Q \ T)*period T := (Finset.prod_sdiff hh).symm
  have hr : (∏ q ∈ T, localRate A q) = (localVolume A T:ℚ) / period T := by
    simp only [localRate,Finset.prod_div_distrib,localVolume,period,Nat.cast_prod]
  rw [hr,hm,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast hv.ne')]

theorem rounding_bound {z k : ℕ} (hQ : Q.card ≤ z) (hz : 0 < z) (A : Finset ℕ) :
    (∑ j ∈ Finset.range (k+1), ∑ T ∈ Q.powersetCard j, (localVolume A T:ℚ))
      ≤ (k+1:ℚ)*(2*z:ℚ)^k := by
  have h₁ : (∑ q ∈ Q, (numberOfResidues A q:ℚ)) ≤ 2*(z:ℚ) := by
    have h₂ := Finset.sum_le_sum (s:=Q) (f:=fun q => (numberOfResidues A q:ℚ))
      (g:=fun _ => (2:ℚ)) (fun q _ => by exact_mod_cast res_le_two A q)
    rw [Finset.sum_const,nsmul_eq_mul] at h₂
    linarith only [h₂,show (Q.card:ℚ) ≤ z by exact_mod_cast hQ]
  have h₂ : (1:ℚ) ≤ 2*z := by
    exact_mod_cast (show 1 ≤ 2*z by omega)
  calc
    _ ≤ ∑ _j ∈ Finset.range (k+1), (2*z:ℚ)^k := by
      apply Finset.sum_le_sum
      intro j hj
      let f := fun q => (numberOfResidues A q:ℚ)
      have h₃ : (∑ T ∈ Q.powersetCard j, (localVolume A T:ℚ)) = symmSum Q f j := by
        simp only [symmSum,f,localVolume,Nat.cast_prod]
      rw [h₃]
      have hv : 0 ≤ symmSum Q f j :=
        Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
      have hu := symm_bound (Q:=Q) f (fun _ _ => Nat.cast_nonneg _) j
      apply le_trans (le_mul_of_one_le_left hv (show (1:ℚ) ≤ j.factorial by
        exact_mod_cast Nat.factorial_pos j))
      apply le_trans hu
      apply le_trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) h₁ j)
      exact pow_le_pow_right₀ h₂ (by have := Finset.mem_range.mp hj; omega)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one]

/-- An explicit numerical bound on a short-block prime count. -/
def upper (N z k : ℕ) (Q A : Finset ℕ) : ℚ :=
  (N:ℚ)*(density Q A + loadSum Q A ^ (k+1) / ((k+1).factorial:ℚ)) +
  (k+1:ℚ)*(2*z:ℚ)^k

theorem sieve_bound {k z : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ)) (h : Input n e Q A u w)
    (hk : Even k) (hz : 0 < z) (hQ : Q.card ≤ z) (N : ℕ) :
    ((target N n e Q).card:ℚ) ≤ upper N z k Q A := by
  have hs := (Int.cast_le (R:=ℚ)).mpr (finite_root_sieve hn ha h hk N)
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_sum] at hs
  rw [← density_scale h.prime A,← symm_scale h.prime A (k+1)] at hs
  have hp : (0:ℚ) < period Q := by
    exact_mod_cast (show 0 < period Q from Finset.prod_pos (fun q hq => (h.prime q hq).pos))
  have hv : symmSum Q (localRate A) (k+1) ≤
      loadSum Q A ^ (k+1) / ((k+1).factorial:ℚ) := by
    apply (le_div_iff₀ (show (0:ℚ)<(k+1).factorial by exact_mod_cast Nat.factorial_pos _)).mpr
    rw [mul_comm]
    exact symm_bound _ (fun _ _ => div_nonneg (by positivity) (by positivity)) _
  have he := rounding_bound (k:=k) hQ hz A
  unfold upper
  apply le_of_mul_le_mul_left _ hp
  linarith only [hs,mul_le_mul_of_nonneg_left hv (mul_nonneg hp.le (Nat.cast_nonneg N)),
    mul_le_mul_of_nonneg_left he hp.le]

def band (n e X : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => n.factorization p=e ∧ X≤p ∧ p<2*X)

/-- This is the exact dyadic-shell inequality used in the paper argument. -/
theorem sieve_band {k z X : ℕ} (hn : 0 < n) (ha : a n = (σ 1 n:ℤ))
    (h : Input n e Q A u w) (hk : Even k) (hz : 0 < z) (hQ : Q.card ≤ z)
    (hx : 0 < X) (ht : ∀ q ∈ Q, q < X) :
    (∑ p ∈ band n e X, 1/(p:ℚ)) ≤ upper (2*X) z k Q A / (X:ℚ) := by
  have hs : band n e X ⊆ target (2*X) n e Q := by
    intro p hp
    obtain ⟨hp,he,hx,h₂⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₂,hp,he,fun hq => (ht p hq).not_ge hx⟩
  have hx' : (0:ℚ) < X := by exact_mod_cast hx
  calc
    _ ≤ ∑ _p ∈ band n e X, 1/(X:ℚ) := by
      apply Finset.sum_le_sum
      intro p hp
      apply one_div_le_one_div_of_le hx'
      exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
    _ = ((band n e X).card:ℚ) / X := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hx'.le
      exact le_trans (by exact_mod_cast Finset.card_le_card hs) (sieve_bound hn ha h hk hz hQ (2*X))

def reciprocal (T : Finset ℕ) : ℚ := ∑ p ∈ T, 1/(p:ℚ)

theorem reciprocal_mono {U V : Finset ℕ} (h : U ⊆ V) : reciprocal U ≤ reciprocal V :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

theorem reciprocal_union (U V : Finset ℕ) : reciprocal (U ∪ V) ≤ reciprocal U + reciprocal V := by
  have hi : reciprocal (U ∪ V) + reciprocal (U ∩ V) = reciprocal U + reciprocal V := Finset.sum_union_inter
  have h : 0 ≤ ∑ p ∈ U ∩ V, 1/(p:ℚ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have h' : 0 ≤ reciprocal (U ∩ V) := h
  linarith only [hi,h']

theorem reciprocal_cover {ι : Type} (I : Finset ι) (G : ι → Finset ℕ) :
    reciprocal (I.biUnion G) ≤ ∑ i ∈ I, reciprocal (G i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [reciprocal]
  | @insert i I hi ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hi]
    exact (reciprocal_union _ _).trans (add_le_add le_rfl ih)

/-- Exact finite certificate. The analytic estimates for the density
product over splitting primes are separate and are not assumed here. -/
theorem finite_cover {ι : Type} {L : ℕ} {ε : ℚ}
    (hn : 0 < n) (ha : a n = (σ 1 n:ℤ)) (he : 0 < ε)
    (hi : (2+ε)*(n:ℚ) ≤ S n) (hL : 48 ≤ ε*L)
    (I : Finset ι) (E X z k : ι → ℕ) (Qs As : ι → Finset ℕ)
    (us ws : ι → ℕ → ℕ)
    (hh : ∀ i ∈ I, Input n (E i) (Qs i) (As i) (us i) (ws i))
    (hk : ∀ i ∈ I, Even (k i)) (hz : ∀ i ∈ I, 0 < z i)
    (hQ : ∀ i ∈ I, (Qs i).card ≤ z i) (hx : ∀ i ∈ I, 0 < X i)
    (ht : ∀ i ∈ I, ∀ q ∈ Qs i, q < X i)
    (hc : ∀ p ∈ n.primeFactors, n.factorization p+1 ≤ L →
      ∃ i ∈ I, p ∈ band n (E i) (X i)) :
    ε/8 < ∑ i ∈ I, upper (2*X i) (z i) (k i) (Qs i) (As i) / (X i:ℚ) := by
  have hs : short L n =
      reciprocal (n.primeFactors.filter (fun p => n.factorization p+1 ≤ L)) := by
    rw [short,MassSum,reciprocal,Finset.sum_filter]
  have hw := short_mass hn ha he hi hL
  rw [hs] at hw
  let Z := fun i => band n (E i) (X i)
  have hsub : n.primeFactors.filter (fun p => n.factorization p+1 ≤ L) ⊆ I.biUnion Z := by
    intro p hp
    obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr (hc p hp hl)
  apply lt_of_lt_of_le (hw.trans_le ((reciprocal_mono hsub).trans (reciprocal_cover I Z)))
  exact Finset.sum_le_sum (fun i h => sieve_band hn ha (hh i h) (hk i h) (hz i h)
    (hQ i h) (hx i h) (ht i h))

/-! ### Lower bound for every nonempty suffix of a solution -/

theorem reverse_mass {m : ℕ} (hm : 0 < m) :
    (S m:ℚ) - m ≤ (S m:ℚ)*mass m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => norm_num [mass,MassSum,S]
  | prime_pow p e hp he =>
    rw [mass,MassSum.pp _ hp he,Nat.cast_pow]
    have hp0 : (0:ℚ)<p := by exact_mod_cast hp.pos
    have hg : ((p:ℚ)-1)*(S (p^e):ℚ) = (p:ℚ)^(e+1)-1 := by exact_mod_cast S_geom hp e
    apply le_of_mul_le_mul_right _ hp0
    rw [mul_assoc _ (1/(p:ℚ)),one_div_mul_cancel hp0.ne',mul_one]
    rw [pow_succ] at hg
    linarith only [hg]
  | coprime x y hx hy hc ix iy =>
    have x0 : 0 < x := by omega
    have y0 : 0 < y := by omega
    have hx' : (x:ℚ) ≤ S x := by exact_mod_cast sigma_base6 x0
    have hy' : (y:ℚ) ≤ S y := by exact_mod_cast sigma_base6 y0
    have hsx : (0:ℚ)<S x := by exact_mod_cast s5_pos x0
    have hsy : (0:ℚ)<S y := by exact_mod_cast s5_pos y0
    specialize ix x0
    specialize iy y0
    unfold mass at *
    rw [MassSum.mul _ x0 y0 hc,S_mul hc,Nat.cast_mul,Int.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right ix hsy.le,
      mul_le_mul_of_nonneg_left iy hsx.le,mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]

theorem prefix_integer {b m : ℕ} (hb : 0 < b) (hm : 1 < m) (hc : b.Coprime m)
    (ha : a (b*m) = (σ 1 (b*m):ℤ)) :
    S m ≤ 2 * P b * (S b+1) * (S m-m) := by
  have hm0 : 0 < m := by omega
  have ht : 0 < T m := by have := T_pos hm0;omega
  have hsm := s5_pos hm0
  have hsb := s5_pos hb
  have hf := f5_pos hb
  have hd : D (b*m) = 0 := sub_eq_zero.mpr ha
  rw [D_eq (by positivity),P_mul hc,S_mul hc,F_mul hc,P_T m] at hd
  let g := (2*P b-F b)*T m-S b
  have hg : 0 < g := by
    have hh := H_pos hm
    rw [H,P_T] at hh
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg m)
    unfold g
    linarith only [hd,mul_pos hf hh,
      mul_nonneg hsb.le (sub_nonneg.mpr (sigma_base6 hm0))]
  have he : 0 < 2*P b-F b := by
    by_contra! h
    have hhh := mul_nonpos_of_nonpos_of_nonneg h ht.le
    unfold g at hg
    linarith only [hhh,hg,hsb]
  have hw : T m ≤ (S b+1)*g := by
    have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ 2*P b-F b by omega) ht.le
    have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ g by omega) hsb.le
    unfold g at *
    linarith only [h₁,h₂]
  have hv : g*S m ≤ 2*P b*T m*(S m-m) := by
    have hh := K_nonneg hm0
    unfold K at hh
    unfold g
    linarith only [hd,mul_nonneg hf.le hh]
  apply le_of_mul_le_mul_right _ ht
  linarith only [mul_le_mul_of_nonneg_right hw hsm.le,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ S b+1 by omega)]

theorem prefix_mass {b m : ℕ} (hb : 0 < b) (hm : 1 < m) (hc : b.Coprime m)
    (ha : a (b*m) = (σ 1 (b*m):ℤ)) :
    1 ≤ 2 * (P b:ℚ) * ((S b:ℚ)+1) * mass m := by
  have hm0 : 0 < m := by omega
  have h : (S m:ℚ) ≤ 2 * (P b:ℚ) * ((S b:ℚ)+1) * ((S m:ℚ)-m) :=
    by exact_mod_cast prefix_integer hb hm hc ha
  have h₁ : 0 < (P b:ℚ) := by exact_mod_cast p5_pos hb
  have h₂ : 0 < (S b:ℚ) := by exact_mod_cast s5_pos hb
  have h₃ : 0 < (S m:ℚ) := by exact_mod_cast s5_pos hm0
  apply le_of_mul_le_mul_right _ h₃
  linarith only [h,mul_le_mul_of_nonneg_left (reverse_mass hm0)
    (show 0 ≤ 2 * (P b:ℚ) * ((S b:ℚ)+1) by positivity)]

end IndependentR05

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
#print axioms IndependentR05.local_eval
#print axioms IndependentR05.congruent
#print axioms IndependentR05.block_dvd
#print axioms IndependentR05.dichotomy
#print axioms IndependentR05.forbidden
#print axioms IndependentR05.Input.roots
#print axioms IndependentR05.Input.sizes
#print axioms IndependentR05.Input.valid
#print axioms IndependentR05.sift
#print axioms IndependentR05.Valid.restrict
#print axioms IndependentR05.Valid.pos
#print axioms IndependentR05.divides
#print axioms IndependentR05.joint_mem
#print axioms IndependentR05.crt_count
#print axioms IndependentR05.joint_complete
#print axioms IndependentR05.joint_mono
#print axioms IndependentR05.joint_error
#print axioms IndependentR05.moment_count
#print axioms IndependentR05.alt_succ
#print axioms IndependentR05.alt_zero
#print axioms IndependentR05.alt_bounds
#print axioms IndependentR05.survivor_count
#print axioms IndependentR05.trunc_bounds
#print axioms IndependentR05.survivor_complete
#print axioms IndependentR05.complete_joint
#print axioms IndependentR05.joint_scaled
#print axioms IndependentR05.moment_error
#print axioms IndependentR05.trunc_error
#print axioms IndependentR05.pure_sieve
#print axioms IndependentR05.volume_eq
#print axioms IndependentR05.finite_root_sieve
#print axioms IndependentR05.first_input
#print axioms IndependentR05.S_geom
#print axioms IndependentR05.sigma_base6
#print axioms IndependentR05.T_mul
#print axioms IndependentR05.T_pp
#print axioms IndependentR05.T_pos
#print axioms IndependentR05.P_T
#print axioms IndependentR05.K_mul
#print axioms IndependentR05.K_pp
#print axioms IndependentR05.K_pp_ge
#print axioms IndependentR05.K_ge
#print axioms IndependentR05.K_nonneg
#print axioms IndependentR05.MassSum.mul
#print axioms IndependentR05.MassSum.pp
#print axioms IndependentR05.mass_nonneg
#print axioms IndependentR05.short_nonneg
#print axioms IndependentR05.mass_bound
#print axioms IndependentR05.mass_lt
#print axioms IndependentR05.ts_pos
#print axioms IndependentR05.concentrate
#print axioms IndependentR05.short_mass
#print axioms IndependentR05.symm_insert
#print axioms IndependentR05.tangent_pow
#print axioms IndependentR05.symm_bound
#print axioms IndependentR05.res_le_two
#print axioms IndependentR05.density_scale
#print axioms IndependentR05.symm_scale
#print axioms IndependentR05.rounding_bound
#print axioms IndependentR05.sieve_bound
#print axioms IndependentR05.sieve_band
#print axioms IndependentR05.reciprocal_mono
#print axioms IndependentR05.reciprocal_union
#print axioms IndependentR05.reciprocal_cover
#print axioms IndependentR05.finite_cover
#print axioms IndependentR05.reverse_mass
#print axioms IndependentR05.prefix_integer
#print axioms IndependentR05.prefix_mass

end OeisA245212
