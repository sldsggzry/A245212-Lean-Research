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


/-! Independent-R01: a variable-modulus projection of arbitrary unitary blocks. -/
namespace IndependentR01
def C (m : ℕ) : ℤ := ∏ p ∈ m.primeFactors, (1 - (p : ℤ))
def Q (b : ℕ) : ℤ := P b / (Int.gcd (P b) (S b) : ℤ)
def Clock (m : ℕ) (d : ℤ) : Prop :=
  ∀ p ∈ m.primeFactors, d ∣ Q (p ^ m.factorization p)

theorem c_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    C (a*b) = C a * C b := by
  unfold C
  rw [primeFactors_mul ha.ne' hb.ne', Finset.prod_union hc.disjoint_primeFactors]

theorem c_pp {p e : ℕ} (hp : p.Prime) (he : 0 < e) : C (p^e) = 1 - (p:ℤ) := by
  simp only [C, primeFactors_prime_pow he.ne' hp, Finset.prod_singleton]

theorem clock_left {a b : ℕ} {d : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (h : Clock (a*b) d) : Clock a d := by
  intro p hp
  have hpb : ¬p ∣ b := by
    intro hh
    exact Finset.disjoint_left.mp hc.disjoint_primeFactors hp
      (mem_primeFactors.mpr ⟨(mem_primeFactors.mp hp).1, hh, hb.ne'⟩)
  have hmem : p ∈ (a*b).primeFactors := by
    rw [primeFactors_mul ha.ne' hb.ne']
    exact Finset.mem_union.mpr (.inl hp)
  have hh := h p hmem
  rwa [factorization_mul_apply_of_coprime hc, factorization_eq_zero_of_not_dvd hpb,
    add_zero] at hh

theorem local_line {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (1 - (p:ℤ)) * F (p^e) = S (p^e) - (p:ℤ)*P (p^e) := by
  have h := L_pp hp e
  unfold L H at h
  linarith only [h]

theorem split {m : ℕ} {d : ℤ} (hm : 1 < m) (h : Clock m d) :
    ∃ g X Y Z : ℤ, g ≠ 0 ∧ P m = g * X ∧ C m * F m = g * Y ∧ S m = g * Z ∧
       d ^ m.primeFactors.card ∣ X ∧ IsCoprime d Z ∧ Y ≡ Z [ZMOD d] := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e hp he =>
    have hd := h p (by rw [primeFactors_prime_pow he.ne' hp]; simp)
    rw [hp.factorization_pow, Finsupp.single_eq_same] at hd
    let b := p^e
    let g : ℤ := Int.gcd (P b) (S b)
    let X := P b / g
    let Z := S b / g
    have hP : 0 < P b := by
      unfold b
      rw [P_pp hp]
      have := hp.pos
      positivity
    have hg := Int.gcd_pos_of_ne_zero_left (S b) hP.ne'
    have hx : g * X = P b := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
    have hz : g * Z = S b := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
    have hcop : IsCoprime X Z :=
      Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg)
    refine ⟨g, X, Z - p*X, Z, by unfold g; positivity, hx.symm, ?_, hz.symm, ?_,
      hcop.of_isCoprime_of_dvd_left hd, ?_⟩
    · rw [c_pp hp he, local_line hp]
      rw [mul_sub, mul_left_comm g (p:ℤ), hz, hx]
    · rw [primeFactors_prime_pow he.ne' hp, Finset.card_singleton, pow_one]
      exact hd
    · rw [Int.modEq_iff_dvd, sub_sub_cancel]
      exact dvd_mul_of_dvd_right hd _
  | coprime a b ha hb hc ia ib =>
    obtain ⟨g, x, y, z, hg, hx, hy, hz, hd, hu, he⟩ :=
      ia ha (clock_left (by omega) (by omega) hc h)
    obtain ⟨G, X, Y, Z, hG, hX, hY, hZ, hD, hU, hE⟩ :=
      ib hb (clock_left (by omega) (by omega) hc.symm (mul_comm a b ▸ h))
    refine ⟨g * G, x * X, y * Y, z * Z, mul_ne_zero hg hG, ?_, ?_, ?_, ?_,
      hu.mul_right hU, he.mul hE⟩
    · rw [P_mul hc, hx, hX]; ring
    · rw [c_mul (by omega) (by omega) hc, F_mul hc, mul_mul_mul_comm (C a), hy, hY]; ring
    · rw [S_mul hc, hz, hZ]; ring
    · rw [primeFactors_mul (by omega) (by omega), Finset.card_union_of_disjoint
        hc.disjoint_primeFactors, pow_add]
      exact mul_dvd_mul hd hD

theorem hit_eq {n : ℕ} (hn : 0 < n) (hit : a n = (σ 1 n : ℤ)) :
    2 * P n = F n + S n := by
  have hd : D n = 0 := sub_eq_zero.mpr hit
  rw [D_eq hn] at hd
  linarith only [hd]

/-- Projection of a whole unitary block. The modulus may be chosen after n is given. -/
theorem projection {m b : ℕ} {d : ℤ} (hm : 1 < m) (hb : 0 < b) (hc : b.Coprime m)
    (h : Clock m d) (hit : a (b*m) = (σ 1 (b*m) : ℤ)) :
    d ∣ F b + C m * S b := by
  obtain ⟨g, X, Y, Z, hg, hx, hy, hz, hd, hu, he⟩ := split hm h
  have head := hit_eq (by positivity) hit
  rw [P_mul hc, F_mul hc, S_mul hc] at head
  have eq : F b * Y + C m * S b * Z = 2 * C m * P b * X := by
    apply mul_left_cancel₀ hg
    calc
      _ = C m * (F b * F m + S b * S m) := by
        rw [hz]; linarith only [congrArg (fun t : ℤ => F b * t) hy]
      _ = _ := by rw [← head, hx]; ring
  have hcard : 0 < m.primeFactors.card := by
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact Finset.card_pos.mpr ⟨p, mem_primeFactors.mpr ⟨hp, hpm, by omega⟩⟩
  have hdX : d ∣ X := (dvd_pow_self d hcard.ne').trans hd
  apply hu.dvd_of_dvd_mul_right
  rw [add_mul]
  exact ((he.mul_left (F b)).add_right (C m * S b * Z)).dvd_iff.mp
    (by rw [eq]; exact dvd_mul_of_dvd_right hdX _)

theorem support {n : ℕ} {d : ℤ} (hn : 1 < n) (h : Clock n d)
    (hit : a n = (σ 1 n : ℤ)) : d ∣ 1 + C n := by
  have hx := projection hn Nat.one_pos (Nat.coprime_one_left n) h (by simpa using hit)
  have hF : F 1 = 1 := by simp [F, P]
  have hS : S 1 = 1 := by simp [S]
  rwa [hF, hS, mul_one] at hx

theorem drop_one {m p e : ℕ} {d : ℤ} (hm : 1 < m) (hp : p.Prime)
    (he : 0 < e) (hc : p.Coprime m) (h : Clock m d)
    (hit : a (p^e*m) = (σ 1 (p^e*m) : ℤ)) :
    d ∣ (1 + C (p^e*m)) * S (p^e) - (p:ℤ) * P (p^e) := by
  have h0 := projection hm (pow_pos hp.pos e) (hc.pow_left e) h hit
  rw [c_mul (pow_pos hp.pos e) (by omega) (hc.pow_left e), c_pp hp he]
  have hx : ((1:ℤ)-p)*(F (p^e)+C m*S (p^e)) =
      (1 + (1-(p:ℤ)) * C m) * S (p^e) - (p:ℤ) * P (p^e) := by
    rw [mul_add, local_line hp]; ring
  rw [← hx]
  exact dvd_mul_of_dvd_right h0 _

def OddOrder (d z : ℤ) : Prop := ∃ u : ℕ, Odd u ∧ z^u ≡ 1 [ZMOD d]

theorem oo_one (d : ℤ) : OddOrder d 1 :=
  ⟨1, by decide, by rw [pow_one]⟩

theorem oo_mul {d z w : ℤ} (hz : OddOrder d z) (hw : OddOrder d w) :
    OddOrder d (z*w) := by
  obtain ⟨u, hu, h⟩ := hz
  obtain ⟨v, hv, k⟩ := hw
  refine ⟨u*v, hu.mul hv, ?_⟩
  rw [mul_pow, pow_mul, Nat.mul_comm, pow_mul]
  simpa only [one_pow, mul_one] using (h.pow v).mul (k.pow u)

theorem oo_congr {d z w : ℤ} (hz : OddOrder d z) (h : z ≡ w [ZMOD d]) :
    OddOrder d w := by
  obtain ⟨u, hu, k⟩ := hz
  exact ⟨u, hu, (h.symm.pow u).trans k⟩

theorem oo_C {m : ℕ} {d : ℤ}
    (h : ∀ p ∈ m.primeFactors, OddOrder d (1-(p:ℤ))) : OddOrder d (C m) :=
  Finset.prod_induction _ (OddOrder d) (fun _ _ ha hb => oo_mul ha hb) (oo_one d) h

theorem odd_separation {d z w : ℤ} (hd : 2 < d) (hz : OddOrder d z)
    (hw : OddOrder d w) : ¬d ∣ z+w := by
  intro he
  have h : z ≡ -w [ZMOD d] := by
    symm
    rw [Int.modEq_iff_dvd, sub_neg_eq_add]
    exact he
  obtain ⟨u, hu, h⟩ := oo_congr hz h
  obtain ⟨v, hv, k⟩ := hw
  have h1 : (-w)^(u*v) ≡ 1 [ZMOD d] := by
    rw [pow_mul]
    simpa only [one_pow] using (h.pow v)
  have h2 : w^(u*v) ≡ 1 [ZMOD d] := by
    rw [Nat.mul_comm, pow_mul]
    simpa only [one_pow] using (k.pow u)
  rw [← neg_one_mul w, mul_pow, (hu.mul hv).neg_one_pow, neg_one_mul] at h1
  have hc : (-1:ℤ) ≡ 1 [ZMOD d] := h2.neg.symm.trans h1
  have h2d : d ∣ (2:ℤ) := by simpa using hc.dvd
  have := Int.le_of_dvd (by decide) h2d
  omega

/-- All sizes of support at once, with a modulus allowed to depend on the input.
The two congruence hypotheses concern only b and the prime-power pattern of m. -/
theorem exclude_block {m b : ℕ} {d : ℤ} (hm : 1 < m) (hb : 0 < b)
    (hc : b.Coprime m) (hd : 2 < d) (h : Clock m d)
    (hs : ∀ p ∈ m.primeFactors, OddOrder d (1-(p:ℤ)))
    (hf : OddOrder d (F b)) (hz : OddOrder d (S b)) :
    a (b*m) ≠ (σ 1 (b*m) : ℤ) :=
  fun hit => odd_separation hd hf (oo_mul (oo_C hs) hz) (projection hm hb hc h hit)

theorem exclude_whole {n : ℕ} {d : ℤ} (hn : 1 < n) (hd : 2 < d)
    (h : Clock n d) (hs : ∀ p ∈ n.primeFactors, OddOrder d (1-(p:ℤ))) :
    a n ≠ (σ 1 n : ℤ) :=
  fun hit => odd_separation hd (oo_one d) (oo_C hs) (support hn h hit)

theorem clock_unit {b : ℕ} {d : ℤ} (hp : d ∣ P b) (hs : IsCoprime d (S b)) :
    d ∣ Q b := by
  have h := hs.of_isCoprime_of_dvd_right (Int.gcd_dvd_right (P b) (S b))
  apply h.dvd_of_dvd_mul_left
  rw [Q, Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)]
  exact hp

theorem clock_one {b : ℕ} {d : ℤ} (hp : d ∣ P b) (hs : S b ≡ 1 [ZMOD d]) :
    d ∣ Q b := by
  apply clock_unit hp
  obtain ⟨u, hu⟩ := hs.dvd
  exact ⟨u, 1, by linarith⟩

theorem S_even {p : ℕ} {d : ℤ} (hp : p.Prime) (hc : (p:ℤ) ≡ -1 [ZMOD d])
    {e : ℕ} (he : Even e) : S (p^e) ≡ 1 [ZMOD d] := by
  obtain ⟨j, rfl⟩ := he
  induction j with
  | zero => simp [S]
  | succ j ih =>
    rw [show (j+1)+(j+1)=j+j+1+1 by omega, S_step hp, S_step hp]
    have ev : Even (j+j+1+1) := ⟨j+1, by omega⟩
    have od : Odd (j+j+1) := ⟨j, by omega⟩
    simpa only [od.neg_one_pow, ev.neg_one_pow, add_neg_cancel, zero_add] using
      (ih.add (hc.pow (j+j+1))).add (hc.pow (j+j+1+1))

theorem S_zero_class {p : ℕ} {d : ℤ} (hp : p.Prime) (hc : d ∣ (p:ℤ))
    (e : ℕ) : S (p^e) ≡ 1 [ZMOD d] := by
  induction e with
  | zero => simp [S]
  | succ e ih =>
    rw [S_step hp]
    have h : (p:ℤ)^(e+1) ≡ 0 [ZMOD d] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_pow hc (by omega))
    simpa using ih.add h

theorem cop_of_one {x d : ℤ} (h : x ≡ 1 [ZMOD d]) : IsCoprime d x := by
  obtain ⟨u, hu⟩ := h.dvd
  exact ⟨u, 1, by linarith⟩

theorem drop_prime_power {m p e t : ℕ} (hm : 1 < m) (hp : p.Prime)
    (he : 0 < e) (hc : p.Coprime m) (h : Clock m ((p:ℤ)^t))
    (hit : a (p^e*m) = (σ 1 (p^e*m) : ℤ)) :
    (p:ℤ)^t ∣ 1 + C (p^e*m) ↔ (p:ℤ)^t ∣ (p:ℤ)^(e+1) * ((e:ℤ)+1) := by
  have hd := drop_one hm hp he hc h hit
  rw [P_pp hp, ← mul_assoc, ← _root_.pow_succ' (p:ℤ) e] at hd
  have hEq := (Int.modEq_iff_dvd.mpr hd).dvd_iff
  have hS : IsCoprime ((p:ℤ)^t) (S (p^e)) :=
    (cop_of_one (S_zero_class hp (dvd_refl (p:ℤ)) e)).pow_left
  exact ⟨fun h0 => hEq.mpr (dvd_mul_of_dvd_left h0 _),
    fun h0 => hS.dvd_of_dvd_mul_right (hEq.mp h0)⟩

theorem lifted_exact {m p e : ℕ} (hm : 1 < m) (hp : p.Prime)
    (he : 0 < e) (hc : p.Coprime m) (h : Clock m ((p:ℤ)^(e+2)))
    (hu : ¬p ∣ e+1) (hit : a (p^e*m) = (σ 1 (p^e*m) : ℤ)) :
    (p:ℤ)^(e+1) ∣ 1 + C (p^e*m) ∧ ¬(p:ℤ)^(e+2) ∣ 1 + C (p^e*m) := by
  have h1 : Clock m ((p:ℤ)^(e+1)) := fun q hq =>
    (pow_dvd_pow (p:ℤ) (by omega : e+1 ≤ e+2)).trans (h q hq)
  constructor
  · rw [drop_prime_power hm hp he hc h1 hit]
    exact dvd_mul_right _ _
  · rw [drop_prime_power hm hp he hc h hit, pow_succ (p:ℤ) (e+1)]
    have h0 : (p:ℤ)^(e+1) ≠ 0 := by have := hp.pos; positivity
    intro hh
    have : (p:ℤ) ∣ (e:ℤ)+1 := (mul_dvd_mul_iff_left h0).mp hh
    exact hu (by exact_mod_cast this)

/-- A concrete family with no fixed bound on the number of primes or the modulus. -/
def Mirror (m : ℕ) (d : ℤ) : Prop :=
  ∀ p ∈ m.primeFactors, d ∣ (p:ℤ) ∨
    ((p:ℤ) ≡ -1 [ZMOD d] ∧ Even (m.factorization p) ∧
     d ∣ ((m.factorization p:ℤ)+1))

theorem mirror_data {m : ℕ} {d : ℤ} (hd : OddOrder d 2) (h : Mirror m d) :
    Clock m d ∧ ∀ p ∈ m.primeFactors, OddOrder d (1-(p:ℤ)) := by
  suffices H : ∀ p ∈ m.primeFactors, d ∣ Q (p ^ m.factorization p) ∧
      OddOrder d (1-(p:ℤ)) from ⟨fun p hp => (H p hp).1, fun p hp => (H p hp).2⟩
  intro p hp
  obtain ⟨hpr, hpm, hm⟩ := mem_primeFactors.mp hp
  rcases h p hp with h0 | ⟨h1, he, ht⟩
  · constructor
    · apply clock_one _ (S_zero_class hpr h0 _)
      rw [P_pp hpr]
      have hpos : m.factorization p ≠ 0 := by
        simpa [Nat.support_factorization] using (Finsupp.mem_support_iff.mp
          (show p ∈ m.factorization.support from by simpa using hp))
      exact dvd_mul_of_dvd_left (dvd_pow h0 hpos) _
    · apply oo_congr (oo_one d)
      simpa only [sub_zero] using (Int.modEq_zero_iff_dvd.mpr h0).symm.sub_left 1
  · constructor
    · apply clock_one _ (S_even hpr h1 he)
      rw [P_pp hpr]
      exact dvd_mul_of_dvd_right ht _
    · apply oo_congr hd
      simpa using (h1.sub_left 1).symm

theorem mirror_exclusion {m : ℕ} {d : ℤ} (hm : 1 < m) (hd : 2 < d)
    (ho : OddOrder d 2) (h : Mirror m d) : a m ≠ (σ 1 m : ℤ) := by
  obtain ⟨h1, h2⟩ := mirror_data ho h
  exact exclude_whole hm hd h1 h2

theorem mirror_even_exclusion {m k : ℕ} {d : ℤ} (hm : 1 < m) (hm2 : Odd m) (hd : 2 < d)
    (ho : OddOrder d 2) (h : Mirror m d) (hk : d ∣ (k:ℤ))
    (ht : (2:ℤ)^k ≡ 1 [ZMOD d]) : a (2^k*m) ≠ (σ 1 (2^k*m) : ℤ) := by
  obtain ⟨h1, h2⟩ := mirror_data ho h
  apply exclude_block hm (by positivity) ((coprime_two_left.mpr hm2).pow_left k) hd h1 h2
  · apply oo_congr (oo_one d)
    symm
    rw [F_two, Int.modEq_iff_dvd]
    refine ⟨-(k:ℤ) * 2^(k+1) / d, ?_⟩
    rw [Int.mul_ediv_cancel' (dvd_mul_of_dvd_left (dvd_neg.mpr hk) _)]
    ring
  · apply oo_congr (oo_one d)
    rw [S_two, pow_succ]
    simpa using ((ht.mul_right 2).sub_right 1).symm

def R (m : ℕ) : ℤ := ∏ p ∈ m.primeFactors, (p:ℤ)
def A (m : ℕ) : ℤ := ∏ p ∈ m.primeFactors, ((p:ℤ)-1)
def Axis (U : ℕ → ℤ) (m : ℕ) (d : ℤ) : Prop :=
  ∀ p ∈ m.primeFactors, let b := p ^ m.factorization p
                        d ∣ U b / (Int.gcd (U b) (P b) : ℤ)
def Mult (U : ℕ → ℤ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → U (a*b) = U a * U b

theorem r_mul : Mult R := by
  intro a b ha hb hc
  unfold R
  rw [primeFactors_mul ha.ne' hb.ne', Finset.prod_union hc.disjoint_primeFactors]

theorem a_mul : Mult A := by
  intro a b ha hb hc
  unfold A
  rw [primeFactors_mul ha.ne' hb.ne', Finset.prod_union hc.disjoint_primeFactors]

theorem axis_left {a b : ℕ} {d : ℤ} {U : ℕ → ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (h : Axis U (a*b) d) : Axis U a d := by
  intro p hp
  have hpb : ¬p ∣ b := by
    intro hh
    exact Finset.disjoint_left.mp hc.disjoint_primeFactors hp
      (mem_primeFactors.mpr ⟨(mem_primeFactors.mp hp).1, hh, hb.ne'⟩)
  have hmem : p ∈ (a*b).primeFactors := by
    rw [primeFactors_mul ha.ne' hb.ne']
    exact Finset.mem_union.mpr (.inl hp)
  have hh := h p hmem
  rwa [factorization_mul_apply_of_coprime hc, factorization_eq_zero_of_not_dvd hpb,
    add_zero] at hh

theorem shadow {m : ℕ} {d : ℤ} {U V : ℕ → ℤ}
    (mu : Mult U) (mv : Mult V)
    (line : ∀ p e : ℕ, p.Prime → 0 < e → ∃ c : ℤ,
      V (p^e) = (p:ℤ) * P (p^e) - c * U (p^e))
    (hm : 1 < m) (h : Axis U m d) :
    ∃ g X Y Z : ℤ, g ≠ 0 ∧ U m = g * X ∧ V m = g * Y ∧ P m = g * Z ∧
       d ^ m.primeFactors.card ∣ X ∧ IsCoprime d Z ∧ Y ≡ R m * Z [ZMOD d] := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e hp he =>
    have hd := h p (by rw [primeFactors_prime_pow he.ne' hp]; simp)
    rw [hp.factorization_pow, Finsupp.single_eq_same] at hd
    let b := p^e
    let g : ℤ := Int.gcd (U b) (P b)
    let X := U b / g
    let Z := P b / g
    have hP : 0 < P b := by
      unfold b
      rw [P_pp hp]
      have := hp.pos
      positivity
    have hg := Int.gcd_pos_of_ne_zero_right (U b) hP.ne'
    have hx : g * X = U b := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
    have hz : g * Z = P b := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
    have hcop : IsCoprime X Z :=
      Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg)
    obtain ⟨c, hline⟩ := line p e hp he
    refine ⟨g, X, p*Z - c*X, Z, by unfold g; positivity, hx.symm, ?_, hz.symm, ?_,
      hcop.of_isCoprime_of_dvd_left hd, ?_⟩
    · rw [hline, mul_sub, mul_left_comm g (p:ℤ), mul_left_comm g c, hz, hx]
    · rw [primeFactors_prime_pow he.ne' hp, Finset.card_singleton, pow_one]
      exact hd
    · rw [R, primeFactors_prime_pow he.ne' hp, Finset.prod_singleton,
        Int.modEq_iff_dvd, sub_sub_cancel]
      exact dvd_mul_of_dvd_right hd _
  | coprime a b ha hb hc ia ib =>
    obtain ⟨g, x, y, z, hg, hx, hy, hz, hd, hu, he⟩ :=
      ia ha (axis_left (by omega) (by omega) hc h)
    obtain ⟨G, X, Y, Z, hG, hX, hY, hZ, hD, hU, hE⟩ :=
      ib hb (axis_left (by omega) (by omega) hc.symm (mul_comm a b ▸ h))
    refine ⟨g * G, x * X, y * Y, z * Z, mul_ne_zero hg hG, ?_, ?_, ?_, ?_,
      hu.mul_right hU, ?_⟩
    · rw [mu _ _ (by omega) (by omega) hc, hx, hX]; ring
    · rw [mv _ _ (by omega) (by omega) hc, hy, hY]; ring
    · rw [P_mul hc, hz, hZ]; ring
    · rw [primeFactors_mul (by omega) (by omega), Finset.card_union_of_disjoint
        hc.disjoint_primeFactors, pow_add]
      exact mul_dvd_mul hd hD
    · rw [r_mul _ _ (by omega) (by omega) hc, mul_mul_mul_comm (R a)]
      exact he.mul hE

theorem projected_axis {m : ℕ} {d α β γ : ℤ} {U V : ℕ → ℤ}
    (mu : Mult U) (mv : Mult V)
    (line : ∀ p e : ℕ, p.Prime → 0 < e → ∃ c : ℤ,
      V (p^e) = (p:ℤ) * P (p^e) - c * U (p^e))
    (hm : 1 < m) (h : Axis U m d)
    (link : α * P m = β * U m + γ * V m) :
    d ∣ α - γ * R m := by
  obtain ⟨g, X, Y, Z, hg, hx, hy, hz, hd, hu, he⟩ := shadow mu mv line hm h
  have eq : α * Z - γ * Y = β * X := by
    rw [hz, hx, hy] at link
    apply mul_left_cancel₀ hg
    linarith only [link]
  have hcard : 0 < m.primeFactors.card := by
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact Finset.card_pos.mpr ⟨p, mem_primeFactors.mpr ⟨hp, hpm, by omega⟩⟩
  have hdX : d ∣ X := (dvd_pow_self d hcard.ne').trans hd
  apply hu.dvd_of_dvd_mul_right
  rw [sub_mul, mul_assoc γ]
  exact ((he.mul_left γ).sub_left (α * Z)).dvd_iff.mp
    (by rw [eq]; exact dvd_mul_of_dvd_right hdX _)

theorem axis_F {m b : ℕ} {d : ℤ} (hm : 1 < m) (hb : 0 < b) (hc : b.Coprime m)
    (h : Axis F m d) (hit : a (b*m) = (σ 1 (b*m) : ℤ)) :
    d ∣ 2 * P b - S b * R m := by
  have head := hit_eq (by positivity) hit
  rw [P_mul hc, F_mul hc, S_mul hc, ← mul_assoc] at head
  apply projected_axis (V := S) (β := F b) (fun _ _ _ _ h => F_mul h)
    (fun _ _ _ _ h => S_mul h) _ hm h head
  intro p e hp _
  refine ⟨(p:ℤ)-1, ?_⟩
  linarith only [local_line hp e]

theorem axis_S {m b : ℕ} {d : ℤ} (hm : 1 < m) (hb : 0 < b) (hc : b.Coprime m)
    (h : Axis S m d) (hit : a (b*m) = (σ 1 (b*m) : ℤ)) :
    d ∣ 2 * A m * P b - F b * R m := by
  have head := hit_eq (by positivity) hit
  rw [P_mul hc, F_mul hc, S_mul hc] at head
  refine projected_axis (V := fun n => A n * F n) (β := A m * S b)
    (fun _ _ _ _ h => S_mul h) ?_ ?_ hm h ?_
  · intro x y hx hy hxy
    dsimp only
    rw [a_mul x y hx hy hxy, F_mul hxy]; ring
  · intro p e hp he
    refine ⟨1, ?_⟩
    simp only [A, primeFactors_prime_pow he.ne' hp, Finset.prod_singleton]
    linarith only [local_line hp e]
  · linarith only [congrArg (fun z : ℤ => A m * z) head]

theorem three_axes {n : ℕ} (hn : 1 < n) (hit : a n = (σ 1 n : ℤ)) (d : ℤ) :
    (Clock n d → d ∣ 1 + C n) ∧
    (Axis F n d → d ∣ 2 - R n) ∧
    (Axis S n d → d ∣ 2 * A n - R n) := by
  have hP : P 1 = 1 := by simp [P]
  have hF : F 1 = 1 := by simp [F,P]
  have hS : S 1 = 1 := by simp [S]
  refine ⟨fun h => support hn h hit, fun h => ?_, fun h => ?_⟩
  · have t := axis_F hn Nat.one_pos (Nat.coprime_one_left n) h (by simpa using hit)
    simpa only [hP, hS, mul_one, one_mul] using t
  · have t := axis_S hn Nat.one_pos (Nat.coprime_one_left n) h (by simpa using hit)
    simpa only [hP, hF, mul_one, one_mul] using t

/- Fermat calculation adapted from the supplied R20 proof. -/

theorem binom20 {p:ℕ} (hp:p.Prime) (q:ℕ) :
    (p:ℤ)∣(q:ℤ)^p-q := by
  induction q with
  | zero => rw [Nat.cast_zero,zero_pow hp.ne_zero];simp
  | succ q ih =>
    have he:=add_pow (q:ℤ) 1 p
    simp only [one_pow,mul_one] at he
    rw [Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,mul_one] at he
    have h0 : 0∈Finset.range p:=Finset.mem_range.mpr hp.pos
    have h1:=Finset.add_sum_erase (Finset.range p) (fun i=>(q:ℤ)^i*p.choose i) h0
    rw [Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one] at h1
    have hd : (p:ℤ)∣∑ i∈(Finset.range p).erase 0,(q:ℤ)^i*p.choose i:=by
      apply Finset.dvd_sum;intro i hi
      obtain ⟨hne,hi⟩:=Finset.mem_erase.mp hi
      have hl:=Finset.mem_range.mp hi
      have hh : p∣p.choose i*i := by
        have ht:=Nat.add_one_mul_choose_eq (p-1) (i-1)
        rw [Nat.sub_add_cancel hp.pos,Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)] at ht
        rw [←ht];exact dvd_mul_right _ _
      have ht:=(hp.dvd_mul.mp hh).resolve_right (fun h=>hl.not_ge
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h))
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr ht) _
    rw [Nat.cast_succ,he,←h1]
    obtain ⟨r,hr⟩:=dvd_add ih hd
    exact ⟨r,by linarith only [hr]⟩

theorem fermat20 {p q:ℕ} (hp:p.Prime) (hc:p.Coprime q) :
    (q:ℤ)^(p-1) ≡ 1 [ZMOD (p:ℤ)] := by
  have hh:=binom20 hp q
  have h1 : (p:ℤ)∣((q:ℤ)^(p-1)-1)*q:=by
    rw [sub_mul,one_mul,←pow_succ,Nat.sub_add_cancel hp.pos];exact hh
  exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr (hc.isCoprime.dvd_of_dvd_mul_right h1))




theorem cop_not_dvd {l : ℕ} {x : ℤ} (hl : l.Prime) (h : ¬(l:ℤ) ∣ x) :
    IsCoprime (l:ℤ) x := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
  exact (hl.coprime_iff_not_dvd.mpr (by rwa [← Int.natCast_dvd])).gcd_eq_one

theorem geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℤ)-1)*S (p^e) = (p:ℤ)^(e+1)-1 := by
  induction e with
  | zero => simp [S]
  | succ e ih =>
    rw [S_step hp, pow_succ (p:ℤ) (e+1)]
    linarith only [ih]

theorem one_form {p : ℕ} {d : ℤ} (hp : p.Prime)
    (hc : (p:ℤ) ≡ 1 [ZMOD d]) (e : ℕ) :
    S (p^e) ≡ ((e:ℤ)+1) [ZMOD d] ∧
    2*F (p^e) ≡ ((e:ℤ)+1)*((e:ℤ)+2) [ZMOD d] := by
  induction e with
  | zero => simp [S, F, P]
  | succ e ih =>
    have hq : (p:ℤ)^(e+1) ≡ 1 [ZMOD d] := by simpa using hc.pow (e+1)
    constructor
    · rw [S_step hp, Nat.cast_succ]
      exact ih.1.add hq
    · rw [F_step hp, mul_add, P_pp hp, Nat.cast_succ]
      apply (ih.2.add ((hq.mul_right ((e:ℤ)+1+1)).mul_left 2)).trans
      convert Int.ModEq.refl _ using 1
      ring

theorem period_pow {l p a : ℕ} (hl : l.Prime) (hc : l.Coprime p)
    (h : l*(l-1) ∣ a) : (p:ℤ)^a ≡ 1 [ZMOD (l:ℤ)] := by
  obtain ⟨t, rfl⟩ := (dvd_mul_left (l-1) l).trans h
  rw [pow_mul]
  simpa using (fermat20 hl hc).pow t

theorem zero_pair {l p e : ℕ} (hl : l.Prime) (ho : Odd l) (hp : p.Prime)
    (hc : l.Coprime p) (h : l*(l-1) ∣ e+1) :
    (l:ℤ) ∣ S (p^e) ∧ (l:ℤ) ∣ F (p^e) := by
  have ht : (l:ℤ) ∣ (e:ℤ)+1 := by
    exact_mod_cast (dvd_mul_right l (l-1)).trans h
  by_cases hk : (l:ℤ) ∣ (p:ℤ)-1
  · obtain ⟨hs,hf⟩ := one_form hp (Int.modEq_iff_dvd.mpr hk).symm e
    have h2 : IsCoprime (l:ℤ) 2 := by
      exact_mod_cast (Nat.coprime_two_right.mpr ho).isCoprime
    exact ⟨hs.dvd_iff.mpr ht, h2.dvd_of_dvd_mul_left
      (hf.dvd_iff.mpr (dvd_mul_of_dvd_left ht _))⟩
  · have hu := cop_not_dvd hl hk
    have hs : (l:ℤ) ∣ S (p^e) := by
      apply hu.dvd_of_dvd_mul_left
      rw [geom hp]
      exact (period_pow hl hc h).symm.dvd
    refine ⟨hs, hu.dvd_of_dvd_mul_left ?_⟩
    rw [show ((p:ℤ)-1)*F (p^e) = (p:ℤ)*P (p^e)-S (p^e) by
      linarith only [local_line hp e], P_pp hp]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ht _) _) hs

theorem neutral_pair {l p e : ℕ} (hl : l.Prime) (ho : Odd l) (hp : p.Prime)
    (hc : l.Coprime p) (h : l*(l-1) ∣ e) :
    S (p^e) ≡ 1 [ZMOD (l:ℤ)] ∧ F (p^e) ≡ 1 [ZMOD (l:ℤ)] := by
  cases e with
  | zero => simp [S, F, P]
  | succ e =>
    obtain ⟨hs,hf⟩ := zero_pair hl ho hp hc h
    have ht : (l:ℤ) ∣ (e:ℤ)+1 := by exact_mod_cast (dvd_mul_right l (l-1)).trans h
    have ha : ((e:ℤ)+1+1) ≡ 1 [ZMOD (l:ℤ)] := by
      simpa using (Int.modEq_zero_iff_dvd.mpr ht).add_right 1
    rw [S_step hp, F_step hp, P_pp hp, Nat.cast_succ]
    exact ⟨by simpa using (Int.modEq_zero_iff_dvd.mpr hs).add (period_pow hl hc h),
      by simpa using (Int.modEq_zero_iff_dvd.mpr hf).add ((period_pow hl hc h).mul ha)⟩

theorem shifted_pair {l p e : ℕ} (hl : l.Prime) (ho : Odd l) (hp : p.Prime)
    (hc : l.Coprime p) (h : l*(l-1) ∣ e+2) :
    IsCoprime (l:ℤ) (S (p^e)) ∧ (l:ℤ) ∣ F (p^e) := by
  obtain ⟨hs,hf⟩ := zero_pair hl ho hp hc (e := e+1) h
  rw [S_step hp] at hs
  rw [F_step hp, P_pp hp, Nat.cast_succ] at hf
  have ht : (l:ℤ) ∣ (e:ℤ)+1+1 := by
    exact_mod_cast (show l ∣ e+1+1 from (dvd_mul_right l (l-1)).trans h)
  constructor
  · apply cop_not_dvd hl
    intro hd
    have hz : (l:ℤ) ∣ (p:ℤ)^(e+1) :=
      (dvd_add_right hd).mp hs
    have hnp : l ∣ p^(e+1) := by exact_mod_cast hz
    exact (hl.coprime_iff_not_dvd.mp hc) (hl.dvd_of_dvd_pow hnp)
  · exact (dvd_add_left (dvd_mul_of_dvd_right ht _)).mp hf

/-- Residues stable under arbitrary products. Either F vanishes, or S/F belongs
to the odd-order subgroup; S must be a unit. -/
def Safe (l n : ℕ) : Prop :=
  IsCoprime (l:ℤ) (S n) ∧
  ((l:ℤ) ∣ F n ∨ ∃ u : ℤ, OddOrder l u ∧ u * F n ≡ S n [ZMOD (l:ℤ)])

theorem safe_mul {l a b : ℕ} (hc : a.Coprime b) (ha : Safe l a) (hb : Safe l b) :
    Safe l (a*b) := by
  unfold Safe
  rw [S_mul hc, F_mul hc]
  refine ⟨ha.1.mul_right hb.1, ?_⟩
  rcases ha.2 with h | ⟨u,hu,htu⟩
  · exact .inl (dvd_mul_of_dvd_left h _)
  rcases hb.2 with h | ⟨v,hv,htv⟩
  · exact .inl (dvd_mul_of_dvd_right h _)
  exact .inr ⟨u*v, oo_mul hu hv, by rw [mul_mul_mul_comm u]; exact htu.mul htv⟩

theorem safe_all {l n : ℕ} (hn : 0 < n)
    (h : ∀ p ∈ n.primeFactors, Safe l (p ^ n.factorization p)) : Safe l n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    refine ⟨by simpa [S] using (isCoprime_one_right (x:=(l:ℤ))), .inr ⟨1,oo_one _, by simp [S,F,P]⟩⟩
  | prime_pow p e hp he =>
    have hh := h p (by rw [primeFactors_prime_pow he.ne' hp]; simp)
    rwa [hp.factorization_pow, Finsupp.single_eq_same] at hh
  | coprime a b ha hb hc ia ib =>
    apply safe_mul hc
    · refine ia (by omega) ?_
      intro p hp
      have hh := h p (by rw [primeFactors_mul (by omega) (by omega)]; exact mem_union.mpr (.inl hp))
      have hnp : ¬p ∣ b := fun hd => disjoint_left.mp hc.disjoint_primeFactors hp
        (mem_primeFactors.mpr ⟨(mem_primeFactors.mp hp).1, hd, by omega⟩)
      rwa [factorization_mul_apply_of_coprime hc, factorization_eq_zero_of_not_dvd hnp,
        add_zero] at hh
    · refine ib (by omega) ?_
      intro p hp
      have hh := h p (by rw [primeFactors_mul (by omega) (by omega)]; exact mem_union.mpr (.inr hp))
      have hnp : ¬p ∣ a := fun hd => disjoint_left.mp hc.disjoint_primeFactors
        (mem_primeFactors.mpr ⟨(mem_primeFactors.mp hp).1, hd, by omega⟩) hp
      rwa [factorization_mul_apply_of_coprime hc, factorization_eq_zero_of_not_dvd hnp,
        zero_add] at hh

theorem safe_neutral {l p e : ℕ} (hl : l.Prime) (ho : Odd l) (hp : p.Prime)
    (hc : l.Coprime p) (h : l*(l-1) ∣ e) : Safe l (p^e) := by
  obtain ⟨hs,hf⟩ := neutral_pair hl ho hp hc h
  exact ⟨cop_of_one hs, .inr ⟨1,oo_one _,by rw [one_mul]; exact hf.trans hs.symm⟩⟩

theorem safe_self {l : ℕ} (hl : l.Prime) (e : ℕ) : Safe l (l^e) := by
  have he := S_zero_class hl (dvd_refl (l:ℤ)) e
  refine ⟨cop_of_one he, .inr ⟨1,oo_one _,?_⟩⟩
  rw [one_mul, Int.modEq_iff_dvd]
  exact ⟨P (l^e) - F (l^e), by linarith only [local_line hl e]⟩

theorem safe_active {l p e : ℕ} (hp : p.Prime) (h : l ∣ e+1)
    (hs : IsCoprime (l:ℤ) (S (p^e))) (hord : OddOrder l (1-(p:ℤ))) :
    Safe l (p^e) := by
  refine ⟨hs, .inr ⟨1-(p:ℤ),hord,?_⟩⟩
  rw [Int.modEq_iff_dvd, local_line hp, sub_sub_cancel, P_pp hp]
  have hh : (l:ℤ) ∣ (e:ℤ)+1 := by exact_mod_cast h
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hh _) _

theorem unsafe_hit {l n : ℕ} (hn : 0 < n) (hl : 2 < l) (hd : l ∣ n)
    (hit : a n = (σ 1 n : ℤ)) : ¬Safe l n := by
  intro h
  have hP : (l:ℤ) ∣ P n := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _
  have he : (l:ℤ) ∣ F n + S n := by rw [← hit_eq hn hit]; exact dvd_mul_of_dvd_right hP _
  rcases h.2 with hz | ⟨u,hu,heq⟩
  · have hs := (dvd_add_right hz).mp he
    have hbad : (l:ℤ) ∣ 1 := h.1.dvd_of_dvd_mul_right (by simpa using hs)
    have := Int.le_of_dvd (by decide) hbad
    omega
  · have hsum : (l:ℤ) ∣ (1+u)*S n := by
      obtain ⟨r,hr⟩ := he
      obtain ⟨s,hs⟩ := heq.dvd
      exact ⟨s+u*r, by linarith only [hs, congrArg (fun t : ℤ => u*t) hr]⟩
    exact odd_separation (by omega) (oo_one _) hu (h.1.dvd_of_dvd_mul_right hsum)

/-- Three independent ways a prime-power block can fail to supply the required residue. -/
def Quiet (l p e : ℕ) : Prop :=
  l*(l-1) ∣ e ∨ l*(l-1) ∣ e+2 ∨
  (l ∣ e+1 ∧ IsCoprime (l:ℤ) (S (p^e)) ∧ OddOrder l (1-(p:ℤ)))

theorem escape {l n : ℕ} (hn : 0 < n) (hl : l.Prime) (ho : Odd l) (hd : l ∣ n)
    (hit : a n = (σ 1 n : ℤ)) :
    ∃ p ∈ n.primeFactors, p ≠ l ∧ ¬Quiet l p (n.factorization p) := by
  by_contra hh
  have h2 : 2 < l := by
    have := hl.two_le
    rw [Nat.odd_iff] at ho
    omega
  apply unsafe_hit hn h2 hd hit
  apply safe_all hn
  intro p hp
  by_cases he : p = l
  · subst p; exact safe_self hl _
  have hpr := (mem_primeFactors.mp hp).1
  have hc := (coprime_primes hl hpr).mpr (Ne.symm he)
  have hq : Quiet l p (n.factorization p) := by
    by_contra hnq
    exact hh ⟨p,hp,he,hnq⟩
  rcases hq with h0 | h2 | ⟨h1,hs,ho'⟩
  · exact safe_neutral hl ho hpr hc h0
  · obtain ⟨hs,hf⟩ := shifted_pair hl ho hpr hc h2
    exact ⟨hs,.inl hf⟩
  · exact safe_active hpr h1 hs ho'

/-- A simultaneous obstruction, not a restriction on the number of primes. -/
theorem escape_two_shifts {l n : ℕ} (hn : 0 < n) (hl : l.Prime) (ho : Odd l) (hd : l ∣ n)
    (hit : a n = (σ 1 n : ℤ)) :
    ∃ p ∈ n.primeFactors, p ≠ l ∧ ¬l*(l-1) ∣ n.factorization p ∧
        ¬l*(l-1) ∣ n.factorization p+2 := by
  obtain ⟨p,hp,he,hq⟩ := escape hn hl ho hd hit
  exact ⟨p,hp,he,fun h => hq (.inl h),fun h => hq (.inr (.inl h))⟩

/-- A shifted clock at one base forces an actual divisor at a different base.
There is no premise that the clock prime is coprime to the divisor count. -/
theorem shifted_transfer {l p e x : ℕ} (hl : l.Prime) (ho : Odd l) (hp : p.Prime)
    (hc : l.Coprime p) (h : l*(l-1) ∣ e+2) (hx : 0 < x) (hpx : p.Coprime x)
    (hlx : (l:ℤ) ∣ P x) (hit : a (p^e*x) = (σ 1 (p^e*x) : ℤ)) :
    (l:ℤ) ∣ S x := by
  obtain ⟨hs,hf⟩ := shifted_pair hl ho hp hc h
  have hu := hpx.pow_left e
  have he := hit_eq (mul_pos (pow_pos hp.pos e) hx) hit
  rw [P_mul hu, F_mul hu, S_mul hu] at he
  have hdiv : (l:ℤ) ∣ F (p^e)*F x + S (p^e)*S x :=
    he ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hlx _) _
  exact hs.dvd_of_dvd_mul_left ((dvd_add_right (dvd_mul_of_dvd_left hf _)).mp hdiv)

theorem shifted_witness {l p e a0 b : ℕ} (hl : l.Prime) (ho : Odd l) (hp : p.Prime)
    (hc : l.Coprime p) (h : l*(l-1) ∣ e+2) (hb : 0 < b) (ha : 0 < a0)
    (hlb : l.Coprime b) (hpb : p.Coprime b)
    (hit : a (p^e*(l^a0*b)) = (σ 1 (p^e*(l^a0*b)) : ℤ)) :
    (l:ℤ) ∣ S b := by
  have hP : (l:ℤ) ∣ P (l^a0*b) := by
    unfold P
    rw [Nat.cast_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mpr (dvd_pow_self l ha.ne')) _) _
  have hS := shifted_transfer hl ho hp hc h (mul_pos (pow_pos hl.pos a0) hb)
    ((hc.symm.pow_right a0).mul_right hpb) hP hit
  rw [S_mul (hlb.pow_left a0)] at hS
  exact (cop_of_one (S_zero_class hl (dvd_refl (l:ℤ)) a0)).dvd_of_dvd_mul_left hS

theorem dual_transfer {d : ℤ} {p e x : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hpx : p.Coprime x) (hdiv : d ∣ P x)
    (hs : d ∣ S (p^e)) (hu : IsCoprime d ((p:ℤ) * P (p^e)))
    (hit : a (p^e*x) = (σ 1 (p^e*x) : ℤ)) : d ∣ F x := by
  have hc := hpx.pow_left e
  have he := hit_eq (mul_pos (pow_pos hp.pos e) hx) hit
  rw [P_mul hc, F_mul hc, S_mul hc] at he
  have hdiv' : d ∣ F (p^e)*F x + S (p^e)*S x :=
    he ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdiv _) _
  have hf := (dvd_add_left (dvd_mul_of_dvd_left hs _)).mp hdiv'
  apply hu.dvd_of_dvd_mul_left
  rw [show (p:ℤ) * P (p^e) = S (p^e) - (1-(p:ℤ))*F (p^e) by
    linarith only [local_line hp e], sub_mul, mul_assoc (1-(p:ℤ))]
  exact dvd_sub (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_right hf _)

theorem conjecture_two_shifts {n : ℕ} (hn : 0 < n)
    (h : ∀ l ∈ n.primeFactors, Odd l →
      ∀ p ∈ n.primeFactors, p ≠ l → l*(l-1) ∣ n.factorization p ∨
        l*(l-1) ∣ n.factorization p+2) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k := by
  refine ⟨fun hit => ?_, sufficiency⟩
  have hsub : ∀ p ∈ n.primeFactors, p = 2 := by
    intro l hl
    by_contra hn2
    have hp := (mem_primeFactors.mp hl).1
    have ho := hp.odd_of_ne_two hn2
    obtain ⟨p,hp',he,ha,hb⟩ := escape_two_shifts hn hp ho (mem_primeFactors.mp hl).2.1 hit
    exact (h l hl ho p hp' he).elim ha hb
  refine ⟨∑ p ∈ n.primeFactors, n.factorization p, ?_⟩
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := prod_primeFactors_pow_factorization hn.ne'
    _ = ∏ p ∈ n.primeFactors, 2 ^ n.factorization p := by
      exact Finset.prod_congr rfl (fun p hp => by rw [hsub p hp])
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

theorem oo_pow {z d : ℤ} (hz : OddOrder d z) (a : ℕ) : OddOrder d (z^a) := by
  obtain ⟨u,hu,h⟩ := hz
  refine ⟨u,hu,?_⟩
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  simpa using h.pow a

theorem safe_ratio {l b : ℕ} {v : ℤ} (hs : IsCoprime (l:ℤ) (S b))
    (he : F b ≡ v*S b [ZMOD (l:ℤ)])
    (hv : (l:ℤ) ∣ v ∨ OddOrder l v) : Safe l b := by
  refine ⟨hs,?_⟩
  rcases hv with h|h
  · exact .inl (he.dvd_iff.mpr (dvd_mul_of_dvd_left h _))
  obtain ⟨u,hu,hh⟩ := h
  refine .inr ⟨v^(u-1),oo_pow ⟨u,hu,hh⟩ _,?_⟩
  have hupos : 0 < u := by obtain ⟨j,hj⟩ := hu; omega
  apply (he.mul_left (v^(u-1))).trans
  rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hupos]
  simpa using hh.mul_right (S b)

/-- The line 2F=(e+2)S modulo l holds on both signs p=±1
for even e. On p=+1 odd exponents are also allowed. -/
theorem signed_slope {l p e : ℕ} (hp : p.Prime)
    (hc : (p:ℤ) ≡ 1 [ZMOD (l:ℤ)] ∨ ((p:ℤ) ≡ -1 [ZMOD (l:ℤ)] ∧ Even e)) :
    2*F (p^e) ≡ ((e:ℤ)+2)*S (p^e) [ZMOD (l:ℤ)] := by
  rcases hc with h|⟨h,he⟩
  · obtain ⟨hs,hf⟩ := one_form hp h e
    apply hf.trans
    rw [mul_comm ((e:ℤ)+1)]
    exact (hs.mul_left _).symm
  · have hs := S_even hp h he
    have hpw : (p:ℤ)^e ≡ 1 [ZMOD (l:ℤ)] := by
      simpa only [he.neg_one_pow] using h.pow e
    have hP : P (p^e) ≡ (e:ℤ)+1 [ZMOD (l:ℤ)] := by
      rw [P_pp hp]
      simpa using hpw.mul_right ((e:ℤ)+1)
    have h2 : 2*F (p^e) ≡ (1-(p:ℤ))*F (p^e) [ZMOD (l:ℤ)] := by
      simpa using (h.sub_left 1).symm.mul_right (F (p^e))
    apply h2.trans
    rw [local_line hp]
    apply (hs.sub (h.mul hP)).trans
    rw [show 1 - -1 * ((e:ℤ)+1) = ((e:ℤ)+2)*1 by ring]
    exact (hs.mul_left _).symm

theorem signed_safe {l p e : ℕ} (hl : l.Prime) (ho : Odd l) (hp : p.Prime)
    (hc : ((p:ℤ) ≡ 1 [ZMOD (l:ℤ)] ∧ ¬l ∣ e+1) ∨
          ((p:ℤ) ≡ -1 [ZMOD (l:ℤ)] ∧ Even e))
    (hv : ∃ v : ℤ, (e:ℤ)+2 ≡ 2*v [ZMOD (l:ℤ)] ∧
        ((l:ℤ) ∣ v ∨ OddOrder l v)) : Safe l (p^e) := by
  obtain ⟨v,hv,hu⟩ := hv
  have hs : IsCoprime (l:ℤ) (S (p^e)) := by
    rcases hc with ⟨h,hh⟩ | ⟨h,hh⟩
    · apply cop_not_dvd hl
      intro hdiv
      have := (one_form hp h e).1.dvd_iff.mp hdiv
      exact hh (by exact_mod_cast this)
    · exact cop_of_one (S_even hp h hh)
  have he := (signed_slope hp (hc.imp_left And.left)).trans (hv.mul_right (S (p^e)))
  have h2 : IsCoprime (l:ℤ) 2 := by exact_mod_cast (Nat.coprime_two_right.mpr ho).isCoprime
  apply safe_ratio hs _ hu
  rw [Int.modEq_iff_dvd]
  apply h2.dvd_of_dvd_mul_left
  rw [mul_sub, ← mul_assoc]
  exact he.dvd

theorem signed_exclusion {l n : ℕ} (hn : 0 < n) (hl : l.Prime) (ho : Odd l) (hd : l ∣ n)
    (h : ∀ p ∈ n.primeFactors, p ≠ l →
      (((p:ℤ) ≡ 1 [ZMOD (l:ℤ)] ∧ ¬l ∣ n.factorization p+1) ∨
       ((p:ℤ) ≡ -1 [ZMOD (l:ℤ)] ∧ Even (n.factorization p))) ∧
      (∃ v : ℤ, (n.factorization p:ℤ)+2 ≡ 2*v [ZMOD (l:ℤ)] ∧
        ((l:ℤ) ∣ v ∨ OddOrder l v))) :
    a n ≠ (σ 1 n : ℤ) := by
  intro hit
  have h2 : 2 < l := by have := hl.two_le; rw [Nat.odd_iff] at ho; omega
  apply unsafe_hit hn h2 hd hit
  apply safe_all hn
  intro p hp
  by_cases he : p = l
  · subst p; exact safe_self hl _
  obtain ⟨hc,hv⟩ := h p hp he
  exact signed_safe hl ho (mem_primeFactors.mp hp).1 hc hv

end IndependentR01

/- Axiom audit, including retained foundational lemmas. -/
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
#print axioms IndependentR01.c_mul
#print axioms IndependentR01.c_pp
#print axioms IndependentR01.clock_left
#print axioms IndependentR01.local_line
#print axioms IndependentR01.split
#print axioms IndependentR01.hit_eq
#print axioms IndependentR01.projection
#print axioms IndependentR01.support
#print axioms IndependentR01.drop_one
#print axioms IndependentR01.oo_one
#print axioms IndependentR01.oo_mul
#print axioms IndependentR01.oo_congr
#print axioms IndependentR01.oo_C
#print axioms IndependentR01.odd_separation
#print axioms IndependentR01.exclude_block
#print axioms IndependentR01.exclude_whole
#print axioms IndependentR01.clock_unit
#print axioms IndependentR01.clock_one
#print axioms IndependentR01.S_even
#print axioms IndependentR01.S_zero_class
#print axioms IndependentR01.cop_of_one
#print axioms IndependentR01.drop_prime_power
#print axioms IndependentR01.lifted_exact
#print axioms IndependentR01.mirror_data
#print axioms IndependentR01.mirror_exclusion
#print axioms IndependentR01.mirror_even_exclusion
#print axioms IndependentR01.r_mul
#print axioms IndependentR01.a_mul
#print axioms IndependentR01.axis_left
#print axioms IndependentR01.shadow
#print axioms IndependentR01.projected_axis
#print axioms IndependentR01.axis_F
#print axioms IndependentR01.axis_S
#print axioms IndependentR01.three_axes
#print axioms IndependentR01.binom20
#print axioms IndependentR01.fermat20
#print axioms IndependentR01.cop_not_dvd
#print axioms IndependentR01.geom
#print axioms IndependentR01.one_form
#print axioms IndependentR01.period_pow
#print axioms IndependentR01.zero_pair
#print axioms IndependentR01.neutral_pair
#print axioms IndependentR01.shifted_pair
#print axioms IndependentR01.safe_mul
#print axioms IndependentR01.safe_all
#print axioms IndependentR01.safe_neutral
#print axioms IndependentR01.safe_self
#print axioms IndependentR01.safe_active
#print axioms IndependentR01.unsafe_hit
#print axioms IndependentR01.escape
#print axioms IndependentR01.escape_two_shifts
#print axioms IndependentR01.shifted_transfer
#print axioms IndependentR01.shifted_witness
#print axioms IndependentR01.dual_transfer
#print axioms IndependentR01.conjecture_two_shifts
#print axioms IndependentR01.oo_pow
#print axioms IndependentR01.safe_ratio
#print axioms IndependentR01.signed_slope
#print axioms IndependentR01.signed_safe
#print axioms IndependentR01.signed_exclusion

end OeisA245212
