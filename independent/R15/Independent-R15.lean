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


set_option maxHeartbeats 3200000
namespace IndependentR15
theorem line_pp {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p:ℤ)-1)*F (p^e) + S (p^e) = p*P (p^e) := by
  have h := L_pp hp e
  unfold H L at h
  linarith only [h]


def T (n : ℕ) := n.divisors.card
def f (n : ℕ) := (F n).toNat
def u (n : ℕ) := σ 1 n

theorem castf {n : ℕ} (hn : 0<n) : (f n:ℤ)=F n :=
  Int.toNat_of_nonneg (f5_pos hn).le

theorem fpos {n : ℕ} (hn : 0<n) : 0<f n :=
  by have h:= f5_pos hn; rw [←castf hn] at h; exact_mod_cast h

theorem upos {n : ℕ} (hn : 0<n) : 0<u n := by
  exact_mod_cast s5_pos hn

theorem tpos {n : ℕ} (hn : 0<n) : 0<T n :=
  Finset.card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩

theorem Tpp {p : ℕ} (hp : p.Prime) (e : ℕ) : T (p^e)=e+1 := by
  simp [T,Nat.divisors_prime_pow hp]

theorem Tmul {m n : ℕ} (hm : 0<m) (hn : 0<n) (hc : m.Coprime n) :
    T (m*n) = T m * T n := by
  have h := P_mul hc
  unfold P at h
  have h' : (m:ℤ)*n*((m*n).divisors.card:ℤ)=(m:ℤ)*n*(m.divisors.card*n.divisors.card:ℤ) := by
    rw [Nat.cast_mul] at h
    rw [h];ring
  exact_mod_cast mul_left_cancel₀ (by positivity : (m:ℤ)*n ≠ 0) h'

theorem umul {m n : ℕ} (hc : m.Coprime n) : u (m*n) = u m * u n := by
  exact_mod_cast S_mul hc

theorem fmul {m n : ℕ} (hm : 0<m) (hn : 0<n) (hc : m.Coprime n) :
    f (m*n) = f m * f n := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul,castf (Nat.mul_pos hm hn),castf hm,castf hn,F_mul hc]

theorem flo {n : ℕ} (hn : 0<n) : n*T n ≤ f n := by
  have h := P_le_F hn
  rw [←castf hn] at h
  unfold P at h
  exact_mod_cast h

theorem ulo {n : ℕ} (hn : 0<n) : n ≤ u n := by
  exact_mod_cast sigma_base6 hn

theorem form {n : ℕ} (hn : 0<n) (ha : a n = (σ 1 n:ℤ)) :
    f n+u n=2*n*T n := by
  have hd : D n=0 := sub_eq_zero.mpr ha
  rw [D_eq hn,←castf hn] at hd
  unfold P at hd
  suffices (f n:ℤ)+S n=2*n*(n.divisors.card:ℤ) by exact_mod_cast this
  linarith

theorem geo {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p-1)*u (p^e)+1=p*p^e := by
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_sub hp.one_lt.le]
  have h := S_geom hp e
  rw [pow_succ] at h
  unfold u
  linarith

theorem link {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p-1)*f (p^e)+u (p^e)=(p*p^e)*(e+1) := by
  apply Int.ofNat_inj.mp
  have h := line_pp hp e
  rw [P_pp hp] at h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_sub hp.one_lt.le,
    castf (pow_pos hp.pos e),Nat.cast_pow]
  unfold u
  linarith

theorem copu {p : ℕ} (hp : p.Prime) (e : ℕ) : p.Coprime (u (p^e)) := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have h : p ∣ (p-1)*u (p^e)+1 := (geo hp e).symm ▸ (dvd_mul_right p (p^e))
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hd (p-1))).mp h)

theorem copf {p : ℕ} (hp : p.Prime) (e : ℕ) : p.Coprime (f (p^e)) := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have h : p ∣ (p-1)*f (p^e)+u (p^e) := by
    rw [link hp]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact (hp.coprime_iff_not_dvd.mp (copu hp e))
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right hd (p-1))).mp h)

theorem gcd_cost {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Nat.gcd (f (p^e)) (u (p^e)) ∣ e+1 := by
  have h := (copu hp e).of_dvd_right (Nat.gcd_dvd_right (f (p^e)) (u (p^e)))
  apply (h.mul_left (h.pow_left e)).symm.dvd_of_dvd_mul_left
  rw [←link hp]
  exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)

theorem atom_lcm {p e n z s y v : ℕ} (hp : p.Prime) (hz : 0<z)
    (hn : n=p^e*z) (hc : (p^e).Coprime z)
    (hy : s*u n=n*y) (hv : s*f n=n*v) :
    p^e * (f (p^e)).lcm (u (p^e)) ∣ n * y.lcm v := by
  have hf : f (p^e) ∣ n*v := by
    rw [←hv, hn, fmul (pow_pos hp.pos e) hz hc]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hs : u (p^e) ∣ n*y := by
    rw [←hy, hn, umul hc]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hb := ((copf hp e).mul_right (copu hp e)).pow_left e
  apply (hb.of_dvd_right (Nat.lcm_dvd_mul _ _)).mul_dvd_of_dvd_of_dvd
  · rw [hn];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact Nat.lcm_dvd (hf.trans (mul_dvd_mul_left n (Nat.dvd_lcm_right _ _)))
      (hs.trans (mul_dvd_mul_left n (Nat.dvd_lcm_left _ _)))

theorem atom_cube {p e n z s y v : ℕ} (hp : p.Prime) (hz : 0<z)
    (hn : n=p^e*z) (hc : (p^e).Coprime z) (hs : 0<s)
    (hy : s*u n=n*y) (hv : s*f n=n*v) :
    (p^e)^3*(e+1) ≤ n*y.lcm v*(f (p^e)).gcd (u (p^e)) := by
  have hb := pow_pos hp.pos e
  have hnp : 0<n := hn.symm ▸ Nat.mul_pos hb hz
  have hy' : 0<y := Nat.pos_of_mul_pos_left (hy ▸ Nat.mul_pos hs (upos hnp) : 0<n*y)
  have hv' : 0<v := Nat.pos_of_mul_pos_left (hv ▸ Nat.mul_pos hs (fpos hnp) : 0<n*v)
  have hw := Nat.le_of_dvd (Nat.mul_pos hnp (Nat.lcm_pos hy' hv')) (atom_lcm hp hz hn hc hy hv)
  apply le_trans _ (Nat.mul_le_mul_right _ hw)
  rw [mul_assoc, mul_comm ((f (p^e)).lcm (u (p^e))), Nat.gcd_mul_lcm]
  have h:=flo hb
  rw [Tpp hp] at h
  calc
    _ = p^e*(p^e*(e+1)*p^e) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul h (ulo hb))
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


def W (z : ℕ) := z.primeFactors.card
def cost (t p e : ℕ) : ℕ := (if t<p then 2 else 0)+(if t<p^e then 1 else 0)
def todo (z t : ℕ) := SupportSum19 (cost t) z

theorem Wmul {a b : ℕ} (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) :
    W (a*b)=W a + W b := by
  unfold W
  rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.card_union_of_disjoint hc.disjoint_primeFactors]

theorem Wpp {p e : ℕ} (hp : p.Prime) (he : 0<e) : W (p^e)=1 := by
  simp [W,Nat.primeFactors_prime_pow he.ne' hp]

theorem todo_mul {a b : ℕ} (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) (t : ℕ) :
    todo (a*b) t=todo a t+todo b t := SupportSum19.mul _ ha hb hc

theorem todo_pp {p e : ℕ} (hp : p.Prime) (he : 0<e) (t : ℕ) :
    todo (p^e) t=cost t p e := SupportSum19.pp _ hp he

theorem todo_max (z t : ℕ) : todo z t ≤ 3*W z := by
  calc
    _ ≤ ∑ _p ∈ z.primeFactors, 3 := by
      unfold todo SupportSum19
      apply Finset.sum_le_sum
      intro p hp
      unfold cost
      split_ifs <;> omega
    _ = _ := by simp [W,Nat.mul_comm]

theorem mono_todo {t L : ℕ} (ht : t ≤ L) (z : ℕ) : todo z L ≤ todo z t := by
  unfold todo SupportSum19
  apply Finset.sum_le_sum
  intro p hp
  unfold cost
  split_ifs <;> omega

theorem done_bound {z t : ℕ} (hz : 0<z) (hd : todo z t=0) : z ≤ t^W z := by
  induction z using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [W]
  | prime_pow p e hp he =>
    rw [todo_pp hp he] at hd
    rw [Wpp hp he,pow_one]
    unfold cost at hd;split_ifs at hd <;> omega
  | coprime a b ha hb hc ia ib =>
    have ha' : 0<a := by omega
    have hb' : 0<b := by omega
    rw [todo_mul ha' hb' hc] at hd
    rw [Wmul ha' hb' hc,pow_add]
    exact Nat.mul_le_mul (ia ha' (by omega)) (ib hb' (by omega))

theorem basic_power {k p : ℕ} (hk : 0<k) (hp : p.Prime) (e : ℕ) :
    (e+1)^k ≤ k^k * p^e := by
  have h : e+1 ≤ k*(e/k+1) := by
    have a := Nat.mod_add_div e k
    have b := Nat.mod_lt e hk
    rw [mul_add,mul_one]
    omega
  have hh : e/k+1 ≤ p^(e/k) := Nat.succ_le_iff.mpr (Nat.lt_pow_self hp.one_lt)
  calc
    _ ≤ (k * p^(e/k))^k := Nat.pow_le_pow_left (h.trans (Nat.mul_le_mul_left _ hh)) _
    _ = k^k * p^(e/k*k) := by rw [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (Nat.div_mul_le_self e k))

theorem T_power {z k : ℕ} (hz : 0<z) (hk : 0<k) : T z ^k ≤ (k^k)^W z * z := by
  induction z using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [W,T]
  | prime_pow p e hp he =>
    rw [Tpp hp,Wpp hp he,pow_one]
    exact basic_power hk hp e
  | coprime a b ha hb hc ia ib =>
    have ha' : 0<a := by omega
    have hb' : 0<b := by omega
    rw [Tmul ha' hb' hc,mul_pow,Wmul ha' hb' hc,pow_add,mul_mul_mul_comm ((k^k)^W a)]
    exact Nat.mul_le_mul (ia ha') (ib hb')

def rate (t p e : ℕ) := if t<p then 1 else if t<p^e then (p-1)^2 else p^e
def R (z t : ℕ) := ∏ p ∈ z.primeFactors, rate t p (z.factorization p)

theorem Rmul {a b : ℕ} (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) (t : ℕ) :
    R (a*b) t=R a t*R b t := by
  unfold R
  rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.prod_union hc.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ b from fun hd =>
          Finset.disjoint_left.mp hc.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hb.ne'⟩)), add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ a from fun hd =>
          Finset.disjoint_left.mp hc.symm.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,ha.ne'⟩)), zero_add]

theorem Rpp {p e : ℕ} (hp : p.Prime) (he : 0<e) (t : ℕ) :
    R (p^e) t = rate t p e := by
  simp only [R,Nat.primeFactors_prime_pow he.ne' hp,hp.factorization_pow,
    Finset.prod_singleton,Finsupp.single_eq_same]


def ticket (t p e : ℕ) : ℕ := if t<p then 6 else if t<p^e then 2 else 1
def bills (z t : ℕ) := ∏ p ∈ z.primeFactors, ticket t p (z.factorization p)
theorem bills_mul {a b : ℕ} (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) (t : ℕ) :
    bills (a*b) t=bills a t*bills b t := by
  unfold bills
  rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.prod_union hc.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ b from fun hd =>
          Finset.disjoint_left.mp hc.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hb.ne'⟩)), add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ a from fun hd =>
          Finset.disjoint_left.mp hc.symm.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,ha.ne'⟩)), zero_add]

theorem bills_pp {p e : ℕ} (hp : p.Prime) (he : 0<e) (t : ℕ) :
    bills (p^e) t = ticket t p e := by
  simp only [bills,Nat.primeFactors_prime_pow he.ne' hp,hp.factorization_pow,
    Finset.prod_singleton,Finsupp.single_eq_same]


theorem rate_step {p e : ℕ} (hp : p.Prime) (he : 0<e) (t : ℕ) :
    ∃ j : ℕ, 0<j ∧ ticket t p e=j*ticket (t+1) p e ∧
      rate (t+1) p e ≤ rate t p e*(t+1)^(j-1) := by
  have hpe : p ≤ p^e := Nat.le_pow he
  have hp1 : 0<p-1 := by have:=hp.one_lt;omega
  unfold rate ticket
  by_cases ht : t+1<p
  · exact ⟨1,by simp [ht, (by omega : t<p)]⟩
  by_cases h₀ : t<p
  · by_cases h₁ : t+1<p^e
    · refine ⟨3,by decide,by simp [ht,h₀,h₁],?_⟩
      simp only [if_pos h₀, if_neg ht, if_pos h₁, one_mul]
      exact Nat.pow_le_pow_left (by omega) 2
    · have heq : p^e=t+1 := by omega
      refine ⟨6,by decide,by simp [ht,h₀,h₁],?_⟩
      simp only [if_pos h₀,if_neg ht,if_neg h₁,one_mul]
      rw [heq]
      exact Nat.le_pow (by decide : 0<5)
  by_cases h₁ : t+1<p^e
  · exact ⟨1,by simp [ht,h₀,h₁,(by omega : t<p^e)]⟩
  by_cases h₂ : t<p^e
  · have heq : p^e=t+1 := by omega
    refine ⟨2,by decide,by simp [ht,h₀,h₁,h₂],?_⟩
    simp only [if_neg ht,if_neg h₀,if_neg h₁,if_pos h₂]
    rw [heq]
    simpa using Nat.le_mul_of_pos_left (t+1) (pow_pos hp1 2)
  · exact ⟨1,by simp [ht,h₀,h₁,h₂]⟩

theorem Rstep {z : ℕ} (hz : 0<z) (t : ℕ) :
    ∃ j : ℕ, 0<j ∧ bills z t=j*bills z (t+1) ∧
      R z (t+1) ≤ R z t * (t+1)^(j-1) := by
  induction z using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨1,by simp [R,bills]⟩
  | prime_pow p e hp he =>
    simp only [Rpp hp he,bills_pp hp he]
    exact rate_step hp he t
  | coprime a b ha hb hc ia ib =>
    have ha' : 0<a := by omega
    have hb' : 0<b := by omega
    simp only [Rmul ha' hb' hc,bills_mul ha' hb' hc]
    obtain ⟨i,hi,hi',hi''⟩ := ia ha'
    obtain ⟨j,hj,hj',hj''⟩ := ib hb'
    refine ⟨i*j,Nat.mul_pos hi hj,by rw [hi',hj'];ring,?_⟩
    apply le_trans (Nat.mul_le_mul hi'' hj'')
    rw [mul_mul_mul_comm (R a t) _ (R b t),←pow_add]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (by omega)
    have h := Nat.mul_le_mul_right (i-1) hj
    have h₀ : i+j ≤ i*j+1 := by nlinarith
    omega

theorem bills_one (z : ℕ) : bills z 1 = 6^W z := by
  unfold bills W
  rw [←Finset.prod_const]
  exact Finset.prod_congr rfl fun p hp => if_pos (Nat.mem_primeFactors.mp hp).1.one_lt

theorem bills_pos (z t : ℕ) : 0<bills z t := by
  apply Finset.prod_pos
  intro p hp
  unfold ticket
  split_ifs <;> decide
theorem ends {z : ℕ} (hz : 0<z) :
    R z 1 = 1 ∧ R z z = z := by
  have h : ∀ t : ℕ, z≤t → R z t=z := by
    induction z using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => simp [R]
    | prime_pow p e hp he =>
      intro t ht
      rw [Rpp hp he]
      unfold rate
      have := Nat.le_pow (a:=p) he
      split_ifs <;> omega
    | coprime a b ha hb hc ia ib =>
      intro t ht
      have ha' : 0<a := by omega
      have hb' : 0<b := by omega
      rw [Rmul ha' hb' hc,ia ha' t ((Nat.le_mul_of_pos_right a hb').trans ht),
        ib hb' t ((Nat.le_mul_of_pos_left b ha').trans ht)]
  refine ⟨?_,h z le_rfl⟩
  unfold R
  exact Finset.prod_eq_one fun p hp => if_pos (Nat.mem_primeFactors.mp hp).1.one_lt

theorem done_value {z t : ℕ} (hz : 0<z) (hd : todo z t=0) :
    R z t = z ∧ bills z t=1 := by
  induction z using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [bills,R]
  | prime_pow p e hp he =>
    rw [todo_pp hp he] at hd
    rw [Rpp hp he,bills_pp hp he]
    unfold cost at hd
    unfold rate ticket
    have h₀ : ¬t<p := by split_ifs at hd <;> omega
    have h₁ : ¬t<p^e := by split_ifs at hd; omega
    simp [h₀,h₁]
  | coprime a b ha hb hc ia ib =>
    have ha' : 0<a := by omega
    have hb' : 0<b := by omega
    rw [todo_mul ha' hb' hc] at hd
    obtain ⟨hra,hba⟩:=ia ha' (by omega)
    obtain ⟨hrb,hbb⟩:=ib hb' (by omega)
    rw [Rmul ha' hb' hc,bills_mul ha' hb' hc,hra,hrb,hba,hbb]
    simp

def Approx (z t l : ℕ) : Prop :=
  ∃ a d b : ℕ, 0<d ∧ d≤R z t ∧ d*f z=a*z+b ∧
      l*b ≤ W z*(d*f z) ∧ (b=0 → todo z t=0)

theorem Approx.mul {x y t l : ℕ} (hx : 0<x) (hy : 0<y) (hc : x.Coprime y)
    (ax : Approx x t l) (ay : Approx y t l) : Approx (x*y) t l := by
  obtain ⟨a,d,b,hd,hd',he,hl,hb⟩:=ax
  obtain ⟨a',d',b',hd₁,hd₁',he₁,hl₁,hb₁⟩:=ay
  unfold Approx
  rw [Wmul hx hy hc,todo_mul hx hy hc, fmul hx hy hc, Rmul hx hy hc]
  refine ⟨a*a',d*d',b*(d'*f y)+(a*x)*b',Nat.mul_pos hd hd₁,
    Nat.mul_le_mul hd' hd₁',?_,?_,?_⟩
  · rw [mul_mul_mul_comm d d' (f x) (f y),he,he₁]; ring
  · calc
      _ = (l*b)*(d'*f y) + (a*x)*(l*b') := by ring
      _ ≤ (W x*(d*f x))*(d'*f y) + (d*f x)*(W y*(d'*f y)) := by
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hl)
          (Nat.mul_le_mul (by omega) hl₁)
      _ = _ := by ring
  · intro h
    have h₀ : 0<d'*f y := Nat.mul_pos hd₁ (fpos hy)
    have h₁ : b=0 := ((Nat.mul_eq_zero.mp (by omega : b*(d'*f y)=0)).resolve_right h₀.ne')
    have h₂ : 0<a*x := by have ht:=Nat.mul_pos hd (fpos hx);omega
    have h₃ : b'=0 := (Nat.mul_eq_zero.mp (by omega : (a*x)*b'=0)).resolve_left h₂.ne'
    rw [hb h₁,hb₁ h₃,add_zero]

theorem fpp_strict {p e : ℕ} (hp : p.Prime) (he : 0<e) :
    p^e*(e+1) < f (p^e) := by
  have h:= H_pos (Nat.one_lt_pow he.ne' hp.one_lt)
  unfold H at h
  rw [P_pp hp, ←castf (pow_pos hp.pos e)] at h
  exact_mod_cast sub_pos.mp h

theorem local_charge {p : ℕ} (hp : p.Prime) (e : ℕ) :
    p*(f (p^e)-p^e*(e+1)) ≤ f (p^e) := by
  have h:=link hp e
  rw [Nat.sub_mul,one_mul] at h
  rw [Nat.mul_sub_left_distrib]
  have h₁ := hp.one_lt
  have h₂ := Nat.le_mul_of_pos_left (f (p^e)) hp.pos
  rw [←mul_assoc,←h]
  omega

theorem local_next {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p-1)^2*f (p^e)=((p-1)*(e+1)-1)*p*p^e+1 := by
  have h:=link hp e
  have g:=geo hp e
  have h₁ : 1≤(p-1)*(e+1) := Nat.mul_pos (by have:=hp.one_lt;omega) (by omega)
  have h₂ : ((p-1)*(e+1)-1)+1=(p-1)*(e+1) := Nat.sub_add_cancel h₁
  have h₃ := congrArg (fun z : ℕ => (p-1)*z) h
  have h₄ := congrArg (fun z : ℕ => z*p*p^e) h₂
  linarith only [h₃,h₄,g]

theorem approx_pp {p e t l : ℕ} (hp : p.Prime) (he : 0<e) (_ht : 0<t)
    (_htl : t≤l) (h : todo (p^e) t=todo (p^e) l) : Approx (p^e) t l := by
  unfold Approx
  simp only [Wpp hp he,Rpp hp he,one_mul,todo_pp hp he]
  rw [todo_pp hp he,todo_pp hp he] at h
  unfold cost at h
  have hf:=fpp_strict hp he
  have h₀:= hp.one_lt
  have hp1 : 0<p-1 := by omega
  have h₁:= Nat.le_pow (a:=p) he
  by_cases hnew : t<p
  · have hgap : l<p := by split_ifs at h <;> omega
    refine ⟨e+1,1,f (p^e)-p^e*(e+1),by omega, by simp [rate,hnew], ?_,?_,?_⟩
    · rw [one_mul, mul_comm (e+1)]; omega
    · rw [one_mul]
      exact (Nat.mul_le_mul_right _ hgap.le).trans (local_charge hp e)
    · omega
  by_cases hhalf : t<p^e
  · have hgap : l<p^e := by split_ifs at h <;> omega
    refine ⟨((p-1)*(e+1)-1)*p,(p-1)^2,1,by positivity,
      by simp [rate,hnew,hhalf],local_next hp e,?_,by omega⟩
    rw [mul_one]
    exact le_trans hgap.le ((Nat.le_mul_of_pos_right _ (by omega : 0<e+1)).trans
      (hf.le.trans (Nat.le_mul_of_pos_left _ (by positivity))))
  · refine ⟨f (p^e),p^e,0,pow_pos hp.pos _,?_,by ring,by simp,?_⟩
    · simp [rate,hnew,hhalf]
    · simp [cost,hnew,hhalf]

theorem approx_all {z t l : ℕ} (hz : 0<z) (ht : 0<t)
    (htl : t≤l) (h : todo z t=todo z l) : Approx z t l := by
  induction z using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    exact ⟨f 1,1,0,by decide,by simp [R],by ring,by simp,by simp [todo,SupportSum19]⟩
  | prime_pow p e hp he => exact approx_pp hp he ht htl h
  | coprime a b ha hb hc ia ib =>
    have ha' : 0<a := by omega
    have hb' : 0<b := by omega
    rw [todo_mul ha' hb' hc,todo_mul ha' hb' hc] at h
    have :=mono_todo htl a
    have :=mono_todo htl b
    exact Approx.mul ha' hb' hc (ia ha' (by omega)) (ib hb' (by omega))

theorem reveal {x z s v t : ℕ} (hx : 0<x) (hz : 0<z) (hc : x.Coprime z)
    (hs : 0<s) (hv : s*f (x*z)=x*z*v) (ht : 0<t) (h : todo z t≠0) :
    t ≤ W z*x*v*R z t := by
  obtain ⟨a,d,b,hd,hr,he,hl,hb⟩ := approx_all hz ht le_rfl rfl
  have hb' : 0<b := Nat.pos_of_ne_zero (fun hh => h (hb hh))
  have hf := fpos hx
  rw [fmul hx hz hc] at hv
  have hm : s*f x*(a*z+b)=z*(d*x*v) := by
    rw [←he]
    calc
      _ = d * (s*(f x * f z)) := by ring
      _ = _ := by rw [hv];ring
  have hdv : z ∣ s*f x*b := by
    rw [mul_add] at hm
    have h₀ : z ∣ s*f x*(a*z)+s*f x*b := hm.symm ▸ dvd_mul_right _ _
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)).mp h₀
  have hz' := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hs hf) hb') hdv
  apply Nat.le_of_mul_le_mul_left _ hz
  calc
    z*t ≤ s*f x*b*t := Nat.mul_le_mul_right _ hz'
    _ = s*f x*(t*b) := by ring
    _ ≤ s*f x*(W z*(d*f z)) := Nat.mul_le_mul_left _ hl
    _ = (W z*d)*(s*(f x*f z)) := by ring
    _ = z*(W z*x*v*d) := by rw [hv];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)


theorem potential_step {z B t : ℕ} (hz : 0<z)
    (hg : todo z t ≠ 0 → t+1 ≤ B*R z t) :
    (B*R z (t+1))^(bills z (t+1)) ≤ (B*R z t)^(bills z t) := by
  by_cases hzero : todo z t = 0
  · have h:=mono_todo (show t≤t+1 by omega) z
    have hu : todo z (t+1)=0 := by omega
    obtain ⟨hr,hb⟩:=done_value hz hzero
    obtain ⟨hr',hb'⟩:=done_value hz hu
    rw [hr,hb,hr',hb']
  obtain ⟨j,hj,hj',hi⟩:=Rstep hz t
  have h:=hg hzero
  have hstep : B*R z (t+1) ≤ (B*R z t)^j := by
    calc
      _ ≤ B*(R z t*(t+1)^(j-1)) := Nat.mul_le_mul_left _ hi
      _ ≤ B*R z t*(B*R z t)^(j-1) := by
        rw [←mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = _ := by rw [←pow_succ',show (j-1).succ=j by omega]
  apply le_trans (Nat.pow_le_pow_left hstep _)
  rw [←pow_mul,hj']

theorem scale_bound {x z s v : ℕ} (hx : 0<x) (hz : 0<z) (hc : x.Coprime z)
    (hs : 0<s) (hv : s*f (x*z)=x*z*v) :
    z ≤ (W z*x*v+1)^(6^W z) := by
  let B := W z*x*v+1
  have hB : 0<B := Nat.succ_pos _
  have hi (t : ℕ) (ht : 0<t) : (B*R z t)^(bills z t) ≤ B^(6^W z) := by
    induction t,ht using Nat.le_induction with
    | base => rw [(ends hz).1,mul_one,bills_one]
    | succ t ht ih =>
      apply le_trans (potential_step hz ?_) ih
      intro h
      have h₀:= reveal hx hz hc hs hv ht h
      dsimp [B]
      rw [add_mul,one_mul]
      have h₁ : 0<R z t := by by_contra! hu; rw [show R z t=0 by omega,mul_zero] at h₀;omega
      omega
  have h:=hi z hz
  rw [(ends hz).2] at h
  exact ((Nat.le_mul_of_pos_left z hB).trans (Nat.le_pow (bills_pos z z))).trans h

theorem mass {n s y : ℕ} (hn : 0<n) (hs : 0<s)
    (ha : a n=(σ 1 n:ℤ)) (hy : s*u n=n*y) :
    ∃ v, 0<v ∧ s*f n=n*v ∧ v+y=2*s*T n ∧ y<4*s := by
  have h : s*f n+n*y = n*(2*s*T n) := by
    rw [←hy,←mul_add,form hn ha];ring
  have h' : n ∣ s*f n :=
    (Nat.dvd_add_left (dvd_mul_right n y)).mp (h.symm ▸ dvd_mul_right n _)
  obtain ⟨v,hv⟩:=h'
  rw [hv,←mul_add] at h
  have hy' : u n < 4*n := by exact_mod_cast solution_abundancy5 hn ha
  refine ⟨v, Nat.pos_of_mul_pos_left (hv ▸ Nat.mul_pos hs (fpos hn) : 0<n*v),
    hv,mul_left_cancel₀ hn.ne' h,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=n)
  rw [←hy]
  exact (Nat.mul_lt_mul_of_pos_left hy' hs).trans_eq (by ring)

theorem atom {p e n z s y : ℕ} (hp : p.Prime) (hz : 0<z)
    (hn : n=p^e*z) (hc : (p^e).Coprime z) (hs : 0<s)
    (ha : a n=(σ 1 n:ℤ)) (hy : s*u n=n*y) :
    (p^e)^3 < 8*s^2*n*T n := by
  have hnp : 0<n := hn.symm ▸ Nat.mul_pos (pow_pos hp.pos e) hz
  have hy' : 0<y := Nat.pos_of_mul_pos_left (hy ▸ Nat.mul_pos hs (upos hnp) : 0<n*y)
  obtain ⟨v,hv',hv,he,hy₁⟩ := mass hnp hs ha hy
  have h₀:=atom_cube hp hz hn hc hs hy hv
  have h₁ := Nat.le_of_dvd (Nat.succ_pos _) (gcd_cost hp e)
  have h₂ := Nat.le_of_dvd (Nat.mul_pos hy' hv') (Nat.lcm_dvd_mul y v)
  have h₃ : v < 2*s*T n := by omega
  apply Nat.lt_of_mul_lt_mul_right (a:=e+1)
  apply lt_of_le_of_lt h₀
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₂) h₁)
  apply Nat.mul_lt_mul_of_pos_right _ (Nat.succ_pos e)
  exact (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hy₁ h₃) hnp).trans_eq (by ring)

def K (w : ℕ) := 2*6^w
def tailBound (w s x : ℕ) := (2*(w+1)*s*x*T x*(K w)^w)^(K w)

theorem absorb {A E z : ℕ} (hz : 0<z) (he : 0<E) (h : z ≤ (A*T z)^E) :
    z ≤ (A*(2*E)^W z)^(2*E) := by
  have hu := T_power hz (show 0<2*E by omega)
  apply Nat.le_of_mul_le_mul_right _ hz
  calc
    _ ≤ (A*T z)^E*(A*T z)^E := Nat.mul_le_mul h h
    _ = A^(2*E)*(T z)^(2*E) := by rw [←pow_add,←two_mul,mul_pow]
    _ ≤ A^(2*E)*(((2*E)^(2*E))^W z*z) := Nat.mul_le_mul_left _ hu
    _ = _ := by rw [mul_pow A, ←pow_mul, ←pow_mul, Nat.mul_comm (W z), mul_assoc];ring

theorem poly_tail {n s y x z : ℕ} (hx : 0<x) (hz : 0<z) (hc : x.Coprime z)
    (hn : n=x*z) (hs : 0<s) (ha : a n=(σ 1 n:ℤ)) (hy : s*u n=n*y) :
    z ≤ tailBound (W z) s x := by
  subst n
  obtain ⟨v,hv',hv,he,_⟩:=mass (Nat.mul_pos hx hz) hs ha hy
  unfold tailBound K
  apply absorb hz (pow_pos (by decide : 0<6) _)
  apply le_trans (scale_bound hx hz hc hs hv)
  apply Nat.pow_le_pow_left
  have ht := tpos hx
  have hu := tpos hz
  rw [Tmul hx hz hc] at he
  calc
    _ ≤ (W z+1)*x*v := by
      rw [add_mul,add_mul,one_mul]
      have h₀:=Nat.mul_pos hx hv'
      omega
    _ ≤ (W z+1)*x*(2*s*(T x*T z)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

def A (w x : ℕ) := 2*(max 1 w)*x*T x

theorem A_pos {x : ℕ} (hx : 0<x) (w : ℕ) : 0<A w x := by
  have h:=tpos hx
  unfold A
  positivity

theorem sharp {n s y x z : ℕ} (hx : 0<x) (hz : 0<z) (hc : x.Coprime z)
    (hn : n=x*z) (hs : 0<s) (ha : a n=(σ 1 n:ℤ)) (hy : s*u n=n*y) :
    z ≤ (A (W z) x*s*T z)^(6^W z) := by
  subst n
  have hnp:=Nat.mul_pos hx hz
  have hy' : 0<y := Nat.pos_of_mul_pos_left (hy ▸ Nat.mul_pos hs (upos hnp) : 0<x*z*y)
  obtain ⟨v,hv',hv,he,_⟩:=mass hnp hs ha hy
  apply le_trans (scale_bound hx hz hc hs hv)
  apply Nat.pow_le_pow_left
  rw [Tmul hx hz hc] at he
  have hm : 0<max 1 (W z) := by omega
  unfold A
  apply Nat.succ_le_of_lt
  calc
    _ ≤ max 1 (W z)*x*v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))
    _ < max 1 (W z)*x*(2*s*(T x*T z)) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hm hx)
    _ = _ := by ring

theorem sharp_height {n s y x z : ℕ} (hx : 0<x) (hz : 0<z) (hc : x.Coprime z)
    (hn : n=x*z) (hs : 0<s) (ha : a n=(σ 1 n:ℤ)) (hy : s*u n=n*y) :
    z ≤ (A (W z) x*s*K (W z)^W z)^K (W z) :=
  absorb hz (pow_pos (by decide : 0<6) _) (sharp hx hz hc hn hs ha hy)

theorem tau_cost {z a e j : ℕ} (hz : 0<z) (he : 0<e)
    (h : z ≤ (a*T z)^e) : T z^j ≤ a*((j+1)*e)^((j+1)*W z) := by
  have ht := tpos hz
  have h₀ := T_power hz (show 0<(j+1)*e by positivity)
  have h₁ : (T z)^(j+1) ≤ a*((j+1)*e)^((j+1)*W z)*T z := by
    apply (Nat.pow_le_pow_iff_left he.ne').mp
    calc
      _ = (T z)^((j+1)*e) := (pow_mul _ _ _).symm
      _ ≤ (((j+1)*e)^((j+1)*e))^W z*z := h₀
      _ ≤ (((j+1)*e)^((j+1)*e))^W z*(a*T z)^e := Nat.mul_le_mul_left _ h
      _ = _ := by
        rw [←pow_mul,show (j+1)*e*W z=(j+1)*W z*e by ring,pow_mul _ ((j+1)*W z) e,
          ←mul_pow]
        ring
  rw [pow_succ] at h₁
  exact Nat.le_of_mul_le_mul_right h₁ ht

theorem sharp_tau {n s y x z : ℕ} (hx : 0<x) (hz : 0<z) (hc : x.Coprime z)
    (hn : n=x*z) (hs : 0<s) (ha : a n=(σ 1 n:ℤ)) (hy : s*u n=n*y) :
    T z ≤ A (W z) x*s*K (W z)^(2*W z) := by
  simpa only [pow_one,K] using tau_cost (j:=1) hz (pow_pos (by decide : 0<6) _) 
    (sharp hx hz hc hn hs ha hy)

theorem bill {a P Q s t : ℕ} (h₀ : a*P^2<s*t) (h₁ : t^3 ≤ a*s*(Q*P)^4) :
    a*P < s^2 * Q^2 := by
  by_contra! h
  have h₂ : (s^2 * Q^2)^2 ≤ (a*P)^2 := Nat.pow_le_pow_left h 2
  apply (Nat.pow_lt_pow_left h₀ (by decide : 3≠0)).not_ge
  calc
    _ = s^3*t^3 := mul_pow _ _ _
    _ ≤ s^3*(a*s*(Q*P)^4) := Nat.mul_le_mul_left _ h₁
    _ = (a*P^4)*(s^2 * Q^2)^2 := by ring
    _ ≤ (a*P^4)*(a*P)^2 := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

theorem giant_bill {n s y x z : ℕ} (hx : 0<x) (hz : 0<z) (hc : x.Coprime z)
    (hn : n=x*z) (hs : 0<s) (ha : a n=(σ 1 n:ℤ)) (hy : s*u n=n*y)
    (hg : (A (W z) x*K (W z)^W z)^K (W z) < z) :
    A (W z) x*K (W z)^W z < s^2*4^W z := by
  let a := A (W z) x
  let P := K (W z)^W z
  let Q := 2^W z
  have he : 0<6^W z := by positivity
  have h := sharp hx hz hc hn hs ha hy
  have h₀ : a*P^2<s*T z := by
    by_contra! h₀'
    apply hg.not_ge
    unfold K
    apply le_trans h
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    change a*s*T z ≤ (a*P)^2
    calc
      _ = a*(s*T z) := mul_assoc _ _ _
      _ ≤ a*(a*P^2) := Nat.mul_le_mul_left _ h₀'
      _ = _ := by ring
  have h₁ : T z^3 ≤ a*s*(Q*P)^4 := by
    apply le_trans (tau_cost (j:=3) hz he h)
    dsimp only [a,P,Q,K]
    rw [←mul_pow,show 2*(2*6^W z)=4*6^W z by ring,←pow_mul,Nat.mul_comm (W z) 4]
  have h₂:=bill h₀ h₁
  rw [show 4^W z=Q^2 by dsimp [Q];rw [←pow_mul,Nat.mul_comm (W z) 2,pow_mul];rfl]
  exact h₂

theorem giant_global {n s y : ℕ} (hn : 0<n) (hw : 0<W n) (hs : 0<s)
    (ha : a n=(σ 1 n:ℤ)) (hy : s*u n=n*y)
    (hg : (2*W n*K (W n)^W n)^K (W n) < n) :
    2*W n*K (W n)^W n < s^2*4^W n := by
  have h : A (W n) 1 = 2*W n := by simp [A,T,max_eq_right (show 1≤W n by omega)]
  rw [←h] at hg ⊢
  exact giant_bill (by decide : 0<1) hn (Nat.coprime_one_left _)
     (one_mul n).symm hs ha hy hg

end IndependentR15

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
#print axioms IndependentR15.line_pp
#print axioms IndependentR15.castf
#print axioms IndependentR15.fpos
#print axioms IndependentR15.upos
#print axioms IndependentR15.tpos
#print axioms IndependentR15.Tpp
#print axioms IndependentR15.Tmul
#print axioms IndependentR15.umul
#print axioms IndependentR15.fmul
#print axioms IndependentR15.flo
#print axioms IndependentR15.ulo
#print axioms IndependentR15.form
#print axioms IndependentR15.geo
#print axioms IndependentR15.link
#print axioms IndependentR15.copu
#print axioms IndependentR15.copf
#print axioms IndependentR15.gcd_cost
#print axioms IndependentR15.atom_lcm
#print axioms IndependentR15.atom_cube
#print axioms IndependentR15.SupportSum19.mul
#print axioms IndependentR15.SupportSum19.pp
#print axioms IndependentR15.Wmul
#print axioms IndependentR15.Wpp
#print axioms IndependentR15.todo_mul
#print axioms IndependentR15.todo_pp
#print axioms IndependentR15.todo_max
#print axioms IndependentR15.mono_todo
#print axioms IndependentR15.done_bound
#print axioms IndependentR15.basic_power
#print axioms IndependentR15.T_power
#print axioms IndependentR15.Rmul
#print axioms IndependentR15.Rpp
#print axioms IndependentR15.bills_mul
#print axioms IndependentR15.bills_pp
#print axioms IndependentR15.rate_step
#print axioms IndependentR15.Rstep
#print axioms IndependentR15.bills_one
#print axioms IndependentR15.bills_pos
#print axioms IndependentR15.ends
#print axioms IndependentR15.done_value
#print axioms IndependentR15.Approx.mul
#print axioms IndependentR15.fpp_strict
#print axioms IndependentR15.local_charge
#print axioms IndependentR15.local_next
#print axioms IndependentR15.approx_pp
#print axioms IndependentR15.approx_all
#print axioms IndependentR15.reveal
#print axioms IndependentR15.potential_step
#print axioms IndependentR15.scale_bound
#print axioms IndependentR15.mass
#print axioms IndependentR15.atom
#print axioms IndependentR15.absorb
#print axioms IndependentR15.poly_tail
#print axioms IndependentR15.A_pos
#print axioms IndependentR15.sharp
#print axioms IndependentR15.sharp_height
#print axioms IndependentR15.tau_cost
#print axioms IndependentR15.sharp_tau
#print axioms IndependentR15.bill
#print axioms IndependentR15.giant_bill
#print axioms IndependentR15.giant_global

end OeisA245212
