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
namespace IndependentR18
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

theorem fsub {n x y : ℕ} (hx : 0<x) (hy : 0<y) (hc : x.Coprime y)
    (hn : n=x*y) (ha : a n=(σ 1 n:ℤ)) :
    f x < 2*x*T x := by
  subst n
  have h:=form (Nat.mul_pos hx hy) ha
  have hs:=upos (Nat.mul_pos hx hy)
  rw [fmul hx hy hc, Tmul hx hy hc] at h
  apply Nat.lt_of_mul_lt_mul_right (a:=y*T y)
  calc
    _ ≤ f x*f y := Nat.mul_le_mul_left _ (flo hy)
    _ < 2*(x*y)*(T x*T y) := by omega
    _ = _ := by ring

theorem ulef {x : ℕ} (hx : 0<x) : u x ≤ f x := by
  have h:= (S_le_P x).trans (P_le_F hx)
  rw [←castf hx] at h
  exact_mod_cast h

theorem strip {z s c d : ℕ} (hc : 0<c)
    (h : ∀ q∈z.primeFactors, c<q) (hz : 0<z) (hd : z∣s*(c*d)) : z∣s*d := by
  have ht : z.Coprime c := by
    apply Nat.coprime_of_dvd'
    intro q hp hq hc'
    exact False.elim ((h q (Nat.mem_primeFactors.mpr ⟨hp,hq,hz.ne'⟩)).not_ge (Nat.le_of_dvd hc hc'))
  rw [mul_left_comm] at hd
  exact ht.dvd_of_dvd_mul_left hd

theorem pass {n s y x b z : ℕ} (hx : 0<x) (hb : 0<b) (hz : 0<z)
    (hc : x.Coprime (b*z)) (hd : b.Coprime z) (hn : n=x*(b*z))
    (hs : 0<s) (ha : a n=(σ 1 n:ℤ)) (hy : s*u n=n*y)
    (hm : ∀ q∈z.primeFactors, f x<q ∧ f b<q) :
    z∣s*u z ∧ z∣s*f z := by
  subst n
  have hp:=Nat.mul_pos hb hz
  obtain ⟨v,_,hv,_,_⟩:=mass (Nat.mul_pos hx hp) hs ha hy
  have h₁ : z∣s*u (x*(b*z)) := by
    rw [hy];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
  have h₂ : z∣s*f (x*(b*z)) := by
    rw [hv];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
  rw [umul hc,umul hd] at h₁
  rw [fmul hx hp hc,fmul hb hz hd] at h₂
  constructor
  · exact strip (upos hb) (fun q hq => (ulef hb).trans_lt (hm q hq).2) hz
      (strip (upos hx) (fun q hq => (ulef hx).trans_lt (hm q hq).1) hz h₁)
  · exact strip (fpos hb) (fun q hq => (hm q hq).2) hz
      (strip (fpos hx) (fun q hq => (hm q hq).1) hz h₂)

theorem separated {n s y x b z p : ℕ} (hx : 0<x) (hb : x<b) (hz : 0<z)
    (hc : x.Coprime (b*z)) (hd : b.Coprime z) (hn : n=x*(b*z))
    (hs : 0<s) (ha : a n=(σ 1 n:ℤ)) (hy : s*u n=n*y)
    (hm : ∀ q∈z.primeFactors, p*b<q ∧ (p-1)*f b<q)
    (hp : 2≤p) (he : T x*T z≤2*(p-2)) (ht : 4≤T z) :
    z∣s*u z ∧ z∣s*f z := by
  have hb':=hx.trans hb
  have hf := fsub hx (Nat.mul_pos hb' hz) hc hn ha
  have h₀:=Nat.mul_le_mul_left (T x) ht
  have h₁ : 2*T x ≤p := by omega
  apply pass hx hb' hz hc hd hn hs ha hy
  intro q hq
  obtain ⟨hq₁,hq₂⟩:=hm q hq
  constructor
  · apply lt_trans hf
    rw [mul_right_comm]
    exact (Nat.mul_le_mul h₁ hb.le).trans_lt hq₁
  · exact (Nat.le_mul_of_pos_left _ (by omega : 0<p-1)).trans_lt hq₂


def blk (z p : ℕ) := p^z.factorization p

theorem big {p z : ℕ} (hp : p∈z.primeFactors) : 1<blk z p :=
  Nat.one_lt_pow (support_pos hp).ne' (Nat.prime_of_mem_primeFactors hp).one_lt

theorem bpos {p z : ℕ} (hp : p∈z.primeFactors) : 0<blk z p :=
  lt_trans Nat.zero_lt_one (big hp)

theorem Bprod {z : ℕ} (hz : 0<z) : (∏ p∈z.primeFactors, blk z p)=z :=
  (Nat.prod_primeFactors_pow_factorization hz.ne').symm

theorem split_mul {z : ℕ} (hz : 0<z) (g : ℕ → ℕ) (h₁ : g 1=1)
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

theorem Tprod {z : ℕ} (hz : 0<z) : (∏ p∈z.primeFactors,T (blk z p))=T z :=
  split_mul hz T (by simp [T]) Tmul

theorem uprod {z : ℕ} (hz : 0<z) : (∏ p∈z.primeFactors,u (blk z p))=u z :=
  split_mul hz u (by simp [u]) (fun _ _ h => umul h)

theorem fprod {z : ℕ} (hz : 0<z) : (∏ p∈z.primeFactors,f (blk z p))=f z :=
  split_mul hz f (by norm_num [f,F,P]) fmul

theorem strict_u {z : ℕ} (hz : 1<z) : z<u z := by
  unfold u
  rw [ArithmeticFunction.sigma_one_apply,
      ← Nat.cons_self_properDivisors (show 0 < z by omega).ne', sum_cons]
  exact lt_add_of_pos_right _ (Finset.sum_pos' (fun i _ => Nat.zero_le i)
    ⟨1, Nat.mem_properDivisors.mpr ⟨one_dvd _, hz⟩, by decide⟩)

theorem strict_f {z : ℕ} (hz : 1<z) : T z*z<f z := by
  have h:=H_pos hz
  unfold H P at h
  rw [←castf (show 0<z by omega)] at h
  rw [mul_comm]
  exact_mod_cast sub_pos.mp h

theorem max_f {z : ℕ} (hz : 0<z) : f z≤T z*u z := by
  suffices F z≤(T z:ℤ)*S z by
    rw [←castf hz] at this
    exact_mod_cast this
  unfold F S
  rw [ArithmeticFunction.sigma_one_apply,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have ht : T d ≤ T z := Finset.card_le_card
    (Nat.divisors_subset_of_dvd hz.ne' (Nat.mem_divisors.mp hd).1)
  simp only [P]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (Int.natCast_nonneg d)

def Narrow (z : ℕ) := T z*(u z-z)<z

theorem slim {z : ℕ} (hz : 0<z) (hn : Narrow z) : T z*u z<(T z+1)*z := by
  unfold Narrow at hn
  have :=ulo hz
  rw [Nat.mul_sub_left_distrib] at hn
  rw [add_mul,one_mul]
  omega

theorem below {z : ℕ} {C : Finset ℕ} (hz : 0<z) (hc : C⊆z.primeFactors) :
    (∏ p∈C,T (blk z p)) ≤ T z := by
  rw [←Tprod hz]
  rw [←Finset.prod_sdiff hc]
  exact Nat.le_mul_of_pos_left _ (Finset.prod_pos (fun p hp =>
    tpos (bpos (Finset.mem_sdiff.mp hp).1)))

theorem short {z h : ℕ} {C : Finset ℕ} (hz : 0<z) (hn : Narrow z)
    (hc : C⊆z.primeFactors) (hh : h≤T z) :
    h*(∏ p∈C,u (blk z p)) < (h+1)*(∏ p∈C,blk z p) := by
  let E := z.primeFactors \ C
  let x := ∏ p∈C,blk z p
  let y := ∏ p∈E,blk z p
  let v := ∏ p∈C,u (blk z p)
  let w := ∏ p∈E,u (blk z p)
  have he (p : ℕ) (hp : p∈E) := (Finset.mem_sdiff.mp hp).1
  have hyw : y≤w := Finset.prod_le_prod' (fun p hp => ulo (bpos (he p hp)))
  have hxy : y*x=z := (Finset.prod_sdiff hc).trans (Bprod hz)
  have hwv : w*v=u z := (Finset.prod_sdiff hc).trans (uprod hz)
  apply Nat.lt_of_mul_lt_mul_left (a:=y)
  have hu : h*u z<(h+1)*z := by
    have h₁ : h*(u z-z)<z := lt_of_le_of_lt (Nat.mul_le_mul_right _ hh) hn
    rw [Nat.mul_sub_left_distrib] at h₁
    rw [add_mul,one_mul];omega
  calc
    _ = h*(y*v) := by dsimp [v];ring
    _ ≤ h*(w*v) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hyw)
    _ = h*u z := by rw [hwv]
    _ < (h+1)*z := hu
    _ = (h+1)*(y*x) := by rw [hxy]
    _ = _ := by dsimp [x];ring

theorem no_integer {A B H : ℕ} (h₁ : H*B<A) (h₂ : A<(H+1)*B) : ¬B∣A := by
  rintro ⟨k,hk⟩
  rw [hk, mul_comm B] at h₁ h₂
  have hu:=Nat.lt_of_mul_lt_mul_right h₁
  have hl:=Nat.lt_of_mul_lt_mul_right h₂
  omega

theorem no_cover {z : ℕ} {C : Finset ℕ} (hz : 0<z) (hn : Narrow z)
    (hc : C⊆z.primeFactors) (he : C.Nonempty) (g : ℕ → ℕ)
    (hg : ∀ p∈C, g p=u (blk z p) ∨ g p=f (blk z p)) :
    ¬ (∏ p∈C,blk z p)∣(∏ p∈C,g p) := by
  let b := blk z
  let h (p : ℕ) := if g p=u (b p) then 1 else T (b p)
  have hpos (p : ℕ) (hp : p∈C) : 0<h p := by
    unfold h;split_ifs
    · exact Nat.one_pos
    · exact tpos (bpos (hc hp))
  have ht (p : ℕ) (hp : p∈C) : h p ≤ T (b p) := by
    unfold h;split_ifs
    · exact tpos (bpos (hc hp))
    · exact le_rfl
  have hb (p : ℕ) (hp : p∈C) : h p*b p<g p ∧ g p≤h p*u (b p) := by
    have h₀ : 1<b p :=big (hc hp)
    unfold h
    split_ifs with heq
    · rw [heq,one_mul,one_mul]
      exact ⟨strict_u h₀,le_rfl⟩
    · rw [(hg p hp).resolve_left heq]
      exact ⟨strict_f h₀,max_f (by change 0<b p;omega)⟩
  apply no_integer (H:=∏ p∈C,h p)
  · rw [←Finset.prod_mul_distrib]
    obtain ⟨p,hp⟩:=he
    exact Finset.prod_lt_prod (fun q hq => Nat.mul_pos (hpos q hq) (bpos (hc hq)))
      (fun q hq => (hb q hq).1.le) ⟨p,hp,(hb p hp).1⟩
  · have hh := (Finset.prod_le_prod' ht).trans (below hz hc)
    apply lt_of_le_of_lt _ (short hz hn hc hh)
    rw [←Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' (fun p hp => (hb p hp).2)

def Takes (z p q : ℕ) := blk z p∣u (blk z q) ∨ blk z p∣f (blk z q)

theorem cycle {C : Finset ℕ} (he : C.Nonempty)
    (g : ℕ → ℕ) (h : ∀ p∈C, g p∈C) :
    ∃ D : Finset ℕ, D⊆C ∧ D.Nonempty ∧ D.image g=D := by
  let L := C.powerset.filter fun D => D.Nonempty ∧ D.image g⊆D
  have hl : C∈L := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl,he,
    Finset.image_subset_iff.mpr h⟩
  obtain ⟨D,hd,hd'⟩:=Finset.exists_min_image L Finset.card ⟨C,hl⟩
  obtain ⟨hd₀,hd₁,hd₂⟩:=Finset.mem_filter.mp hd
  have hc:=Finset.mem_powerset.mp hd₀
  have h₀ : D.image g∈L := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.Subset.trans hd₂ hc),hd₁.image _,Finset.image_mono g hd₂⟩
  exact ⟨D,hc,hd₁,Finset.eq_of_subset_of_card_le hd₂ (hd' _ h₀)⟩

theorem sink {z : ℕ} {C : Finset ℕ} (hz : 0<z) (hn : Narrow z)
    (hc : C⊆z.primeFactors) (he : C.Nonempty) :
    ∃ p∈C, ∀ q∈C, ¬Takes z p q := by
  classical
  by_contra! h
  have h₀ (p : ℕ) : ∃ q, p∈C → q∈C ∧ Takes z p q := by
    by_cases hp : p∈C
    · obtain ⟨q,hq,hq'⟩:=h p hp
      exact ⟨q,fun _ => ⟨hq,hq'⟩⟩
    · exact ⟨p,fun hh => False.elim (hp hh)⟩
  choose g hg using h₀
  obtain ⟨D,hd,hd',hi⟩:=cycle he g (fun p hp => (hg p hp).1)
  have hi' : Set.InjOn g ↑D := Finset.card_image_iff.mp (by rw [hi])
  let G (q : ℕ) := if ∃ p∈D, g p=q ∧ blk z p∣u (blk z q) then
    u (blk z q) else f (blk z q)
  apply no_cover hz hn (Finset.Subset.trans hd hc) hd' G (by
    intro p hp;unfold G; split_ifs <;> simp)
  conv_rhs => rw [←hi,Finset.prod_image hi']
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  unfold G
  split_ifs with hdv
  · obtain ⟨q,hq,hgq,hq'⟩:=hdv
    have eq : q=p := hi' hq hp hgq
    subst q
    exact hq'
  · exact ((hg p (hd hp)).2).resolve_left (fun h' => hdv ⟨p,hp,rfl,h'⟩)

def Rough (z : ℕ) := ∀ p ∈ z.primeFactors, T z<p
def Covers (z s : ℕ) := z∣s*u z ∧ z∣s*f z

theorem self_free {z p : ℕ} (hp : p∈z.primeFactors) :
    ¬p∣u (blk z p) ∧ ¬p∣f (blk z p) := by
  have h₀:=Nat.prime_of_mem_primeFactors hp
  exact ⟨h₀.coprime_iff_not_dvd.mp (copu h₀ _),h₀.coprime_iff_not_dvd.mp (copf h₀ _)⟩

theorem off {z p q : ℕ} (hz : 0<z) (hr : Rough z)
    (hp : p∈z.primeFactors) (hq : q∈z.primeFactors) :
    ¬p∣u (blk z q) ∨ ¬p∣f (blk z q) := by
  by_cases h : p∣u (blk z q)
  · right
    intro hf
    have ht : T (blk z q)≤T z := by
      simpa only [Finset.prod_singleton] using
        (below hz (Finset.singleton_subset_iff.mpr hq))
    rw [blk,Tpp (Nat.prime_of_mem_primeFactors hq)] at ht
    have h₁ := (Nat.dvd_gcd hf h).trans
      (gcd_cost (Nat.prime_of_mem_primeFactors hq) (z.factorization q))
    exact (hr p hp).not_ge ((Nat.le_of_dvd (Nat.succ_pos _) h₁).trans ht)
  · exact Or.inl h

theorem one_paid {z s : ℕ} (hz : 1<z) (hn : Narrow z) (h : Covers z s) :
    ∃c∈z.primeFactors,c∣s := by
  by_contra! hd
  have hz' : 0<z := by omega
  have hc : z.Coprime s := by
    apply Nat.coprime_of_dvd'
    intro p hp h₀ h₁
    exact False.elim (hd p (Nat.mem_primeFactors.mpr ⟨hp,h₀,hz'.ne'⟩) h₁)
  have hu:=strict_u hz
  have ht:=tpos hz'
  have h₁ : (u z-z)<z := lt_of_le_of_lt (Nat.le_mul_of_pos_left (u z-z) ht) hn
  have h₂ := Nat.eq_of_dvd_of_lt_two_mul (upos hz').ne' (hc.dvd_of_dvd_mul_left h.1) (by omega)
  omega

theorem split_block {z p : ℕ} {C : Finset ℕ} (hp : p∈z.primeFactors)
    (g : ℕ → ℕ) (hs : ¬p∣g p)
    (hd : blk z p∣∏ q∈C,g q) (hn : ∀q∈C, ¬blk z p∣g q) :
    2≤z.factorization p ∧ ∃ q∈C, ∃ r∈C,
      q≠p ∧ r≠p ∧ q≠r ∧ p∣g q ∧ p∣g r := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have he := support_pos hp
  have hd' : p∣∏ q∈C,g q := (dvd_pow_self p he.ne').trans hd
  obtain ⟨q,hq,hq'⟩:= (hp'.prime.dvd_finsetProd_iff g).mp hd'
  have h₀ : 2≤z.factorization p := by
    by_contra! hh
    have h₁:=hn q hq
    rw [blk,show z.factorization p=1 by omega,pow_one] at h₁
    exact h₁ hq'
  have h₁ : p∣∏ r∈C.erase q,g r := by
    by_contra hh
    have hc:=(hp'.coprime_iff_not_dvd.mpr hh).pow_left (z.factorization p)
    rw [←Finset.prod_erase_mul C g hq] at hd
    exact hn q hq (hc.dvd_of_dvd_mul_left hd)
  obtain ⟨r,hr,hr'⟩:= (hp'.prime.dvd_finsetProd_iff g).mp h₁
  obtain ⟨hrq,hr⟩:=Finset.mem_erase.mp hr
  exact ⟨h₀,q,hq,r,hr,fun h => hs (h ▸ hq'),fun h => hs (h ▸ hr'),hrq.symm,hq',hr'⟩

def Fork (z c : ℕ) :=
  ∃ p∈z.primeFactors.erase c, 2≤z.factorization p ∧
    ∃ q∈z.primeFactors.erase c, ∃ r∈z.primeFactors.erase c,
      q≠p ∧ r≠p ∧ q≠r ∧
      ((p∣u (blk z q) ∧ p∣u (blk z r)) ∨ (p∣f (blk z q) ∧ p∣f (blk z r)))

theorem forced_fork {z s c : ℕ} (hz : 0<z) (hn : Narrow z) (hr : Rough z)
    (h : Covers z s) (hc : c∈z.primeFactors)
    (he : (z.primeFactors.erase c).Nonempty)
    (hu : ∀ q∈z.primeFactors.erase c,¬q∣s) : Fork z c := by
  let C := z.primeFactors.erase c
  have hsub : C⊆z.primeFactors := Finset.erase_subset _ _
  obtain ⟨p,hp,hp'⟩:=sink hz hn hsub he
  have h₀:=hsub hp
  have hb : blk z p∣z := by
    conv_rhs => rw [←Bprod hz]
    exact Finset.dvd_prod_of_mem (blk z) h₀
  have hh := ((Nat.prime_of_mem_primeFactors h₀).coprime_iff_not_dvd.mpr
    (hu p hp)).pow_left (z.factorization p)
  have hself:=self_free h₀
  rcases off hz hr h₀ hc with a|a
  · let g := fun q => u (blk z q)
    have hd : blk z p∣∏ q∈z.primeFactors,g q := by
      dsimp [g];rw [uprod hz]
      exact hh.dvd_of_dvd_mul_left (hb.trans h.1)
    rw [←Finset.prod_erase_mul z.primeFactors g hc] at hd
    have hd' := ((Nat.prime_of_mem_primeFactors h₀).coprime_iff_not_dvd.mpr a).pow_left
      (z.factorization p)
    obtain ⟨h₁,q,hq,r,hrr,hqp,hrp,hqr,hq',hr'⟩ :=
      split_block (C:=C) h₀ g hself.1 (hd'.dvd_of_dvd_mul_right hd)
        (fun q hq h => hp' q hq (Or.inl h))
    exact ⟨p,hp,h₁,q,hq,r,hrr,hqp,hrp,hqr,Or.inl ⟨hq',hr'⟩⟩
  · let g := fun q => f (blk z q)
    have hd : blk z p∣∏ q∈z.primeFactors,g q := by
      dsimp [g];rw [fprod hz]
      exact hh.dvd_of_dvd_mul_left (hb.trans h.2)
    rw [←Finset.prod_erase_mul z.primeFactors g hc] at hd
    have hd' := ((Nat.prime_of_mem_primeFactors h₀).coprime_iff_not_dvd.mpr a).pow_left
      (z.factorization p)
    obtain ⟨h₁,q,hq,r,hrr,hqp,hrp,hqr,hq',hr'⟩ :=
      split_block (C:=C) h₀ g hself.2 (hd'.dvd_of_dvd_mul_right hd)
        (fun q hq h => hp' q hq (Or.inr h))
    exact ⟨p,hp,h₁,q,hq,r,hrr,hqp,hrp,hqr,Or.inr ⟨hq',hr'⟩⟩

def Two (z s : ℕ) :=
  ∃ c∈z.primeFactors,∃ p∈z.primeFactors,c≠p ∧ c∣s ∧ p∣s

theorem fork_size {z c : ℕ} (hc : c∈z.primeFactors) (hf : Fork z c) :
    4≤z.primeFactors.card := by
  obtain ⟨p,hp,_,q,hq,r,hr,hqp,hrp,hqr,_⟩:=hf
  let V := z.primeFactors.erase c
  have he : ({q,r,p} : Finset ℕ) ⊆ V := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with h|h|h <;> subst i <;> assumption
  have hq' : q∉({r,p} : Finset ℕ) := by simp [hqr,hqp]
  have hr' : r∉({p} : Finset ℕ) := by simp [hrp]
  have h := Finset.card_le_card he
  rw [Finset.card_insert_of_notMem hq',Finset.card_insert_of_notMem hr',
    Finset.card_singleton] at h
  unfold V at h
  have :=Finset.card_erase_add_one hc
  omega

theorem alternative {z s : ℕ} (hz : 1<z) (hn : Narrow z) (hr : Rough z)
    (h : Covers z s) (hw : 2≤z.primeFactors.card) :
    Two z s ∨ ∃ c∈z.primeFactors,c∣s ∧ Fork z c := by
  obtain ⟨c,hc,hd⟩:=one_paid hz hn h
  by_cases h₂ : Two z s
  · exact Or.inl h₂
  have hn₁ : (z.primeFactors.erase c).Nonempty :=
    (Finset.erase_nonempty hc).mpr (Finset.one_lt_card.mp hw)
  right
  refine ⟨c,hc,hd,forced_fork (by omega) hn hr h hc hn₁ ?_⟩
  intro q hq hq'
  obtain ⟨hqc,hq⟩:=Finset.mem_erase.mp hq
  exact h₂ ⟨c,hc,q,hq,hqc.symm,hd,hq'⟩

theorem small_support {z s : ℕ} (hz : 1<z) (hn : Narrow z) (hr : Rough z)
    (h : Covers z s) (hw : 2≤z.primeFactors.card) (hw' : z.primeFactors.card≤3) :
    Two z s := by
  rcases alternative hz hn hr h hw with h' | ⟨_,hc,_,hf⟩
  · exact h'
  · have :=fork_size hc hf
    omega

theorem away {z : ℕ} (hz : 1<z) (hp : ∀ p∈z.primeFactors,(T z)^2<p) :
    Narrow z ∧ Rough z := by
  have hz' : 0<z := by omega
  have ht := tpos hz'
  have hm : u z=z+∑ d∈z.properDivisors,d := by
    rw [u,ArithmeticFunction.sigma_one_apply,← Nat.cons_self_properDivisors hz'.ne',sum_cons]
  have hf : ((T z)^2+1)*(u z-z) ≤ T z*z := by
    rw [hm,Nat.add_sub_cancel_left,Finset.mul_sum]
    calc
      _ ≤ ∑ _d∈z.properDivisors,z := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨⟨k,hk⟩,hle⟩:=Nat.mem_properDivisors.mp hd
        have hk' : 1<k := by
          by_contra! hh
          have h₀ := Nat.mul_le_mul_left d hh
          omega
        have hkp : k.minFac∈z.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),
            hk.symm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd k) d,hz'.ne'⟩
        have h₁ : (T z)^2+1≤k :=
          le_trans (hp _ hkp) (Nat.minFac_le (by omega))
        exact (Nat.mul_le_mul_right d h₁).trans (by rw [mul_comm k,←hk])
      _ ≤ _ := by
        rw [Finset.sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Finset.card_le_card Nat.properDivisors_subset_divisors)
  constructor
  · unfold Narrow
    apply Nat.lt_of_mul_lt_mul_left (a:=T z)
    rw [←mul_assoc,←sq]
    have h₀:= strict_u hz
    rw [add_mul,one_mul] at hf
    omega
  · intro p h
    exact lt_of_le_of_lt (Nat.le_pow (by decide : 0<2)) (hp p h)

theorem two_cost {z s M : ℕ} (hs : 0<s) (h : Two z s)
    (hm : ∀ p∈z.primeFactors, M<p) : M^2<s := by
  obtain ⟨p,hp,q,hq,hpq,hp',hq'⟩:=h
  have h₁:= Nat.prime_of_mem_primeFactors hp
  have h₂:= Nat.prime_of_mem_primeFactors hq
  have hc := h₁.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq h₁ h₂).mp hpq)
  rw [sq]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (hm p hp) (hm q hq))
    (Nat.le_of_dvd hs (hc.mul_dvd_of_dvd_of_dvd hp' hq'))

theorem separated_three {n s y x b z p : ℕ} (hx : 0<x) (hb : x<b) (hz : 1<z)
    (hc : x.Coprime (b*z)) (hd : b.Coprime z) (hn : n=x*(b*z))
    (hs : 0<s) (ha : a n=(σ 1 n:ℤ)) (hy : s*u n=n*y)
    (hm : ∀ q∈z.primeFactors, p*b<q ∧ (p-1)*f b<q)
    (hp : 2≤p) (hb' : p^2≤b) (he : T x*T z≤2*(p-2)) (ht : 4≤T z)
    (hw : 2≤z.primeFactors.card) (hw' : z.primeFactors.card≤3) :
    Two z s ∧ ((p-1)*f b)^2 < s := by
  have hv : Covers z s :=separated hx hb (by omega) hc hd hn hs ha hy hm hp he ht
  have ht' := (Nat.le_mul_of_pos_left _ (tpos hx)).trans he
  have h₀ : (T z)^2≤p*b := by
    apply le_trans (Nat.pow_le_pow_left ht' 2)
    apply le_trans _ (Nat.mul_le_mul_left _ hb')
    have h₂ : 4≤p := by omega
    rw [mul_pow]
    exact Nat.mul_le_mul h₂ (Nat.pow_le_pow_left (Nat.sub_le p 2) _)
  obtain ⟨h₁,h₂⟩:=away hz (fun q hq => h₀.trans_lt (hm q hq).1)
  have h₃ :=small_support hz h₁ h₂ hv hw hw'
  exact ⟨h₃,two_cost hs h₃ (fun q hq => (hm q hq).2)⟩

end IndependentR18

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
#print axioms IndependentR18.line_pp
#print axioms IndependentR18.castf
#print axioms IndependentR18.fpos
#print axioms IndependentR18.upos
#print axioms IndependentR18.tpos
#print axioms IndependentR18.Tpp
#print axioms IndependentR18.Tmul
#print axioms IndependentR18.umul
#print axioms IndependentR18.fmul
#print axioms IndependentR18.flo
#print axioms IndependentR18.ulo
#print axioms IndependentR18.form
#print axioms IndependentR18.geo
#print axioms IndependentR18.link
#print axioms IndependentR18.copu
#print axioms IndependentR18.copf
#print axioms IndependentR18.gcd_cost
#print axioms IndependentR18.atom_lcm
#print axioms IndependentR18.atom_cube
#print axioms IndependentR18.mass
#print axioms IndependentR18.fsub
#print axioms IndependentR18.ulef
#print axioms IndependentR18.strip
#print axioms IndependentR18.pass
#print axioms IndependentR18.separated
#print axioms IndependentR18.big
#print axioms IndependentR18.bpos
#print axioms IndependentR18.Bprod
#print axioms IndependentR18.split_mul
#print axioms IndependentR18.Tprod
#print axioms IndependentR18.uprod
#print axioms IndependentR18.fprod
#print axioms IndependentR18.strict_u
#print axioms IndependentR18.strict_f
#print axioms IndependentR18.max_f
#print axioms IndependentR18.slim
#print axioms IndependentR18.below
#print axioms IndependentR18.short
#print axioms IndependentR18.no_integer
#print axioms IndependentR18.no_cover
#print axioms IndependentR18.cycle
#print axioms IndependentR18.sink
#print axioms IndependentR18.self_free
#print axioms IndependentR18.off
#print axioms IndependentR18.one_paid
#print axioms IndependentR18.split_block
#print axioms IndependentR18.forced_fork
#print axioms IndependentR18.fork_size
#print axioms IndependentR18.alternative
#print axioms IndependentR18.small_support
#print axioms IndependentR18.away
#print axioms IndependentR18.two_cost
#print axioms IndependentR18.separated_three

end OeisA245212
