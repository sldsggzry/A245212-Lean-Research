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
namespace IndependentR16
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


theorem single {p : ℕ} (hp : p.Prime) : u p=p+1 ∧ f p=2*p+1 := by
  have hu:=S_step hp 0
  have hf:=F_step hp 0
  have h₀ : S 1=1 := by simp [S]
  have h₁ : F 1=1 := by simp [F,P]
  rw [P_pp hp] at hf
  norm_num [h₀,h₁] at hu hf
  constructor
  · suffices S p=(p:ℤ)+1 by exact_mod_cast this
    linarith
  · apply Int.ofNat_inj.mp
    rw [castf hp.pos,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    linarith

theorem factored {C : Finset ℕ} (hp : ∀ p∈C,p.Prime) :
    u (∏ p ∈ C,p)=(∏ p ∈ C,(p+1)) ∧
    f (∏ p ∈ C,p)=(∏ p ∈ C,(2*p+1)) := by
  induction C using Finset.induction_on with
  | empty => norm_num [u,f,F,P]
  | @insert p C hpc ih =>
    have hp' :=hp p (Finset.mem_insert_self _ _)
    have hq : ∀ q∈C,q.Prime := fun q h => hp q (Finset.mem_insert_of_mem h)
    have hc : p.Coprime (∏ q ∈ C,q) := by
      apply Nat.Coprime.prod_right
      intro q h
      exact hp'.coprime_iff_not_dvd.mpr fun h' =>
        hpc ((Nat.prime_dvd_prime_iff_eq hp' (hq q h)).mp h' ▸ h)
    have h₀ : 0< ∏ q ∈ C,q := Finset.prod_pos fun q h => (hq q h).pos
    obtain ⟨hu,hf⟩:=ih hq
    rw [Finset.prod_insert hpc, Finset.prod_insert hpc, Finset.prod_insert hpc,
      umul hc,fmul hp'.pos h₀ hc,(single hp').1,(single hp').2,hu,hf]
    exact ⟨rfl,rfl⟩

structure Supply (C : Finset ℕ) (s : ℕ) : Prop where
  prime : ∀ p ∈ C, p.Prime
  odd : ∀ p ∈ C, Odd p
  supply : ∀ p ∈ C, ¬p∣s → (∃ q∈C,p∣q+1) ∧ (∃ q∈C,p∣2*q+1)

theorem provide {z s : ℕ} (hs : Squarefree z) (ho : Odd z)
    (hu : z∣s*u z) (hf : z∣s*f z) : Supply z.primeFactors s := by
  have hp : ∀ p ∈ z.primeFactors,p.Prime := fun _ => Nat.prime_of_mem_primeFactors
  obtain ⟨he,hg⟩:=factored hp
  rw [Nat.prod_primeFactors_of_squarefree hs] at he hg
  rw [he] at hu
  rw [hg] at hf
  refine ⟨hp,?_,?_⟩
  · intro p h
    apply (hp p h).odd_of_ne_two
    intro ht
    have hd :=(Nat.mem_primeFactors.mp h).2.1
    rw [ht] at hd
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  · intro p h hn
    have hd :=(Nat.mem_primeFactors.mp h).2.1
    have ha := ((hp p h).dvd_mul.mp (hd.trans hu)).resolve_left hn
    have hb := ((hp p h).dvd_mul.mp (hd.trans hf)).resolve_left hn
    exact ⟨((hp p h).prime.dvd_finsetProd_iff _).mp ha,
      ((hp p h).prime.dvd_finsetProd_iff _).mp hb⟩

theorem step_up {p q : ℕ} (hp : p.Prime) (ho : Odd p) (hq : Odd q)
    (h : p∣q+1) : p<q := by
  have h₀:=Nat.le_of_dvd (Nat.succ_pos q) h
  have h₁:=hp.not_dvd_one
  obtain ⟨a,ha⟩:=ho
  obtain ⟨b,hb⟩:=hq
  by_contra! he
  have ht : p=q := by omega
  rw [ht] at h h₁
  exact h₁ ((Nat.dvd_add_right (dvd_refl _)).mp h)

theorem different {p q : ℕ} (hp : p.Prime) (h : p∣q+1) (h' : p∣2*q+1) : False := by
  have h₀ := Nat.dvd_sub (dvd_mul_of_dvd_right h 2) h'
  rw [show 2*(q+1)-(2*q+1)=1 by omega] at h₀
  exact hp.not_dvd_one h₀

theorem close {p q u : ℕ} (ht : 2<u) (hp : Odd p) (hu : Odd u)
    (h : u<q) (hu' : p≤u) (he : 2*p+1=q) : ¬u∣q+1 := by
  intro hd
  have h₀ := Nat.dvd_sub hd (dvd_refl u)
  have h₁:= Nat.eq_of_dvd_of_lt_two_mul (by omega : q+1-u≠0) h₀ (by omega)
  obtain ⟨a,ha⟩:=hp
  obtain ⟨b,hb⟩:=hu
  omega

structure Top (C : Finset ℕ) (r q : ℕ) : Prop where
  fst : r ∈ C
  snd : q ∈ C
  lt : q<r
  hi : ∀ p ∈ C, p≤r
  mid : ∀ p ∈ C, p≠r → p≤q

theorem top_exists {C : Finset ℕ} (hc : 2≤C.card) : ∃ r q, Top C r q := by
  obtain ⟨r,hr,hr'⟩:= Finset.exists_max_image C id
    (Finset.card_pos.mp (by omega : 0<C.card))
  have hne : (C.erase r).Nonempty := (Finset.erase_nonempty hr).mpr
    (Finset.one_lt_card.mp hc)
  obtain ⟨q,hq,hq'⟩:=Finset.exists_max_image (C.erase r) id hne
  obtain ⟨hn,hq⟩:=Finset.mem_erase.mp hq
  exact ⟨r,q,hr,hq,lt_of_le_of_ne (hr' q hq) hn,hr',
    fun p h hp => hq' p (Finset.mem_erase.mpr ⟨hp,h⟩)⟩

theorem pair_dvd {a b s : ℕ} (ha : a.Prime) (hb : b.Prime) (hn : a<b)
    (h : a∣s) (h' : b∣s) : a*b∣s := by
  have hc := ha.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq ha hb).mp hn.ne)
  exact hc.mul_dvd_of_dvd_of_dvd h h'

theorem odd_up {a r : ℕ} (ha : Odd a) (hr : Odd r) (hd : a∣r+1) : 2*a≤r+1 := by
  by_contra! he
  have h:=Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero _) hd he
  obtain ⟨x,hx⟩:=ha
  obtain ⟨y,hy⟩:=hr
  omega

theorem largest {C : Finset ℕ} {r q s : ℕ} (h : Supply C s) (ht : Top C r q) : r∣s := by
  by_contra hd
  obtain ⟨v,hv,hdv⟩:=(h.supply r ht.fst hd).1
  exact (ht.hi v hv).not_gt (step_up (h.prime r ht.fst) (h.odd r ht.fst) (h.odd v hv) hdv)

theorem runner {C : Finset ℕ} {r q s : ℕ} (h : Supply C s) (ht : Top C r q)
    (hd : ¬q∣s) : q∣r+1 ∧ ∃ p∈C, p<q ∧ 2*p+1=q := by
  obtain ⟨⟨v,hv,hv'⟩,⟨p,hp,hp'⟩⟩:=h.supply q ht.snd hd
  have h₀:=step_up (h.prime q ht.snd) (h.odd q ht.snd) (h.odd v hv) hv'
  have hvr : v=r := by by_contra hn; exact (ht.mid v hv hn).not_gt h₀
  subst v
  have hpr : p≠r := fun hh => different (h.prime q ht.snd) hv' (hh ▸ hp')
  have hpq : p≠q := by
    intro hh
    subst p
    exact (h.prime q ht.snd).not_dvd_one ((Nat.dvd_add_right (dvd_mul_left q 2)).mp hp')
  have ht' :=lt_of_le_of_ne (ht.mid p hp hpr) hpq
  exact ⟨hv',p,hp,ht',Nat.eq_of_dvd_of_lt_two_mul (by omega : 2*p+1≠0) hp' (by omega)⟩

theorem third {C : Finset ℕ} {r q s : ℕ} (h : Supply C s) (ht : Top C r q)
    (hs : 0<s) (hd : ¬q∣s) :
    ∃ u∈C, u<q ∧ (∀ v∈C,v<q → v≤u) ∧ (2*q-1)*u≤s := by
  obtain ⟨hr, p,hp,hpq,he⟩:=runner h ht hd
  let D:=C.filter (·<q)
  have hm : p∈D := Finset.mem_filter.mpr ⟨hp,hpq⟩
  obtain ⟨u,hu,hu'⟩:=Finset.exists_max_image D id ⟨p,hm⟩
  have hpu : p≤u:=hu' p hm
  obtain ⟨hu,huq⟩:=Finset.mem_filter.mp hu
  have h₂ : 2<u := by
    have := (h.prime u hu).two_le
    obtain ⟨a,ha⟩:=h.odd u hu
    omega
  have hmax (v : ℕ) (hv : v∈C) (hl : v<q) : v≤u :=
    hu' v (Finset.mem_filter.mpr ⟨hv,hl⟩)
  refine ⟨u,hu,huq,hmax,?_⟩
  have h₁:=odd_up (h.odd q ht.snd) (h.odd r ht.fst) hr
  have hrs :=largest h ht
  by_cases hu' : u∣s
  · have hd₂ := pair_dvd (h.prime u hu) (h.prime r ht.fst)
      (huq.trans ht.lt) hu' hrs
    rw [mul_comm]
    exact (Nat.mul_le_mul_left u (by omega : 2*q-1≤r)).trans (Nat.le_of_dvd hs hd₂)
  obtain ⟨v,hv,hv'⟩:=(h.supply u hu hu').1
  have huv :=step_up (h.prime u hu) (h.odd u hu) (h.odd v hv) hv'
  have hvq : v≠q := fun hh => close h₂ (h.odd p hp) (h.odd u hu) huq hpu he (hh ▸ hv')
  have hvr : v=r := by
    by_contra hn
    exact (hmax v hv (lt_of_le_of_ne (ht.mid v hv hn) hvq)).not_gt huv
  subst v
  have hd₂:= pair_dvd (h.prime u hu) (h.prime q ht.snd) huq hv' hr
  have hd₃:=odd_up ((h.odd u hu).mul (h.odd q ht.snd)) (h.odd r ht.fst) hd₂
  have hd₄:=Nat.le_of_dvd hs hrs
  rw [Nat.sub_mul,one_mul,show 2*q*u=2*(u*q) by ring]
  omega

theorem rank_bound {C : Finset ℕ} {r q s : ℕ} (h : Supply C s)
    (ht : Top C r q) (hs : 0<s) :
    q*r∣s ∨ ∃ u∈C, u<q ∧ (∀ v∈C,v<q → v≤u) ∧ (2*q-1)*u≤s := by
  by_cases hq : q∣s
  · exact Or.inl (pair_dvd (h.prime q ht.snd) (h.prime r ht.fst)
      ht.lt hq (largest h ht))
  · exact Or.inr (third h ht hs hq)

theorem square_cost {z s : ℕ} (hs : 0<s) (hsq : Squarefree z) (ho : Odd z)
    (hu : z∣s*u z) (hf : z∣s*f z) (hw : 2≤z.primeFactors.card) :
    ∃ v∈z.primeFactors, ∃ w∈z.primeFactors, v<w ∧ v*w≤s := by
  obtain ⟨r,q,ht⟩:=top_exists hw
  rcases rank_bound (provide hsq ho hu hf) ht hs with h | ⟨v,hv,hvq,_,h⟩
  · exact ⟨q,ht.snd,r,ht.fst,ht.lt,Nat.le_of_dvd hs h⟩
  · refine ⟨v,hv,q,ht.snd,hvq,?_⟩
    rw [mul_comm]
    exact le_trans (Nat.mul_le_mul_right _ (by omega : q≤2*q-1)) h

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

theorem separated_squarefree {n s y x b z p : ℕ} (hx : 0<x) (hb : x<b) (hz : 0<z)
    (hc : x.Coprime (b*z)) (hd : b.Coprime z) (hn : n=x*(b*z))
    (hs : 0<s) (ha : a n=(σ 1 n:ℤ)) (hy : s*u n=n*y)
    (hm : ∀ q∈z.primeFactors, p*b<q ∧ (p-1)*f b<q)
    (hp : 2≤p) (he : T x*T z≤2*(p-2)) (ht : 4≤T z)
    (hsq : Squarefree z) (ho : Odd z) (hw : 2≤z.primeFactors.card) :
    ((p-1)*f b)^2 < s := by
  obtain ⟨hu,hf⟩:=separated hx hb hz hc hd hn hs ha hy hm hp he ht
  obtain ⟨v,hv,w,hw',_,h⟩:=square_cost hs hsq ho hu hf hw
  rw [sq]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (hm v hv).2 (hm w hw').2) h

theorem channel {p q a b s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : (p^a).Coprime (q^b)) (hb : b+1<p)
    (hu : p^a*q^b∣s*u (p^a*q^b)) (hf : p^a*q^b∣s*f (p^a*q^b)) :
    p^a∣s := by
  rw [umul hc] at hu
  rw [fmul (pow_pos hp.pos _) (pow_pos hq.pos _) hc] at hf
  by_cases h : p∣u (q^b)
  · have h₀ : ¬p∣f (q^b) := by
      intro hh
      have h₁ := (Nat.dvd_gcd hh h).trans (gcd_cost hq b)
      exact hb.not_ge (Nat.le_of_dvd (Nat.succ_pos _) h₁)
    have h₂ := ((copf hp a).mul_right (hp.coprime_iff_not_dvd.mpr h₀)).pow_left a
    exact h₂.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hf)
  · have h₂ := ((copu hp a).mul_right (hp.coprime_iff_not_dvd.mpr h)).pow_left a
    exact h₂.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hu)

theorem two_blocks {z p q a b s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : (p^a).Coprime (q^b)) (hz : z=p^a*q^b) (hb : b+1<p) (ha : a+1<q)
    (hu : z∣s*u z) (hf : z∣s*f z) : z∣s := by
  subst z
  apply hc.mul_dvd_of_dvd_of_dvd (channel hp hq hc hb hu hf)
  rw [mul_comm (p^a)] at hu hf
  exact channel hq hp hc.symm ha hu hf

theorem separated_two {n s y x b z p r q i j : ℕ} (hx : 0<x) (hb : x<b)
    (hc : x.Coprime (b*z)) (hd : b.Coprime z) (hn : n=x*(b*z))
    (hs : 0<s) (ha : a n=(σ 1 n:ℤ)) (hy : s*u n=n*y)
    (hm : ∀ q∈z.primeFactors, p*b<q ∧ (p-1)*f b<q)
    (hp : 2≤p) (he : T x*T z≤2*(p-2))
    (hr : r.Prime) (hq : q.Prime) (hi : 0 < i) (hj : 0 < j)
    (hij : (r^i).Coprime (q^j)) (hz : z=r^i*q^j) : z∣s := by
  have hr' := pow_pos hr.pos i
  have hq' := pow_pos hq.pos j
  have hz' : 0<z := by rw [hz];positivity
  have ht : T z=(i+1)*(j+1) := by rw [hz,Tmul hr' hq' hij,Tpp hr,Tpp hq]
  have ht' : 4≤T z := ht.symm ▸ Nat.mul_le_mul (by omega : 2 ≤ i+1) (by omega : 2 ≤ j+1)
  obtain ⟨hu,hf⟩:=separated hx hb hz' hc hd hn hs ha hy hm hp he ht'
  have hl:= (Nat.le_mul_of_pos_left (T z) (tpos hx)).trans he
  rw [ht] at hl
  have hrz : r∈z.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,by
      rw [hz];exact dvd_mul_of_dvd_left (dvd_pow_self r hi.ne') _,hz'.ne'⟩
  have hqz : q∈z.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,by
      rw [hz];exact dvd_mul_of_dvd_right (dvd_pow_self q hj.ne') _,hz'.ne'⟩
  have hr₂ := (Nat.le_mul_of_pos_right p (hx.trans hb)).trans_lt (hm r hrz).1
  have hq₂ := (Nat.le_mul_of_pos_right p (hx.trans hb)).trans_lt (hm q hqz).1
  have h₁:=Nat.mul_le_mul_right (j+1) (by omega : 2 ≤ i+1)
  have h₂:=Nat.mul_le_mul_left (i+1) (by omega : 2 ≤ j+1)
  exact two_blocks hr hq hij hz (by omega) (by omega) hu hf

end IndependentR16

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
#print axioms IndependentR16.line_pp
#print axioms IndependentR16.castf
#print axioms IndependentR16.fpos
#print axioms IndependentR16.upos
#print axioms IndependentR16.tpos
#print axioms IndependentR16.Tpp
#print axioms IndependentR16.Tmul
#print axioms IndependentR16.umul
#print axioms IndependentR16.fmul
#print axioms IndependentR16.flo
#print axioms IndependentR16.ulo
#print axioms IndependentR16.form
#print axioms IndependentR16.geo
#print axioms IndependentR16.link
#print axioms IndependentR16.copu
#print axioms IndependentR16.copf
#print axioms IndependentR16.gcd_cost
#print axioms IndependentR16.atom_lcm
#print axioms IndependentR16.atom_cube
#print axioms IndependentR16.mass
#print axioms IndependentR16.single
#print axioms IndependentR16.factored
#print axioms IndependentR16.provide
#print axioms IndependentR16.step_up
#print axioms IndependentR16.different
#print axioms IndependentR16.close
#print axioms IndependentR16.top_exists
#print axioms IndependentR16.pair_dvd
#print axioms IndependentR16.odd_up
#print axioms IndependentR16.largest
#print axioms IndependentR16.runner
#print axioms IndependentR16.third
#print axioms IndependentR16.rank_bound
#print axioms IndependentR16.square_cost
#print axioms IndependentR16.fsub
#print axioms IndependentR16.ulef
#print axioms IndependentR16.strip
#print axioms IndependentR16.pass
#print axioms IndependentR16.separated
#print axioms IndependentR16.separated_squarefree
#print axioms IndependentR16.channel
#print axioms IndependentR16.two_blocks
#print axioms IndependentR16.separated_two

end OeisA245212
