import A245212Round7
import A245212R17One
import A245212R17TwoEnd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- There is no triperfect solution of the OEIS equality. -/
theorem no_triperfect17 {n : ℕ} (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) :
    S n≠3*(n:ℤ) := by
  intro hs
  obtain ⟨k,m,hm,rfl⟩:=Nat.exists_eq_two_pow_mul_odd hn.ne'
  have h : Eq17 k m := ⟨hm,ha,hs⟩
  have hk:=h.kmax
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
  · exact zero_no17 h
  · exact one_no17 h
  · exact two_no17 h
  · exact cube_no17 h

/-- All solutions greater than one have nonintegral abundancy. -/
theorem nonintegral17 {n : ℕ} (hn : 1<n) (ha : a n=(σ 1 n:ℤ)) :
    ¬n∣σ 1 n := by
  rintro ⟨z,hz⟩
  have hh : S n=(z:ℤ)*n := by unfold S;rw [hz,Nat.cast_mul,mul_comm]
  have h3:=integral_ratio6 hn ha hh
  rw [h3] at hh
  exact no_triperfect17 (by omega) ha (by exact_mod_cast hh)

/-- The unchanged equivalence on the full integer-abundancy branch. -/
theorem conjecture_integral17 (n : ℕ) (hn : 0<n) (hd : n∣σ 1 n) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k := by
  refine ⟨fun ha => ?_,sufficiency⟩
  have h : n=1 := by
    by_contra! h
    exact nonintegral17 (by omega) ha hd
  exact ⟨0,by simpa using h⟩

theorem paired_divisors17 {n d : ℕ} (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) (hd : d∣n) :
    ((d:ℤ)∣S n ↔ (d:ℤ)∣F n) := by
  have h0 : D n=0:=sub_eq_zero.mpr ha
  rw [D_eq hn] at h0
  have hp : (d:ℤ)∣2*P n:=dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (by exact_mod_cast hd : (d:ℤ)∣(n:ℤ)) _) _
  constructor
  · intro hs
    rw [show F n=2*P n-S n by linarith];exact dvd_sub hp hs
  · intro hf
    rw [show S n=2*P n-F n by linarith];exact dvd_sub hp hf

theorem missed_block17 {n s : ℕ} (hn : 0<n) (hd : ¬n∣s) :
    ∃ p e : ℕ, p.Prime ∧ 0<e ∧ Part17 n (p^e) ∧ ¬p^e∣s := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hd (one_dvd _)).elim
  | prime_pow p e hp he => exact ⟨p,e,hp,he,Part17.refl _,hd⟩
  | coprime x y hx hy hc ix iy =>
    by_cases h : x∣s
    · have h' : ¬y∣s:=fun hh =>hd (hc.mul_dvd_of_dvd_of_dvd h hh)
      obtain ⟨p,e,hp,he,ht,hq⟩:=iy (by omega) h'
      exact ⟨p,e,hp,he,(show Part17 (x*y) y from ⟨_,hc.symm,Nat.mul_comm _ _⟩).trans ht,hq⟩
    · obtain ⟨p,e,hp,he,ht,hq⟩:=ix (by omega) h
      exact ⟨p,e,hp,he,(show Part17 (x*y) x from ⟨_,hc,rfl⟩).trans ht,hq⟩

/-- At least one prime-power block of a solution is not supplied in full
by either sum. At all lower powers the two divisibility tests agree. -/
theorem common_shortfall17 {n : ℕ} (hn : 1<n) (ha : a n=(σ 1 n:ℤ)) :
    ∃ p e : ℕ, p.Prime ∧ 0<e ∧ Part17 n (p^e) ∧ ¬(p:ℤ)^e∣S n ∧ ¬(p:ℤ)^e∣F n ∧
      ∀ i : ℕ, i≤e → ((p:ℤ)^i∣S n ↔ (p:ℤ)^i∣F n) := by
  obtain ⟨p,e,hp,he,hx,hh⟩:=missed_block17 (by omega : 0<n) (nonintegral17 hn ha)
  have hall (i : ℕ) (hi : i≤e) : ((p:ℤ)^i∣S n ↔ (p:ℤ)^i∣F n) := by
    have ht:=paired_divisors17 (by omega) ha ((Nat.pow_dvd_pow p hi).trans hx.dvd)
    rw [Nat.cast_pow] at ht
    exact ht
  have hs : ¬(p:ℤ)^e∣S n := fun ht => hh (by exact_mod_cast ht)
  exact ⟨p,e,hp,he,hx,hs,mt (hall e le_rfl).mpr hs,hall⟩
#print axioms no_triperfect17
#print axioms nonintegral17
#print axioms conjecture_integral17
#print axioms paired_divisors17
#print axioms missed_block17
#print axioms common_shortfall17
end OeisA245212
