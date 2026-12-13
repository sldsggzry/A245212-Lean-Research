import A245212R14All
import A245212R15Bound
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

/-- Main structural theorem. Only the number of DISTINCT primes is
bounded. No input bound on any prime, exponent, or divisor count. -/
theorem distinct_support_height15 {n r : ℕ} (hn : 0<n)
    (ha : a n = (σ 1 n : ℤ)) (hex : ¬∃ k : ℕ, n=2^k) (hr : n.primeFactors.card≤r) :
    n≤supportCap15 r := by
  have hw := three_blocks6 hn hex ha
  have hb := (heights_valid15 n).blocks hw hr (eq_to_normal15 hn ha)
  have hsmall : ∀ i ∈ n.primeFactors, i^(n.factorization i)≤blockCap15 r := by
    intro i hi
    exact (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hi).1.pos
      (Nat.le_succ (n.factorization i))).trans (hb i hi)
  have hc : 0<blockCap15 r := Nat.pow_pos (Nat.pow_pos (by decide))
  calc
    n = ∏ i ∈ n.primeFactors, i^(n.factorization i) := (primeProduct15 hn).symm
    _ ≤ ∏ _i ∈ n.primeFactors, blockCap15 r :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hsmall
    _ = (blockCap15 r)^n.primeFactors.card := Finset.prod_const _
    _ ≤ supportCap15 r := Nat.pow_le_pow_right hc hr

/-- Hypothetical counterexamples with at most r distinct prime bases
are a finite set. This does NOT assert that the set is empty. -/
theorem finite_distinct_support15 (r : ℕ) :
    {n : ℕ | 0<n ∧ n.primeFactors.card≤r ∧ a n=(σ 1 n : ℤ) ∧
      ¬∃ k : ℕ, n=2^k}.Finite := by
  refine (Finset.finite_toSet (Finset.range (supportCap15 r+1))).subset ?_
  rintro n ⟨hn,hr,ha,hex⟩
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (distinct_support_height15 hn ha hex hr))

/-- Effective finite reduction for each fixed support count, keeping
the original two sides unchanged. -/
theorem finite_reduction15 (r : ℕ) :
    (∀ n : ℕ, 0<n → n.primeFactors.card≤r →
      (a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n=2^k)) ↔
    (∀ n : ℕ, 0<n → n≤supportCap15 r → n.primeFactors.card≤r →
      (a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n=2^k)) := by
  refine ⟨fun h n hn _ => h n hn,?_⟩
  intro h n hn hr
  refine ⟨fun ha => ?_,sufficiency⟩
  by_contra hex
  have hb := distinct_support_height15 hn ha hex hr
  exact hex ((h n hn hb hr).mp ha)

/-- A version counting ONLY the distinct odd primes. The exponent
of 2 is free as well. -/
theorem odd_support_height15 {k m r : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (hr : m.primeFactors.card≤r) :
    2^k*m ≤ supportCap15 (r+1) := by
  have hm0 : 0<m := by omega
  have hp : 0<2^k := by positivity
  have hn := Nat.mul_pos hp hm0
  apply distinct_support_height15 hn ha
  · rintro ⟨j,hj⟩
    have hd : m ∣ 2^j := hj ▸ (dvd_mul_left m (2^k))
    have hc := (Nat.coprime_two_left.mpr hm).pow_left j
    exact hm1.ne ((hc.symm.eq_one_of_dvd hd).symm)
  · rw [Nat.primeFactors_mul hp.ne' hm0.ne']
    apply (Finset.card_union_le _ _).trans
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · simpa using (show m.primeFactors.card≤r+1 by omega)
    · rw [Nat.primeFactors_prime_pow hk.ne' prime_two,Finset.card_singleton];omega
#print axioms distinct_support_height15
#print axioms finite_distinct_support15
#print axioms finite_reduction15
#print axioms odd_support_height15
end OeisA245212
