import A245212R13All
import A245212R14Strong
import A245212R14Families

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- Restrictions on a hypothetical counterexample, with no cap on
the odd part, its prime bases or its exponents. -/
theorem counterexample_all14 {n : ℕ} (hn : 0<n)
    (ha : a n = (σ 1 n : ℤ)) (hpow : ¬ ∃ j : ℕ, n = 2^j) :
    ∃ k m : ℕ, n=2^k*m ∧ Odd m ∧ 1<m ∧ 7≤Omega m ∧
      (2*X14 n ≡ Y14 n+Z14 n [ZMOD 3]) ∧
      ((∀ q ∈ m.primeFactors, q%3=1) →
        (∀ q ∈ m.primeFactors, m.factorization q≤2) → k%6=4) ∧
      (7≤k → Odd k → ∀ q ∈ m.primeFactors, m.factorization q%6=4 →
        ∃ p ∈ m.primeFactors, p≠q ∧ p%3=2 ∧ m.factorization p%6=2) ∧
      (∀ p ∈ n.primeFactors, (¬p ∣ n.divisors.card) →
        ((∀ q, ¬donates14 F p n q) ∧ (∀ q, ¬donates14 S p n q)) ∨
        ((∃ q, donates14 F p n q) ∧ (∃ r, donates14 S p n r) ∧
          ∀ q r, donates14 F p n q → donates14 S p n r → q≠p ∧ r≠p ∧ q≠r)) := by
  obtain ⟨k,m,he,hm,hm1,h7⟩:=counterexample_seven13 hn ha hpow
  have hs : a (2^k*m) = (σ 1 (2^k*m) : ℤ) := by rw [←he];exact ha
  exact ⟨k,m,he,hm,hm1,h7,signed_ternary14 hn ha,
    fun hr hc => oneClassCubefree14 hm hm1 hr hc hs,
    fun hk ho _ hq he => higher_companion14 hk ho hm hm1 hs hq he,
    fun _ hp ht => paired14 hn (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1 ht ha⟩

/-- The original equivalence on the UNION of the old six-factor
range and the new unbounded family. -/
theorem iff_union14 (k : ℕ) {m : ℕ} (hm : Odd m)
    (hb : Omega m ≤ 6 ∨ (k%6≠4 ∧ (∀ q ∈ m.primeFactors, q%3=1) ∧
      ∀ q ∈ m.primeFactors, m.factorization q≤2)) :
    a (2^k*m) = (σ 1 (2^k*m) : ℤ) ↔ ∃ j : ℕ, 2^k*m = 2^j := by
  rcases hb with h|⟨hk,hr,hc⟩
  · exact iff_through_six13 k hm h
  · exact oneClass_iff14 hk hm hr hc
#print axioms counterexample_all14
#print axioms iff_union14
end OeisA245212
