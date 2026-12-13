import A245212Box21
import A245212R22Radical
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

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


/-- In particular the exponent of the largest prime admits a bound in the
number of prime species alone, much smaller than a height bound for n. -/
theorem top_exponent22 {n q:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ t:ℕ,n=2^t)
    (hq:q∈n.primeFactors) (ht:∀ p∈n.primeFactors,p≤q) :
    n.factorization q ≤ n.primeFactors.card * degree22 n.primeFactors.card := by
  have h1:radical22 n≤q^n.primeFactors.card:=by
    rw [←prod_const]
    exact prod_le_prod (fun _ _=>Nat.zero_le _) ht
  have h2:q^n.factorization q∣n:=by
    have hd:=dvd_prod_of_mem (fun i=>i^n.factorization i) hq
    rwa [←Nat.prod_primeFactors_pow_factorization h.ne'] at hd
  apply (Nat.pow_le_pow_iff_right (Nat.mem_primeFactors.mp hq).1.one_lt).mp
  rw [pow_mul]
  exact (Nat.le_of_dvd h h2).trans ((radical_height22 h ha hn).trans (Nat.pow_le_pow_left h1 _))

/-- Exact reduction of the OEIS statement to a bounded strip over any
fixed set of primes. Exponents need not be bounded in the hypotheses. -/
theorem finite_strip22 (s:Finset ℕ) :
    (∀ n:ℕ, 0<n → n.primeFactors=s →
      (a n=(σ 1 n:ℤ) ↔ ∃ k:ℕ,n=2^k)) ↔
    (∀ n:ℕ, 0<n → n.primeFactors=s → n≤(rad22 s)^(degree22 s.card) →
      (a n=(σ 1 n:ℤ) ↔ ∃ k:ℕ,n=2^k)) := by
  constructor
  · intro hu n h hn _;exact hu n h hn
  · intro hu n h hn
    refine ⟨fun ha=>?_,sufficiency⟩
    by_contra hp
    have hh:=radical_height22 h ha hp
    rw [radical22,hn] at hh
    exact hp ((hu n h hn hh).mp ha)

#print axioms top_exponent22
#print axioms finite_strip22
end OeisA245212
