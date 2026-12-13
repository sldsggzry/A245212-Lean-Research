import A245212R12All
import A245212R13Route
import A245212R13Example
import A245212R13Complete
import A245212R13SqComplete

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- Ascending exponents 2,1,1,2, all dyadic exponents, no prime cap. -/
theorem all_2112_13 {k x y z w : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (ow : Odd w)
    (hxy : x<y) (hyz : y<z) (hzw : z<w) :
    a (2^k*(x^2*y*z*w^2)) ≠ (σ 1 (2^k*(x^2*y*z*w^2)) : ℤ) :=
  covered2112_13 lowComplete13 highComplete13 hx hy hz hw ox oy oz ow hxy hyz hzw

/-- Ascending exponents 1,1,2,2, all dyadic exponents, no prime cap. -/
theorem all_1122_13 {k x y z w : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (ow : Odd w)
    (hxy : x<y) (hyz : y<z) (hzw : z<w) :
    a (2^k*(x*y*z^2*w^2)) ≠ (σ 1 (2^k*(x*y*z^2*w^2)) : ℤ) :=
  covered1122_13 lowCompleteSq13 highCompleteSq13 hx hy hz hw ox oy oz ow hxy hyz hzw

/-- The complete six-factor exclusion, including all patterns and orders. -/
theorem no_six13 (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1<m) (h6 : Omega m=6) :
    a (2^k*m) ≠ (σ 1 (2^k*m) : ℤ) := by
  intro ha
  obtain ⟨x,y,z,w,hx,hy,hz,hw,ox,oy,oz,ow,hxy,hyz,hzw,_,ho⟩ :=
    six_two_orders12 k hm hm1 ha h6
  rcases ho with ⟨_,e⟩|⟨_,e⟩
  · rw [e] at ha
    exact all_2112_13 hx hy hz hw ox oy oz ow hxy hyz hzw ha
  · rw [e] at ha
    exact all_1122_13 hx hy hz hw ox oy oz ow hxy hyz hzw ha

/-- Any nontrivial odd part now needs at least seven prime factors
counted with multiplicity. This does not assert their existence. -/
theorem omega_at_least_seven (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) : 7 ≤ Omega m := by
  have h := omega_at_least_six k hm hm1 ha
  have hn : Omega m ≠ 6 := fun h6 => no_six13 k hm hm1 h6 ha
  omega

/-- The restricted iff is a corollary, not a replacement of the
original conjecture. -/
theorem iff_through_six13 (k : ℕ) {m : ℕ} (hm : Odd m) (hb : Omega m ≤ 6) :
    a (2^k*m) = (σ 1 (2^k*m) : ℤ) ↔ ∃ j : ℕ, 2^k*m = 2^j := by
  constructor
  · intro ha
    by_cases ht : 1<m
    · have := omega_at_least_seven k hm ht ha
      omega
    · rw [Nat.odd_iff] at hm
      exact ⟨k,by rw [show m=1 by omega,mul_one]⟩
  · rintro ⟨j,hj⟩
    rw [hj]
    exact power_of_two j

/-- Statement for arbitrary positive n, not just n already factored. -/
theorem counterexample_seven13 {n : ℕ} (hn : 0<n)
    (ha : a n = (σ 1 n : ℤ)) (hpow : ¬ ∃ k : ℕ, n = 2^k) :
    ∃ k m : ℕ, n=2^k*m ∧ Odd m ∧ 1<m ∧ 7≤Omega m := by
  obtain ⟨k,m,he,hm,hm1,_⟩ := counterexample_reduction hn ha hpow
  rw [he] at ha
  exact ⟨k,m,he,hm,hm1,omega_at_least_seven k hm hm1 ha⟩
#print axioms all_2112_13
#print axioms all_1122_13
#print axioms no_six13
#print axioms omega_at_least_seven
#print axioms iff_through_six13
#print axioms counterexample_seven13
end OeisA245212
