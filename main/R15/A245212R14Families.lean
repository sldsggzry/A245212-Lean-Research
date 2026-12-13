import A245212R13All
import A245212R14Screen

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

theorem oneSide14 {m : ℕ} (hr : ∀ q ∈ m.primeFactors, q%3=1) :
    X14 m=1 ∧ Z14 m=1 := by
  unfold X14 Z14 SupportProd
  constructor
  · apply Finset.prod_eq_one
    intro p hp
    change x14 p (m.factorization p)=1
    simp [x14,hr p hp]
  · apply Finset.prod_eq_one
    intro p hp
    change z14 p (m.factorization p)=1
    simp [z14,hr p hp]

/-- In the uniform residue class 1 mod 3, a vanishing normalized F
forces a specific class of the dyadic exponent. -/
theorem forced_four14 {k m : ℕ} (hm : Odd m) (hr : ∀ q ∈ m.primeFactors, q%3=1)
    (hy : Has14 hitY14 m) (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) : k%6=4 := by
  obtain ⟨hx,hz⟩:=oneSide14 hr
  have h:=dyadic_projective14 k hm ha
  have h0 : (3:ℤ) ∣ Y14 m := (coordinates14 m).2.1.mpr hy
  have h1 := dvd_mul_of_dvd_right h0 (y14 2 k)
  rw [hx,hz,mul_one,mul_one,Int.ModEq] at h
  rcases Nat.mod_two_eq_zero_or_one k with h2|h2
  · have ht : x14 2 k=(k:ℤ)+1 := by simp [x14,h2]
    have hs : z14 2 k=1 := by simp [z14,h2]
    omega
  · have ht : x14 2 k= -1 := by simp [x14,h2]
    have hs : z14 2 k=0 := by simp [z14,h2]
    omega

/-- No limit on the number or size of distinct primes. The odd part
may have any combination of exponents 1 and 2. -/
theorem oneClassCubefree14 {k m : ℕ} (hm : Odd m) (hm1 : 1<m)
    (hr : ∀ q ∈ m.primeFactors, q%3=1)
    (hc : ∀ q ∈ m.primeFactors, m.factorization q≤2)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) : k%6=4 := by
  have hh : ∃ q ∈ m.primeFactors, m.factorization q=1 := by
    rcases fourth_or_two_mod_four k hm ha with ⟨u,hu⟩|⟨_,⟨q,hq,ho⟩⟩
    · obtain ⟨q,hq⟩:=Nat.nonempty_primeFactors.mpr hm1
      have hl:=support_pos hq
      have hu' := hc q hq
      rw [hu,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hl hu'
      omega
    · have hu:=hc q hq
      exact ⟨q,hq,by omega⟩
  obtain ⟨q,hq,he⟩ := hh
  exact forced_four14 hm hr ⟨q,hq,Or.inl ⟨hr q hq,Or.inl (by omega)⟩⟩ ha

theorem exclude_one_class14 {k m : ℕ} (hk : k%6≠4)
    (hm : Odd m) (hm1 : 1<m)
    (hr : ∀ q ∈ m.primeFactors, q%3=1)
    (hc : ∀ q ∈ m.primeFactors, m.factorization q≤2) :
    a (2^k*m) ≠ (σ 1 (2^k*m) : ℤ) :=
  fun ha => hk (oneClassCubefree14 hm hm1 hr hc ha)

/-- Equalities in the original statement on this entire unbounded
family; no change to either side of the original equivalence. -/
theorem oneClass_iff14 {k m : ℕ} (hk : k%6≠4)
    (hm : Odd m) (hr : ∀ q ∈ m.primeFactors, q%3=1)
    (hc : ∀ q ∈ m.primeFactors, m.factorization q≤2) :
    a (2^k*m) = (σ 1 (2^k*m) : ℤ) ↔ ∃ j : ℕ, 2^k*m=2^j := by
  refine ⟨fun ha => ?_,sufficiency⟩
  have h := show ¬1<m from fun h => exclude_one_class14 hk hm h hr hc ha
  rw [Nat.odd_iff] at hm
  exact ⟨k,by rw [show m=1 by omega,mul_one]⟩
#print axioms oneSide14
#print axioms forced_four14
#print axioms oneClassCubefree14
#print axioms exclude_one_class14
#print axioms oneClass_iff14
end OeisA245212
