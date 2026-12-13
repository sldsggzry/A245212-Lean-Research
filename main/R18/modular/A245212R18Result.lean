import A245212Integer17
import A245212R18Half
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

theorem Hit18.reduced {k m : ℕ} (h : Hit18 k m) :
    let g:=Nat.gcd m (σ 1 m)
    let s:=m/g
    let z:=(σ 1 m)/g
    s.Coprime z ∧ s+3≤z ∧ 3*k≤2*s+1 := by
  let g:=Nat.gcd m (σ 1 m)
  let s:=m/g
  let z:=(σ 1 m)/g
  have hg : 0<g:=Nat.gcd_pos_of_pos_left _ h.pos
  have hc : s.Coprime z:=Nat.coprime_div_gcd_div_gcd hg
  have hs : s*g=m:=Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hz : z*g=σ 1 m:=Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hd : s∣m:=⟨g,hs.symm⟩
  have he : (s:ℤ)*S m=(z:ℤ)*m:=by
    have hh : s*σ 1 m=z*m:=by rw [←hz,←hs];ring
    exact_mod_cast hh
  exact ⟨hc,h.minNumerator hd he,h.denominator hd he⟩

/-- The original equivalence for all solutions whose full abundancy has
denominator at most two, outside the three specified valuations of two. -/
theorem conjecture_half18 (k : ℕ) {m : ℕ} (ho : Odd m)
    (hd : 2^k*m∣2*σ 1 (2^k*m)) (hk : k≠2 ∧ k≠4 ∧ k≠6) :
    a (2^k*m)=(σ 1 (2^k*m):ℤ) ↔ ∃ t : ℕ, 2^k*m=2^t := by
  refine ⟨fun ha=>?_,sufficiency⟩
  by_cases h1 : m=1
  · exact ⟨k,by simp [h1]⟩
  have h : Hit18 k m:=⟨ho,by have := Nat.odd_iff.mp ho;omega,ha⟩
  have :=(h.half hd).1
  omega

/-- In the denominator-two branch, the ratio itself is forced to be 5/2.
This does not assert that such a nontrivial solution exists. -/
theorem half_alternatives18 (n : ℕ) (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) (hd : n∣2*σ 1 n) :
    (∃ t : ℕ, n=2^t) ∨ (2*S n=5*(n:ℤ) ∧ ∃ k m : ℕ, n=2^k*m ∧ Odd m ∧ (k=2 ∨ k=4 ∨ k=6)) := by
  obtain ⟨k,m,ho,rfl⟩:=Nat.exists_eq_two_pow_mul_odd hn.ne'
  by_cases h1 : m=1
  · exact Or.inl ⟨k,by simp [h1]⟩
  have h : Hit18 k m:=⟨ho,by have := Nat.odd_iff.mp ho;omega,ha⟩
  obtain ⟨hk,h5⟩:=h.half hd
  exact Or.inr ⟨h5,k,m,rfl,ho,hk⟩
#print axioms Hit18.reduced
#print axioms conjecture_half18
#print axioms half_alternatives18
end OeisA245212
