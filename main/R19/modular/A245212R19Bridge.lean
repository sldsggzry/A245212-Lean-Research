import A245212Denominator18
import A245212R19Strong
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


theorem Hit18.six19 {m:ℕ} (h : Hit18 6 m) (hd : 2^6*m∣2*σ 1 (2^6*m)) :
    Six19 m := by
  have hs:=(h.half hd).2
  rw [S_mul ((Nat.coprime_two_left.mpr h.odd).pow_left _),S_two] at hs
  norm_num at hs
  exact ⟨h,by linarith only [hs]⟩

/-- Necessary conditions only, not an existence assertion. The exponent Wcount19 m is
the number of exact prime-power blocks of the odd part with exponent 1 mod 3. -/
def Pattern19 (m:ℕ) : Prop :=
  (∃ x, m=7*x ∧ Nat.Coprime 7 x ∧ ¬3∣x ∧ ¬5∣x ∧ ¬11∣x ∧ 127∣x ∧
   127*S x=140*(x:ℤ) ∧ 769*15*F x=7*(1792*P x-160*(x:ℤ)) ∧
   Plus19 x ∧ Minus19 x ∧ (9:ℤ)∣F x) ∧
  (∀ p : ℕ, Nat.Prime p → ¬Part17 m (p^2)) ∧
  m.divisors.card%540=140 ∧ Ccount19 m=0 ∧
  (2≤Acount19 m ∧ Even (Acount19 m)) ∧ Odd (Bcount19 m) ∧
  (3≤Wcount19 m ∧ Odd (Wcount19 m) ∧ (3:ℤ)^Wcount19 m∣28*(m.divisors.card:ℤ)-5)

theorem Six19.pattern {m:ℕ} (h : Six19 m) : Pattern19 m := by
  refine ⟨?_,fun p hp hpe=>h.noSecond ⟨p,hp,hpe⟩,h.progression,h.countB.2,h.countA,h.countB.1,h.variable⟩
  obtain ⟨x,rfl,hx⟩:=h.tail
  exact ⟨x,rfl,hx.cop,hx.h3,(fun hd=>h.no5 (dvd_mul_of_dvd_right hd _)),hx.no11,
    (p127_19.dvd_mul.mp h.has127).resolve_left (by decide),hx.sx,hx.fx,hx.div9⟩

theorem half19 (n : ℕ) (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) (hd : n∣2*σ 1 n) :
    (∃ t:ℕ, n=2^t) ∨ (2*S n=5*(n:ℤ) ∧ ∃ k m:ℕ, n=2^k*m ∧ Odd m ∧
      (k=2 ∨ k=4 ∨ (k=6 ∧ Pattern19 m))) := by
  obtain ⟨k,m,ho,rfl⟩:=Nat.exists_eq_two_pow_mul_odd hn.ne'
  by_cases h1 : m=1
  · exact Or.inl ⟨k,by simp [h1]⟩
  have h : Hit18 k m:=⟨ho,by have:=Nat.odd_iff.mp ho;omega,ha⟩
  obtain ⟨hk,h5⟩:=h.half hd
  refine Or.inr ⟨h5,k,m,rfl,ho,?_⟩
  rcases hk with h2|h4|rfl
  · exact Or.inl h2
  · exact Or.inr (Or.inl h4)
  · exact Or.inr (Or.inr ⟨rfl,(h.six19 hd).pattern⟩)

theorem conjecture_six19 {m : ℕ} (ho : Odd m) (hd : 2^6*m∣2*σ 1 (2^6*m))
    (hx : ¬Pattern19 m) :
    a (2^6*m)=(σ 1 (2^6*m):ℤ) ↔ ∃ t:ℕ, 2^6*m=2^t := by
  refine ⟨fun ha=>?_,sufficiency⟩
  by_cases h1 : m=1
  · exact ⟨6,by simp [h1]⟩
  have h : Hit18 6 m:=⟨ho,by have:=Nat.odd_iff.mp ho;omega,ha⟩
  exact (hx (h.six19 hd).pattern).elim

#print axioms Hit18.six19
#print axioms Six19.pattern
#print axioms half19
#print axioms conjecture_six19
end OeisA245212
