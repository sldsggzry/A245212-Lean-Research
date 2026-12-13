import A245212Cascade23
import A245212R24Whole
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

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


/-- Every solution, including every power of two, admits an elementary
bound in its divisor count alone. -/
theorem divisor_height24 (h:0<n) (ha:a n=(σ 1 n:ℤ)) :
    n≤n.divisors.card^(2*(n.divisors.card-1)) := by
  by_cases ht:n=1
  · subst n;simp
  have hr:0<n.primeFactors.card:=card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hd:0<n.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,h.ne'⟩⟩
  let L:=2*n.primeFactors.card*n.divisors.card
  have hp:0<L:=by unfold L;positivity
  have hb:n≤L^(n.divisors.card-1):=by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [←pow_succ', show (n.divisors.card-1).succ=n.divisors.card by omega]
    exact entire24 h ha
  have hl:L≤n.divisors.card^2:=by
    unfold L;rw [sq]
    exact Nat.mul_le_mul_right _ ((first22 _).trans (tau_floor6 h))
  rw [pow_mul]
  exact hb.trans (Nat.pow_le_pow_left hl _)

def ceiling24 (r:ℕ) := 2^(2^(2*24^r))

theorem tower24 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k) :
    n≤ceiling24 n.primeFactors.card := by
  let W:=24^n.primeFactors.card
  have ht:n.divisors.card≤2^W:=tau24 h ha hn
  have h1:=(divisor_height24 h ha).trans (Nat.pow_le_pow_left ht _)
  rw [←pow_mul] at h1
  have h2:W*(2*(n.divisors.card-1))≤2^(2*W):=by
    rw [two_mul W,pow_add,←mul_assoc,mul_comm W 2]
    exact Nat.mul_le_mul (first22 W) ((Nat.sub_le _ _).trans ht)
  exact h1.trans (Nat.pow_le_pow_right (by decide) h2)

theorem ceiling24_mono {i j:ℕ} (h:i≤j) : ceiling24 i≤ceiling24 j :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)))

theorem bounded24 {r:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hr:n.primeFactors.card≤r) : n≤ceiling24 r :=
  (tower24 h ha hn).trans (ceiling24_mono hr)

/-- Exact finite reduction, not a claim that the remaining set is empty. -/
theorem finite24 (r:ℕ) :
    (∀ n:ℕ, 0<n → n.primeFactors.card≤r →
      (a n=(σ 1 n:ℤ) ↔ ∃ k:ℕ,n=2^k)) ↔
    (∀ n:ℕ, 0<n → n.primeFactors.card≤r → n≤ceiling24 r →
      (a n=(σ 1 n:ℤ) ↔ ∃ k:ℕ,n=2^k)) := by
  constructor
  · exact fun hv n h hr _=>hv n h hr
  · intro hv n h hr
    refine ⟨fun ha=>?_,sufficiency⟩
    by_contra hn
    exact hn ((hv n h hr (bounded24 h ha hn hr)).mp ha)

#print axioms divisor_height24
#print axioms tower24
#print axioms ceiling24_mono
#print axioms bounded24
#print axioms finite24
end OeisA245212
