import A245212Cascade23
import A245212R24Cascade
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


theorem compress24 {j r:ℕ} (hn:0<n) (hr:n.primeFactors.card≤r) (hr1:1≤r)
    (hb:n^j≤(2*r*n.divisors.card)^(index23 r)) :
    n^(j-1)≤cap23 r := by
  by_cases hj:j=0
  · subst j;rw [Nat.zero_sub,pow_zero]
    unfold cap23 index23
    exact Nat.succ_le_of_lt (by positivity)
  let K:=index23 r
  have hk:0<K:=by unfold K index23;positivity
  have hw:=(full22 n).weight hk
  have hu:size22 n.primeFactors n.factorization=n:=
    (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [←(full22 n).tc,hu] at hw
  have h0:=(Nat.pow_le_pow_left (Nat.pow_le_pow_right hk hr) K)
  have h1:=hw.trans (Nat.mul_le_mul_right _ h0)
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [←pow_succ,show j-1+1=j by omega]
  rw [mul_pow (2*r)] at hb
  exact hb.trans ((Nat.mul_le_mul_left ((2*r)^K) h1).trans_eq (by rw [←mul_assoc,←mul_pow];rfl))

theorem Resonance23.eighth (v:Resonance23 p H t n) {r:ℕ} (hr:n.primeFactors.card+2≤r) :
    n^8≤cap23 r := by
  have h1:=Nat.pow_le_pow_left v.cascade24 9
  rw [←pow_mul] at h1
  have h2:8*6^n.primeFactors.card*9≤ index23 r:=by
    have h3:=Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide:0<6) hr)
    rw [pow_add] at h3
    unfold index23;linarith only [h3]
  have h4:0<n.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v.xpos.ne'⟩⟩
  have h5:=Nat.pow_le_pow_right (by positivity:0<2*(n.primeFactors.card+2)*n.divisors.card) h2
  have h6:=Nat.pow_le_pow_left (Nat.mul_le_mul_right n.divisors.card (Nat.mul_le_mul_left 2 hr)) (index23 r)
  exact compress24 (j:=9) v.xpos (by omega) (by omega) ((h1.trans h5).trans h6)

theorem Resonance23.eight (v:Resonance23 p H t n) : 8≤n := by
  have h:=v.abundant
  by_contra! hn
  have h1:n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7:=by omega
  rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact (by decide : ¬_) h

#print axioms compress24
#print axioms Resonance23.eighth
#print axioms Resonance23.eight
end OeisA245212
