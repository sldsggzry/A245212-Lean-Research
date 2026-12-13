import A245212Hybrid24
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


variable {p H t x r:ℕ}

theorem Resonance23.reserve25 (v:Resonance23 p H t x) (hr:x.primeFactors.card+2≤r) :
    442368*x^8≤cap23 r := by
  let K:=index23 r
  have hk:0<K:=by unfold K index23;positivity
  have hr0:=v.support
  have hk1:2592≤K:=Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (show 0<6 by decide) (by omega:4≤r))
  have h1:=Nat.pow_le_pow_left v.cascade24 9
  rw [←pow_mul] at h1
  have h2:8*6^x.primeFactors.card*9≤K:=by
    have h3:=Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide:0<6) hr)
    rw [pow_add] at h3
    unfold K index23;linarith only [h3]
  have h4:0<x.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v.xpos.ne'⟩⟩
  have h5:=Nat.pow_le_pow_right (by positivity:0<2*(x.primeFactors.card+2)*x.divisors.card) h2
  have h6:=Nat.pow_le_pow_left (Nat.mul_le_mul_right x.divisors.card (Nat.mul_le_mul_left 2 hr)) K
  have h7:=(h1.trans h5).trans h6
  have hw:=(full22 x).weight hk
  have hu:size22 x.primeFactors x.factorization=x:=
    (Nat.prod_primeFactors_pow_factorization v.xpos.ne').symm
  rw [←(full22 x).tc,hu] at hw
  rw [mul_pow] at h7
  have h8:x^8≤(2*r*K^x.primeFactors.card)^K:=by
    apply Nat.le_of_mul_le_mul_right _ v.xpos
    rw [←pow_succ]
    exact h7.trans ((Nat.mul_le_mul_left _ hw).trans_eq (by rw [←mul_assoc,←mul_pow]))
  have hb:442368≤(K^2)^K:=by
    have hk2:442368≤K^2:=(by decide:442368≤2592^2).trans (Nat.pow_le_pow_left hk1 2)
    exact hk2.trans (Nat.le_self_pow (by omega) _)
  have h9:=Nat.mul_le_mul hb h8
  rw [←mul_pow,show K^2 * (2*r*K^x.primeFactors.card) = 2*r*K^(x.primeFactors.card+2)
    by rw [pow_add];ring] at h9
  exact h9.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk hr)) K)

#print axioms Resonance23.reserve25
end OeisA245212
