import A245212Hybrid24
import A245212R25Square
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


variable {p e x q b H t:ℕ}

theorem Resonance23.six25 (v:Resonance23 p H t x) : 6≤p ∧ x.divisors.card≤p-2 := by
  have hw:4≤x.divisors.card:=(show 2^2≤2^x.primeFactors.card from
    Nat.pow_le_pow_right (by decide) v.support).trans (tau_floor6 v.xpos)
  have h1:=(Nat.mul_le_mul_right _ v.far).trans v.small
  omega

theorem Tip25.cost2 (w:Tip25 p e x q 1) :
    p^e*x*q^2≤442368*x^8 := by
  obtain ⟨hp,hx⟩:=w.v.six25
  obtain ⟨h1,h2⟩:=w.square
  have h3:=w.v.large24
  have h4:(e+1)^3≤6*x:=by
    apply (Nat.pow_le_pow_iff_left (by decide:2≠0)).mp
    rw [←pow_mul]
    refine (Nat.pow_le_pow_right (Nat.succ_pos _) hp).trans ?_
    exact ((exchange21 (by omega) h3).trans h1).trans (by rw [mul_pow];gcongr;decide)
  have h5:x.divisors.card^2≤p*(e+1):=by
    rw [sq];exact Nat.mul_le_mul (by omega) (by omega)
  have h6:=Nat.mul_le_mul_left (p^e) h5
  rw [←mul_assoc,←pow_succ] at h6
  have h7:=h6.trans (Nat.mul_le_mul_right (e+1) h1)
  calc
    p^e*x*q^2 ≤ p^e*x*(48*(e+1)*x.divisors.card*x^2)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = 2304*(p^e*x.divisors.card^2)*(e+1)^2*x^5 := by ring
    _ ≤ 2304*(32*x^2*(e+1))*(e+1)^2*x^5 := by gcongr
    _ = 73728*(e+1)^3*x^7 := by ring
    _ ≤ 73728*(6*x)*x^7 := by gcongr
    _ = 442368*x^8 := by ring

#print axioms Resonance23.six25
#print axioms Tip25.cost2
end OeisA245212
