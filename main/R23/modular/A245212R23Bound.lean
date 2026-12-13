import A245212Radical22
import A245212R23Cascade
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


def index23 (r:ℕ) := 2*6^r
def cap23 (r:ℕ) := (2*r*(index23 r)^r)^(index23 r)

theorem bound23 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k) (he:¬Except23 n) :
    n≤cap23 n.primeFactors.card := by
  let r:=n.primeFactors.card
  let K:=index23 r
  have hw:=(full22 n).weight (K:=K) (by unfold K index23;positivity)
  have hu:size22 n.primeFactors n.factorization=n:=
    (Nat.prod_primeFactors_pow_factorization h.ne').symm
  rw [←(full22 n).tc,hu] at hw
  have h1:=Nat.pow_le_pow_left (cascade23 h ha hn he) 2
  rw [←pow_mul,Nat.mul_comm (6^n.primeFactors.card),mul_pow (2*n.primeFactors.card)] at h1
  apply Nat.le_of_mul_le_mul_right _ h
  rw [←sq]
  exact h1.trans ((Nat.mul_le_mul_left ((2*r)^K) hw).trans_eq
    (by rw [←mul_assoc,←mul_pow];rfl))

theorem cap_bound23 {r:ℕ} (hr:3≤r) :
    cap23 r ≤ 2^(2*24^r) := by
  have h1:index23 r ≤ 2^(3*r+1):=by
    rw [index23,pow_succ' 2, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide:6≤2^3) _)
  have h2:=Nat.mul_le_mul (first22 r) (Nat.pow_le_pow_left h1 r)
  rw [←pow_mul,←pow_add] at h2
  have h3:r+(3*r+1)*r≤4^r:=by
    have h4:=Nat.pow_le_pow_left (first22 r) 2
    rw [←pow_mul,Nat.mul_comm r 2,pow_mul] at h4
    norm_num at h4
    nlinarith only [h4,hr]
  have h5:=Nat.pow_le_pow_left (h2.trans (Nat.pow_le_pow_right (by decide:0<2) h3)) (index23 r)
  unfold cap23
  refine h5.trans_eq ?_
  rw [←pow_mul,index23,show 24=(4:ℕ)*6 by decide,mul_pow]
  ring

#print axioms bound23
#print axioms cap_bound23
end OeisA245212
