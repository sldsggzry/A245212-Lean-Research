import A245212Box21
import A245212R22Minimum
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


theorem local_weight22 {K:ℕ} (hK:0<K) {q:ℕ} (hq:2≤q) (j:ℕ) :
    (j+1)^K≤K^K*q^j := by
  have h1:j+1≤K*2^(j/K):=(Nat.lt_mul_div_succ j hK).trans_le
    (Nat.mul_le_mul_left _ (show j/K+1≤2^(j/K) from Nat.lt_two_pow_self))
  calc
    _ ≤ (K*2^(j/K))^K:=Nat.pow_le_pow_left h1 K
    _ = K^K*2^(j/K*K):=by rw [mul_pow,←pow_mul]
    _ ≤ _:=Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hq _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self _ _)))

theorem Block22.weight (v:Block22 s e x) {K:ℕ} (hK:0<K) :
    (tau22 s e)^K ≤ (K^s.card)^K*size22 s e := by
  have h1:∏ i∈s,(e i+1)^K≤∏ i∈s,(K^K*i^e i):=
    prod_le_prod (fun _ _=>Nat.zero_le _) fun i hi=>local_weight22 hK (v.hp i hi).two_le _
  rw [prod_mul_distrib,prod_const,prod_pow,←pow_mul,Nat.mul_comm K s.card,pow_mul] at h1
  exact h1

theorem first22 (r:ℕ) : 2*r≤2^r := by
  cases r with
  | zero => decide
  | succ r =>
    induction r with
    | zero => decide
    | succ r ih =>
      rw [pow_succ 2 (r+1)];omega

theorem Block22.absorb (v:Block22 s e x) :
    (tau22 s e)^(2^(s.card+1)) ≤
    ((rad22 s)^(s.card+1))^(2^(s.card+1))*size22 s e := by
  have h1:(2^(s.card+1))^s.card≤(rad22 s)^(s.card+1):=by
    rw [←pow_mul,Nat.mul_comm (s.card+1),pow_mul]
    exact Nat.pow_le_pow_left v.rad _
  exact (v.weight (by positivity)).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 _))

#print axioms local_weight22
#print axioms Block22.weight
#print axioms first22
#print axioms Block22.absorb
end OeisA245212
