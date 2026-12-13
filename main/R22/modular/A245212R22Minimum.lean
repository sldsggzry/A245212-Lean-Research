import A245212Box21
import A245212R22Small
import A245212R22Separation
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


theorem Block22.d (v:Block22 s e x) :
    d22 s e x=↑(2*x*(size22 s e*x).divisors.card*(tot22 s)^2:ℕ) := by
  rw [d22,P,v.tau]; push_cast;ring

/-- Simultaneous truncation at arbitrarily many distinct primes, uniformly in x. -/
theorem min_block22 (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    (hn:¬ ∃ t:ℕ, size22 s e*x=2^t) (hs:s.Nonempty) :
    ∃ i∈s, i^(e i+1)≤2*s.card*x*(size22 s e*x).divisors.card*(tot22 s)^2 := by
  obtain ⟨i,hi,hmin⟩:=exists_mem_eq_inf' hs (y22 e)
  have hl:=v.min ha (v.universal ha hn hs) (v.py i hi).le
    (fun j hj=>hmin ▸ inf'_le (y22 e) hj)
  rw [v.d,y22] at hl
  have hw: i^(e i+1) ≤ s.card*(2*x*(size22 s e*x).divisors.card*(tot22 s)^2)
    := by exact_mod_cast hl
  exact ⟨i,hi,by linarith only [hw]⟩

theorem tot_le22 (s:Finset ℕ) : tot22 s≤rad22 s :=
  prod_le_prod (fun _ _=>Nat.zero_le _) (fun _ _=>Nat.sub_le _ _)

theorem Block22.rad (v:Block22 s e x) : 2^s.card≤rad22 s := by
  rw [←prod_const];exact prod_le_prod (fun _ _=>Nat.zero_le _) (fun i hi=>(v.hp i hi).two_le)

theorem Block22.rad_drop (v:Block22 s e x) (hp:p∈s) : rad22 (s.erase p)≤rad22 s := by
  have hu:rad22 (s.erase p)*p=rad22 s:=prod_erase_mul s (fun t=>t) hp
  exact (Nat.le_mul_of_pos_right _ (v.hp p hp).pos).trans_eq hu

#print axioms Block22.d
#print axioms min_block22
#print axioms tot_le22
#print axioms Block22.rad
#print axioms Block22.rad_drop
end OeisA245212
