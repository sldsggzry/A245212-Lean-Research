import A245212Box21
import A245212R22Block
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


theorem Block22.mult (v:Block22 s e x) (f:ℕ→ℤ)
    (hm:∀ {m n:ℕ}, m.Coprime n → f (m*n)=f m*f n) :
    f (size22 s e*x)= f x * ∏ i∈s,f (i^e i) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [size22]
  | @insert i s hi ih =>
    have h:=mem_insert_self i s
    have hv:=v.split h
    have he:=cut22 h e x
    rw [erase_insert hi] at hv he
    rw [he,ih hv,hm ((v.cop i h).pow_left _),prod_insert hi]
    ring

theorem Block22.tau (v:Block22 s e x) :
    (size22 s e*x).divisors.card=x.divisors.card*tau22 s e := by
  have hm:=v.mult P P_mul
  have hu:∏ i∈s,P (i^e i)=(size22 s e:ℤ)*tau22 s e:=by
    rw [size22,tau22,Nat.cast_prod,Nat.cast_prod,←prod_mul_distrib]
    exact prod_congr rfl fun i hi=>by rw [P_pp (v.hp i hi)];push_cast;rfl
  rw [hu,P,P,Nat.cast_mul] at hm
  apply Nat.cast_injective (R:=ℤ)
  rw [Nat.cast_mul]
  apply mul_left_cancel₀ (show (size22 s e:ℤ)*x≠0 by
    have:=v.pn;have:=v.hx;positivity)
  linarith only [hm]

theorem Block22.ay (_v:Block22 s e x) :
    ∏ i∈s,y22 e i=(size22 s e:ℤ)*rad22 s := by
  rw [size22,rad22,Nat.cast_prod,Nat.cast_prod,←prod_mul_distrib]
  exact prod_congr rfl fun i _=>by simp [y22,pow_succ]

theorem Block22.lhs (v:Block22 s e x) :
    d22 s e x * ∏ i∈s,y22 e i =
      (rad22 s:ℤ)*(tot22 s:ℤ)^2*(2*P (size22 s e*x)) := by
  rw [v.ay,d22,P,P,v.tau,Nat.cast_mul,Nat.cast_mul];ring

theorem Block22.rightF (v:Block22 s e x) :
    k22 s x * ∏ i∈s,(w22 e i+1) =
      (rad22 s:ℤ)*(tot22 s:ℤ)^2*F (size22 s e*x) := by
  have hw:∏ i∈s,(w22 e i+1)=(tot22 s:ℤ)^2 * ∏ i∈s,F (i^e i):=by
    rw [v.tot,←prod_pow,←prod_mul_distrib]
    exact prod_congr rfl fun i hi=>by
      unfold w22 u22 b22
      rw [F_exact21 (v.hp i hi)]; unfold y22; ring
  rw [hw,k22,v.mult F F_mul];ring

theorem Block22.rightS (v:Block22 s e x) :
    c22 s x * ∏ i∈s,(y22 e i-1) =
      (rad22 s:ℤ)*(tot22 s:ℤ)^2*S (size22 s e*x) := by
  have hw:∏ i∈s,(y22 e i-1)=(tot22 s:ℤ) * ∏ i∈s,S (i^e i):=by
    rw [v.tot,←prod_mul_distrib]
    exact prod_congr rfl fun i hi=>(S_geom (v.hp i hi) _).symm
  rw [hw,c22,←v.tot,v.mult S S_mul];ring

theorem Block22.cancel (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ)) :
    k22 s x * ∏ i∈s,(w22 e i+1) + c22 s x * ∏ i∈s,(y22 e i-1) =
      d22 s e x * ∏ i∈s,y22 e i := by
  rw [v.rightF,v.rightS,v.lhs,equation19 (Nat.mul_pos v.pn v.hx) ha,mul_add]

#print axioms Block22.mult
#print axioms Block22.tau
#print axioms Block22.ay
#print axioms Block22.lhs
#print axioms Block22.rightF
#print axioms Block22.rightS
#print axioms Block22.cancel
end OeisA245212
