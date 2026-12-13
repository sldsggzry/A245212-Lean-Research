import A245212Box21
import A245212R22Nozero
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


theorem singleton22 (v:Block22 {p} e x)
    (ha:a (size22 {p} e*x)=(σ 1 (size22 {p} e*x):ℤ))
    (hn:¬ ∃ t:ℕ, size22 {p} e*x=2^t) :
    z22 {p} e x≠0 := by
  intro hz
  have h1:=v.cancel ha
  have hp:=v.hp p (mem_singleton_self _)
  simp only [size22,prod_singleton] at ha hn
  have hx:1<x:=by
    by_contra! hu
    have hx:=v.hx
    have hx1:x=1:=by omega
    subst x
    apply hn
    exact (conjecture_two_times_prime_pow 0 hp (e p)).mp (by simpa using ha) |>.imp
      (fun j hj=>by simpa using hj)
  have h2:=nonzero_single21 hp hx (v.cop p (mem_singleton_self _)) (v.he p (mem_singleton_self _)) ha
  simp only [z22,prod_singleton] at hz
  simp only [prod_singleton,w22] at h1
  have h3:k22 {p} x = c22 {p} x:=by
    linarith only [h1,congrArg (fun t:ℤ=> t*y22 e p) hz]
  simp only [k22,c22,rad22,prod_singleton,b22] at h3
  have h4:axisC20 p x=0:=by
    apply mul_left_cancel₀ (Int.natCast_pos.mpr hp.pos).ne'
    unfold axisC20;linarith only [h3]
  rw [h4,abs_zero] at h2
  exact (pow_pos (Int.natCast_pos.mpr hp.pos) (e p)).not_ge h2

theorem doubleton22 {q:ℕ} (hpq:p<q) (v:Block22 {p,q} e x)
    (ha:a (size22 {p,q} e*x)=(σ 1 (size22 {p,q} e*x):ℤ)) :
    z22 {p,q} e x≠0 := by
  have hp:p∈({p,q}:Finset ℕ):=by simp
  have hq:q∈({p,q}:Finset ℕ):=by simp
  have hn:p∉({q}:Finset ℕ):=by simp [hpq.ne]
  have h:Pair21 p q x (e p) (e q) := by
    refine ⟨⟨v.he p hp,v.he q hq,?_⟩,v.hp p hp,v.hp q hq,hpq,v.hx,(v.cop p hp).mul_left (v.cop q hq)⟩
    simpa only [size22,prod_insert hn,prod_singleton,mul_assoc] using ha
  have hei:(p:ℤ)-1=(↑(p-1):ℤ):=by rw [Nat.cast_sub h.hp.one_le];norm_num
  have hej:(q:ℤ)-1=(↑(q-1):ℤ):=by rw [Nat.cast_sub h.hq.one_le];norm_num
  have hz:z22 {p,q} e x=Z21 p q x (e p) (e q):=by
    simp only [z22,k22,c22,d22,rad22,tau22,tot22,u22,b22,prod_insert hn,prod_singleton,
      Z21,K21,N21,T21,R21,Nat.cast_mul,Nat.cast_add,Nat.cast_one,←hei,←hej]
    ring
  rw [hz];exact h.notzero

theorem Block22.universal (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    (hn:¬ ∃ t:ℕ, size22 s e*x=2^t) (hs:s.Nonempty) :
    z22 s e x≠0 := by
  have hc:=card_pos.mpr hs
  by_cases h:3≤s.card
  · exact v.notzero ha h
  by_cases h1:s.card=1
  · obtain ⟨p,rfl⟩:=Finset.card_eq_one.mp h1;exact singleton22 v ha hn
  obtain ⟨p,q,hpq,rfl⟩:=Finset.card_eq_two.mp (by omega:s.card=2)
  rcases lt_or_gt_of_ne hpq with hlt|hlt
  · exact doubleton22 hlt v ha
  · rw [Finset.pair_comm] at v ha ⊢
    exact doubleton22 hlt v ha

#print axioms singleton22
#print axioms doubleton22
#print axioms Block22.universal
end OeisA245212
