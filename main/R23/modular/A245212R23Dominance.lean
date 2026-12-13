import A245212Radical22
import A245212R23Exceptional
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


variable {n p q:ℕ}

theorem tau_erase23 {s:Finset ℕ} (h:s⊆n.primeFactors) :
    2^s.card≤tau22 s n.factorization := by
  rw [←prod_const]
  exact prod_le_prod (fun _ _=>by decide) (fun i hi=>by have:=support_pos (h hi);omega)

theorem Special23.base (v:Special23 n p) :
    2^(n.primeFactors.card-1) ≤ 2*(p-2) := by
  have h:=v.mem
  have hd:=v.small
  rw [Nat.card_divisors (Nat.mem_primeFactors.mp h).2.2,
    ←prod_erase_mul n.primeFactors _ h] at hd
  have h1:=tau_erase23 (n:=n) (erase_subset p n.primeFactors)
  rw [card_erase_of_mem h] at h1
  exact h1.trans (Nat.le_of_mul_le_mul_right hd (Nat.succ_pos _))

theorem Special23.heavy (v:Special23 n p) (hr:3≤n.primeFactors.card) :
    2^(n.primeFactors.card-2)+2≤p ∧ p≤n.factorization p+1 := by
  have h:=v.base
  rw [show n.primeFactors.card-1=(n.primeFactors.card-2)+1 by omega,pow_succ] at h
  have hp:=(Nat.mem_primeFactors.mp v.mem).1.two_le
  exact ⟨by omega,Nat.le_of_dvd (Nat.succ_pos _) v.div⟩

theorem Special23.others (v:Special23 n p) (hr:3≤n.primeFactors.card)
    (hq:q∈n.primeFactors) (hqp:q≠p) :
    n.factorization q+1≤p-2 := by
  have hp:=v.mem
  have hq':q∈n.primeFactors.erase p:=mem_erase.mpr ⟨hqp,hq⟩
  have hd:=v.small
  rw [Nat.card_divisors (Nat.mem_primeFactors.mp hp).2.2,
    ←prod_erase_mul n.primeFactors _ hp,←prod_erase_mul (n.primeFactors.erase p) _ hq'] at hd
  have h1:=tau_erase23 (n:=n) ((erase_subset q (n.primeFactors.erase p)).trans (erase_subset p _))
  have h2:2≤tau22 ((n.primeFactors.erase p).erase q) n.factorization:=by
    refine le_trans (show 2^1≤2^((n.primeFactors.erase p).erase q).card from ?_) h1
    exact Nat.pow_le_pow_right (by decide) (by rw [card_erase_of_mem hq',card_erase_of_mem hp];omega)
  have h3:=(Nat.le_of_mul_le_mul_right hd (Nat.succ_pos _))
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ h2).trans h3) (by decide:0<2)

theorem Special23.unique (v:Special23 n p) (w:Special23 n q) (hr:3≤n.primeFactors.card) :
    p=q := by
  by_contra h
  have:=v.others hr w.mem (Ne.symm h)
  have:=w.others hr v.mem h
  have:=(v.heavy hr).2
  have:=(w.heavy hr).2
  omega

#print axioms tau_erase23
#print axioms Special23.base
#print axioms Special23.heavy
#print axioms Special23.others
#print axioms Special23.unique
end OeisA245212
