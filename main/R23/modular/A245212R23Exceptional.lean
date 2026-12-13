import A245212Radical22
import A245212R23Core
import A245212R23Scale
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

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}


/-- Whole arithmetic exception, not just a divisibility test. -/
structure Special23 (n p:ℕ) : Prop where
  mem:p∈n.primeFactors
  div:p∣n.factorization p + 1
  small:n.divisors.card ≤ 2*(p-2)*(n.factorization p+1)
  exact:∃ x z:ℕ, 1<z ∧ (p^n.factorization p*x).Coprime z ∧
    n=p^n.factorization p*x*z ∧ Resonance23 p (n.factorization p+1) z.divisors.card x

def Except23 (n:ℕ) := ∃ p:ℕ, Special23 n p

theorem State23.singleton (v:State23 {p} u e x) (hu:u.Nonempty)
    (h:Resonance23 p (e p+1) (tau22 u e) x) :
    Special23 (num23 {p} u e x) p := by
  have hprime:=v.near.hp p (mem_singleton_self _)
  have hpp:0<p^e p:=Nat.pow_pos hprime.pos
  have hu':1<size22 u e:=Nat.nonempty_primeFactors.mp (by rw [v.far.primes];exact hu)
  have hx:=h.xpos
  have hp1:¬p∣size22 u e:=by
    intro hd
    have hm:p∈(size22 u e).primeFactors:=Nat.mem_primeFactors.mpr ⟨hprime,hd,v.far.pn.ne'⟩
    rw [v.far.primes] at hm
    exact v.fresh hm (mem_singleton_self _)
  have h1:(num23 {p} u e x).factorization p=e p:=by
    rw [num23,show size22 {p} e=p^e p by simp [size22],
      Nat.factorization_mul (Nat.mul_pos hpp hx).ne' v.far.pn.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hp1,add_zero,
      Nat.factorization_mul hpp.ne' hx.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hprime.coprime_iff_not_dvd.mp h.cop),
      add_zero,hprime.factorization_pow,Finsupp.single_eq_same]
  constructor
  · rw [num23,Nat.primeFactors_mul (Nat.mul_pos v.near.pn hx).ne' v.far.pn.ne',
      Nat.primeFactors_mul v.near.pn.ne' hx.ne',v.near.primes]
    simp
  · rw [h1];exact h.div
  · rw [h1,v.tau,v.near.tau,show tau22 {p} e=e p+1 by simp [tau22]]
    linarith only [Nat.mul_le_mul_right (e p+1) h.small]
  · rw [h1]
    refine ⟨x,size22 u e,hu',?_,?_,by rw [v.far.tc];exact h⟩
    · simpa only [size22,prod_singleton] using v.cop
    · simp [num23,size22]

theorem State23.separate (v:State23 s u e x) (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    (hn:¬∃ k:ℕ,num23 s u e x=2^k) (he:¬Except23 (num23 s u e x))
    (h:s.Nonempty ∨ u.Nonempty) : z23 s e x (tau22 u e)≠0 := by
  rcases u.eq_empty_or_nonempty with hu|hu
  · subst u
    simp only [num23,show size22 ∅ e=1 by simp [size22],mul_one] at ha hn
    have hs:s.Nonempty:=h.resolve_right (by simp)
    simpa [z23,z22,tau22] using v.near.universal ha hn hs
  intro hz
  have ht:=v.far.tau_two hu
  obtain ⟨p,hp,hd,hs⟩:=v.near.bad23 (v.strict ha hu) hz ht
  subst s
  exact he ⟨p,v.singleton hu (one23 v.near ht hd hs hz)⟩

theorem State23.move (v:State23 s u e x) (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    (hn:¬∃ k:ℕ,num23 s u e x=2^k) (he:¬Except23 (num23 s u e x))
    (h:s.Nonempty ∨ u.Nonempty)
    {C:ℕ} (hc:2*(s.card+u.card)*(num23 s u e x).divisors.card≤C) :
    (∃ p∈s,p^(e p+1)≤C*x*(tot22 s)^2) ∨ (∃ p∈u,p≤C*x*(tot22 s)^2) := by
  by_contra! hb
  obtain ⟨hl,hr⟩:=hb
  let m:=C*x*(tot22 s)^2+1
  have hy:∀ i∈s,(m:ℤ)≤y22 e i:=by
    intro i hi
    unfold y22
    exact_mod_cast (show m≤ i^(e i+1) from hl i hi)
  have hu:∀ i∈u,(m:ℤ)≤ i:=by
    intro i hi
    exact_mod_cast (show m≤ i from hr i hi)
  have hh:=v.min ha (v.separate ha hn he h) (Int.natCast_nonneg m) hy hu
  rw [v.near.d] at hh
  have hh':m≤(s.card+u.card)*tau22 u e*(2*x*(size22 s e*x).divisors.card*(tot22 s)^2)
    :=by exact_mod_cast hh
  rw [v.tau] at hc
  have hw:=Nat.mul_le_mul_right (x*(tot22 s)^2) hc
  unfold m at hh'
  linarith only [hh',hw]

#print axioms State23.singleton
#print axioms State23.separate
#print axioms State23.move
end OeisA245212
