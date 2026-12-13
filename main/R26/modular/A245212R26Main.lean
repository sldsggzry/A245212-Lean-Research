import A245212Tips25
import A245212R26Cover
import A245212R26Reject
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


variable {p h k l e n x:ℕ}

theorem Bi26.impossible (b:Bi26 p h k l e) : False := b.reject (complete26 b)

theorem Resonance23.three26 (v:Resonance23 p h 2 x) : 3≤x.primeFactors.card := by
  by_contra! hh
  obtain ⟨k,l,a,hk,ha,hl,ho,he⟩:=v.evenCore25 (by have:=v.support;omega)
  subst x
  exact (show Bi26 p h k l (2*a) from
    ⟨v,hl,ho,hk,by omega,⟨a,by omega⟩⟩).impossible

theorem giant_support26 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hg:cap23 n.primeFactors.card<n) : 5≤n.primeFactors.card := by
  have h4:=((dichotomy23 h ha hn).resolve_left hg.not_ge).1
  by_contra! hh
  obtain ⟨p,x,z,v,hz,hc,he,r,hs,hu⟩:=giants25 h ha hn hg
  have hx:=r.support
  have hw:=card_pos.mpr (Nat.nonempty_primeFactors.mpr hz)
  obtain ⟨hq,w⟩:=(v.shape25 ha hg hz hc he r).resolve_left (by omega)
  have hh':=w.v.three26
  omega

/-- The height limit is uniform for at most four distinct primes.
It is not an assertion that no solution exists below the limit. -/
theorem four26 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hr:n.primeFactors.card≤4) : n≤cap23 n.primeFactors.card := by
  by_contra! hg
  have:=giant_support26 h ha hn hg
  omega

theorem four_count26 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hr:n.primeFactors.card≤4) :
    n.divisors.card≤8*2592^8 := by
  have hh:=light_tau24 h (four26 h ha hn hr)
  unfold light24 index23 at hh
  have hw:=Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide:0<6) hr)
  have hb:2*6^n.primeFactors.card≤2592:=hw.trans (by decide)
  exact hh.trans (Nat.mul_le_mul (by omega)
    ((Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by decide) (by omega))))

#print axioms Bi26.impossible
#print axioms Resonance23.three26
#print axioms giant_support26
#print axioms four26
#print axioms four_count26
end OeisA245212
