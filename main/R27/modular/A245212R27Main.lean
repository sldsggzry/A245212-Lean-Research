import A245212Quartet26
import A245212R27Cover
import A245212R27Reject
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


variable {p h t k l e n x:ℕ}

theorem Duo27.impossible (b:Duo27 p h t k l e) : False := b.reject (complete27 b)

/-- No assumption on t beyond those in the actual resonance identities. -/
theorem Resonance23.support27 (v:Resonance23 p h t x) : 3≤x.primeFactors.card := by
  by_contra! hh
  obtain ⟨k,l,e,hk,he,hl,ho,hx⟩:=v.core25 (by have:=v.support;omega)
  subst x
  exact (show Duo27 p h t k l e from ⟨v,hl,ho,hk,he⟩).impossible

theorem giant_shape27 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hg:cap23 n.primeFactors.card<n) :
    ∃ p x z:ℕ, Special23 n p ∧ 1<z ∧ (p^n.factorization p*x).Coprime z ∧
      n=p^n.factorization p*x*z ∧ Resonance23 p (n.factorization p+1) z.divisors.card x ∧
      3≤x.primeFactors.card ∧ z.primeFactors.card+4≤n.primeFactors.card ∧
      (2≤z.primeFactors.card ∨ (z.Prime ∧ p^(n.factorization p+1)<z ∧
        (z:ℤ)*E25 p (n.factorization p) x 2=F (p^n.factorization p*x)+S (p^n.factorization p*x))) := by
  obtain ⟨p,x,z,v,hz,hc,he,r,hs,hu⟩:=giants25 h ha hn hg
  exact ⟨p,x,z,v,hz,hc,he,r,r.support27,by have:=r.support27;omega,hu⟩

theorem five27 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hg:cap23 n.primeFactors.card<n) (hr:n.primeFactors.card=5) :
    ∃ p x q:ℕ, Special23 n p ∧ x.primeFactors.card=3 ∧
      n=p^n.factorization p*x*q ∧ q.Prime ∧ p^(n.factorization p+1)<q ∧
      n.factorization q=1 ∧ Tip25 p (n.factorization p) x q 0 := by
  obtain ⟨p,x,q,v,hz,hc,he,r,hs,_⟩:=giants25 h ha hn hg
  have hx:=r.support27
  have hw:=card_pos.mpr (Nat.nonempty_primeFactors.mpr hz)
  obtain ⟨hq,w⟩:=(v.shape25 ha hg hz hc he r).resolve_left (by omega)
  refine ⟨p,x,q,v,by omega,he,hq,w.simple.1,?_,w⟩
  have hh:=congrArg (fun m:ℕ=>m.factorization q) he
  have h0:=Nat.mul_pos (Nat.pow_pos r.pr.pos (n:=n.factorization p)) r.xpos
  rw [hh,Nat.factorization_mul h0.ne' hq.ne_zero,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hc.symm),zero_add,
    hq.factorization,Finsupp.single_eq_same]

theorem no_single27 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hr:n.primeFactors.card≤5) (hs:∀ q∈n.primeFactors, q≠2 → n.factorization q≠1) :
    n≤cap23 n.primeFactors.card := by
  by_contra! hg
  obtain ⟨p,x,q,v,_,_,hq,hb,he,w⟩:=five27 h ha hn hg (by have:=giant_support26 h ha hn hg;omega)
  have hw:q∈n.primeFactors:=by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,he];decide
  have hu:p≤p^(n.factorization p+1):=Nat.le_self_pow (Nat.succ_pos _).ne' _
  exact hs q hw (by have:=w.v.six25;omega) he

#print axioms Duo27.impossible
#print axioms Resonance23.support27
#print axioms giant_shape27
#print axioms five27
#print axioms no_single27
end OeisA245212
