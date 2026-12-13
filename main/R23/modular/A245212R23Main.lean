import A245212Radical22
import A245212R23Bound
import A245212R23Dominance
import A245212R23Order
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


variable {n p:ℕ}

theorem Special23.four (v:Special23 n p) : 4≤n.primeFactors.card := by
  obtain ⟨x,z,hz,hc,hn,r⟩:=v.exact
  have hpp:=Nat.pow_pos r.pr.pos (n:=n.factorization p)
  have hz0:0<z:=by omega
  have hu:=r.support
  have he:=support_pos v.mem
  have hv:=card_pos.mpr (Nat.nonempty_primeFactors.mpr hz)
  let H:=n.factorization p
  have hh:n.primeFactors.card=(p^H*x*z).primeFactors.card:=congrArg
    (fun m:ℕ=>m.primeFactors.card) hn
  rw [hh,Nat.primeFactors_mul (Nat.mul_pos hpp r.xpos).ne' hz0.ne',
    card_union_of_disjoint hc.disjoint_primeFactors,Nat.primeFactors_mul hpp.ne' r.xpos.ne',
    card_union_of_disjoint (r.cop.pow_left _).disjoint_primeFactors,
    Nat.primeFactors_prime_pow he.ne' r.pr,card_singleton]
  omega

/-- If a non-dyadic solution is above an explicit doubly exponential
threshold, a single prime has the specified resonance, with all other
exponents separated from its base. This does not assert either
branch is empty. -/
theorem dichotomy23 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k) :
    n≤cap23 n.primeFactors.card ∨
    (4≤n.primeFactors.card ∧ ∃! p:ℕ,Special23 n p) := by
  by_cases he:Except23 n
  · obtain ⟨p,v⟩:=he
    exact Or.inr ⟨v.four,p,v,fun q w=>w.unique v (by have:=v.four;omega)⟩
  exact Or.inl (bound23 h ha hn he)

theorem giants23 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hg:cap23 n.primeFactors.card<n) :
    ∃ p∈n.primeFactors,
      p∣n.factorization p+1 ∧
      2^(n.primeFactors.card-2)+2≤p ∧ p≤n.factorization p+1 ∧
      n.divisors.card ≤ 2*(p-2)*(n.factorization p+1) ∧
      (∀ q∈n.primeFactors,q≠p → n.factorization q+1≤p-2) ∧
      (∃ x z:ℕ, n=p^n.factorization p*x*z ∧ 1<z ∧
        2*(x:ℤ)<S x ∧ S x<4*(x:ℤ) ∧
        0<a x ∧ (z.divisors.card:ℤ)*a x<S x ∧
        (p:ℤ)≤S x ∧ (n.factorization p:ℤ)+1<2*S x ∧
        Resonance23 p (n.factorization p+1) z.divisors.card x) := by
  obtain ⟨hr,p,v,_⟩:=(dichotomy23 h ha hn).resolve_left hg.not_ge
  have hw:3≤n.primeFactors.card:=by omega
  obtain ⟨x,z,hz,_,he,r⟩:=v.exact
  obtain ⟨h0,h1,h2,h3,h4⟩:=r.values
  refine ⟨p,v.mem,v.div,(v.heavy hw).1,(v.heavy hw).2,v.small,
    fun q hq hqp=>v.others hw hq hqp,x,z,he,hz,r.abundant,h2,h0,h1,h3,?_,r⟩
  simpa only [Nat.cast_add,Nat.cast_one] using h4

theorem short23 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (he:∀ p∈n.primeFactors, p∣n.factorization p+1 →
        n.factorization p+1<2^(n.primeFactors.card-2)+2) :
    n≤2^(2*24^n.primeFactors.card) := by
  refine le_trans ?_ (cap_bound23 (three_blocks6 h hn ha))
  by_contra! hg
  obtain ⟨p,hp,hd,hl,hu,_⟩:=giants23 h ha hn hg
  exact (he p hp hd).not_ge (hl.trans hu)

theorem three23 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hc:n.primeFactors.card≤3) : n≤cap23 3 := by
  rcases dichotomy23 h ha hn with hv|⟨h4,_⟩
  · rw [show n.primeFactors.card=3 by have:=three_blocks6 h hn ha;omega] at hv
    exact hv
  · omega

#print axioms Special23.four
#print axioms dichotomy23
#print axioms giants23
#print axioms short23
#print axioms three23
end OeisA245212
