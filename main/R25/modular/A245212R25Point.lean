import A245212Hybrid24
import A245212R25Cost
import A245212R25Cube
import A245212R25Reserve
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


variable {n p e x q b r z:ℕ}

theorem Tip25.cost3 (w:Tip25 p e x q b) (hb:2≤b) :
    p^e*x*q^(b+1)≤1024*x^6 := by
  obtain ⟨h1,h2⟩:=w.cube hb
  have h3:=(Nat.pow_le_pow_right w.v.pr.pos (Nat.le_succ e)).trans h1
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right x h3) h2).trans_eq (by ring)

theorem Tip25.light (w:Tip25 p e x q b) (hb:0<b)
    (hr:x.primeFactors.card+2≤r) :
    p^e*x*q^(b+1)≤cap23 r := by
  refine le_trans ?_ (w.v.reserve25 hr)
  by_cases h:b=1
  · subst b;exact w.cost2
  exact (w.cost3 (by omega)).trans (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right w.v.xpos (by decide)))

theorem Special23.shape25 (v:Special23 n p) (ha:a n=(σ 1 n:ℤ))
    (hg:cap23 n.primeFactors.card<n)
    (hz:1<z) (hc:(p^n.factorization p*x).Coprime z)
    (hn:n=p^n.factorization p*x*z) (d:Resonance23 p (n.factorization p+1) z.divisors.card x) :
    2≤z.primeFactors.card ∨
    (z.Prime ∧ Tip25 p (n.factorization p) x z 0) := by
  by_cases h:2≤z.primeFactors.card
  · exact Or.inl h
  obtain ⟨q,b,hq,he⟩:=one_block6 hz (by omega)
  have hr:=v.cost24 hz hc hn d
  subst z
  rw [←ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hq] at d
  have heq:a (p^n.factorization p*x*q^(b+1))=(σ 1 (p^n.factorization p*x*q^(b+1)):ℤ):=
    by rw [←hn];exact ha
  have w:Tip25 p (n.factorization p) x q b:=⟨d,hq,hc,heq⟩
  have h0:b=0:=by
    by_contra h0
    exact hg.not_ge (hn.trans_le (w.light (Nat.pos_of_ne_zero h0) hr))
  subst b;rw [pow_one];exact Or.inr ⟨hq,w⟩

theorem Special23.parts25 (v:Special23 n p)
    (hz:1<z) (hc:(p^n.factorization p*x).Coprime z)
    (hn:n=p^n.factorization p*x*z) (r:Resonance23 p (n.factorization p+1) z.divisors.card x) :
    n.primeFactors.card=x.primeFactors.card+z.primeFactors.card+1 := by
  have hpp:=Nat.pow_pos r.pr.pos (n:=n.factorization p)
  have hz0:0<z:=by omega
  have he:=support_pos v.mem
  let h:=n.factorization p
  have hh:n.primeFactors.card=(p^h*x*z).primeFactors.card:=congrArg
    (fun m:ℕ=>m.primeFactors.card) hn
  rw [hh,Nat.primeFactors_mul (Nat.mul_pos hpp r.xpos).ne' hz0.ne',
    card_union_of_disjoint hc.disjoint_primeFactors,Nat.primeFactors_mul hpp.ne' r.xpos.ne',
    card_union_of_disjoint (r.cop.pow_left _).disjoint_primeFactors,
    Nat.primeFactors_prime_pow he.ne' r.pr,card_singleton]
  omega

#print axioms Tip25.cost3
#print axioms Tip25.light
#print axioms Special23.shape25
#print axioms Special23.parts25
end OeisA245212
