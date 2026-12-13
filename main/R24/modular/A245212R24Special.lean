import A245212Cascade23
import A245212R24Shrink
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

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


theorem Special23.cost24 (v:Special23 n p)
    {z:ℕ} (hz:1<z) (hc:(p^n.factorization p*x).Coprime z)
    (hn:n=p^n.factorization p*x*z) (r:Resonance23 p (n.factorization p+1) z.divisors.card x) :
    x.primeFactors.card+2≤n.primeFactors.card := by
  have hpp:=Nat.pow_pos r.pr.pos (n:=n.factorization p)
  have hz0:0<z:=by omega
  have he:=support_pos v.mem
  have hv:=card_pos.mpr (Nat.nonempty_primeFactors.mpr hz)
  let h:=n.factorization p
  have hh:n.primeFactors.card=(p^h*x*z).primeFactors.card:=congrArg
    (fun m:ℕ=>m.primeFactors.card) hn
  rw [hh,Nat.primeFactors_mul (Nat.mul_pos hpp r.xpos).ne' hz0.ne',
    card_union_of_disjoint hc.disjoint_primeFactors,Nat.primeFactors_mul hpp.ne' r.xpos.ne',
    card_union_of_disjoint (r.cop.pow_left _).disjoint_primeFactors,
    Nat.primeFactors_prime_pow he.ne' r.pr,card_singleton]
  omega

theorem Special23.local24 (v:Special23 n p)
    (r:Resonance23 p (n.factorization p+1) t x) : n.divisors.card≤x^4 := by
  obtain ⟨_,_,hs,hp,hh⟩:=r.values
  have hu:p≤4*x:=by omega
  have hw:n.factorization p+1≤8*x:=by omega
  have h0:=Nat.mul_le_mul (Nat.mul_le_mul_left 2 ((Nat.sub_le p 2).trans hu)) hw
  have h1:=Nat.pow_le_pow_left r.eight 2
  have h2:=Nat.mul_le_mul_right (x^2) h1
  exact v.small.trans (h0.trans (by linarith only [h2]))

theorem Special23.square24 (v:Special23 n p) :
    n.divisors.card^2≤cap23 n.primeFactors.card := by
  obtain ⟨x,z,hz,hc,hn,r⟩:=v.exact
  have h1:=r.eighth (v.cost24 hz hc hn r)
  have h2:=Nat.pow_le_pow_left (v.local24 r) 2
  rw [←pow_mul] at h2
  exact h2.trans h1

#print axioms Special23.cost24
#print axioms Special23.local24
#print axioms Special23.square24
end OeisA245212
