import A245212Hybrid24
import A245212R25Core
import A245212R25Point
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


variable {n p e x q:ℕ}

theorem Tip25.simple (w:Tip25 p e x q 0) :
    p^(e+1)<q ∧ (q:ℤ)*E25 p e x 2=F (p^e*x)+S (p^e*x) := by
  have h:=w.big
  unfold Y25 at h
  refine ⟨by exact_mod_cast h,?_⟩
  have hh:=w.tail
  norm_num [show F 1=1 by norm_num [F,P],show S 1=1 by simp [S]] at hh
  exact hh

theorem giants25 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hg:cap23 n.primeFactors.card<n) :
    ∃ p x z:ℕ, Special23 n p ∧ 1<z ∧ (p^n.factorization p*x).Coprime z ∧
      n=p^n.factorization p*x*z ∧ Resonance23 p (n.factorization p+1) z.divisors.card x ∧
      n.primeFactors.card=x.primeFactors.card+z.primeFactors.card+1 ∧
      (2≤z.primeFactors.card ∨ (z.Prime ∧ p^(n.factorization p+1)<z ∧
        (z:ℤ)*E25 p (n.factorization p) x 2=F (p^n.factorization p*x)+S (p^n.factorization p*x))) := by
  obtain ⟨_,p,v,_⟩:=(dichotomy23 h ha hn).resolve_left hg.not_ge
  obtain ⟨x,z,hz,hc,he,r⟩:=v.exact
  refine ⟨p,x,z,v,hz,hc,he,r,v.parts25 hz hc he r,?_⟩
  rcases v.shape25 ha hg hz hc he r with left|⟨hq,w⟩
  · exact Or.inl left
  · exact Or.inr ⟨hq,w.simple⟩

theorem four25 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (hg:cap23 n.primeFactors.card<n) (hr:n.primeFactors.card=4) :
    ∃ p q ℓ k b:ℕ, Special23 n p ∧ q.Prime ∧ ℓ.Prime ∧ Odd ℓ ∧ 0<k ∧ 0<b ∧
      n=p^n.factorization p*(2^k*ℓ^(2*b))*q ∧ p^(n.factorization p+1)<q ∧
      Tip25 p (n.factorization p) (2^k*ℓ^(2*b)) q 0 := by
  obtain ⟨_,p,v,_⟩:=(dichotomy23 h ha hn).resolve_left hg.not_ge
  obtain ⟨x,z,hz,hc,he,r⟩:=v.exact
  have hd:=v.parts25 hz hc he r
  have hs:=r.support
  have hs':=card_pos.mpr (Nat.nonempty_primeFactors.mpr hz)
  obtain ⟨hq,w⟩:=(v.shape25 ha hg hz hc he r).resolve_left (by omega)
  obtain ⟨k,ℓ,b,hk,hb,hl,ho,hx⟩:=w.v.evenCore25 (by omega)
  subst x
  exact ⟨p,z,ℓ,k,b,v,hq,hl,ho,hk,hb,he,w.simple.1,w⟩

theorem odd_four25 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (ho:Odd n) (hr:n.primeFactors.card≤4) :
    n≤cap23 n.primeFactors.card ∨ n=1 := by
  by_cases hn:∃ k:ℕ,n=2^k
  · obtain ⟨k,rfl⟩:=hn
    rcases k with _|k
    · exact Or.inr rfl
    have hh:=ho.of_dvd_nat (dvd_pow_self 2 (Nat.succ_pos k).ne')
    rw [Nat.odd_iff] at hh;omega
  left
  by_contra! hg
  have hr':n.primeFactors.card=4:=by
    have hh:=((dichotomy23 h ha hn).resolve_left hg.not_ge).1;omega
  obtain ⟨p,q,ℓ,k,b,_,_,_,_,hk,_,he,_,_⟩:=four25 h ha hn hg hr'
  have hd:2∣n:=by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_pow_self 2 hk.ne') _) _) _
  have hh:=ho.of_dvd_nat hd
  rw [Nat.odd_iff] at hh;omega

#print axioms Tip25.simple
#print axioms giants25
#print axioms four25
#print axioms odd_four25
end OeisA245212
