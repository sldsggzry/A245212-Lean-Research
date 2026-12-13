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

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}


theorem State23.cascade (v:State23 s u e x)
    (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ))
    (hn:¬∃ k:ℕ,num23 s u e x=2^k) (he:¬Except23 (num23 s u e x))
    {C:ℕ} (hc:0<C) (hd:2*(s.card+u.card)*(num23 s u e x).divisors.card≤C) :
    num23 s u e x≤(C*x*(tot22 s)^2)^(2^s.card*6^u.card) := by
  generalize hk:s.card+2*u.card=k
  induction k using Nat.strong_induction_on generalizing s u x with
  | h k ih =>
    by_cases h:s.Nonempty ∨ u.Nonempty
    · rcases v.move ha hn he h hd with ⟨p,hp,hb⟩|⟨p,hp,hb⟩
      · have h1:=v.n_absorb hp
        have hs:0<s.card:=card_pos.mpr ⟨p,hp⟩
        have h2:(s.erase p).card+2*u.card<k:=by rw [card_erase_of_mem hp];omega
        have h3:2*((s.erase p).card+u.card)*(num23 (s.erase p) u e (p^e p*x)).divisors.card≤C:=by
          rw [h1,card_erase_of_mem hp]
          exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega:s.card-1+u.card≤s.card+u.card))).trans hd
        have low:=ih _ h2 (v.absorb hp) (by rw [h1];exact ha) (by rw [h1];exact hn)
          (by rw [h1];exact he) h3 rfl
        have h4:C*(p^e p*x)*(tot22 (s.erase p))^2≤(C*x*(tot22 s)^2)^2:=by
          have h5:=Nat.mul_le_mul_left (C*(p^e p*x)) (Nat.pow_le_pow_left (v.near.tot_drop hp) 2)
          have h6:=(Nat.pow_le_pow_right (v.near.hp p hp).pos (Nat.le_succ (e p))).trans hb
          exact h5.trans (by linarith only [Nat.mul_le_mul_right (C*x*(tot22 s)^2) h6])
        rw [h1] at low
        refine low.trans ((Nat.pow_le_pow_left h4 _).trans_eq ?_)
        rw [←pow_mul,←Nat.mul_assoc,card_erase_of_mem hp,←pow_succ' 2,
          show s.card-1+1=s.card by omega]
      · have h1:=v.n_notice hp
        have hu:0<u.card:=card_pos.mpr ⟨p,hp⟩
        have h2:(insert p s).card+2*(u.erase p).card<k:=by
          rw [card_erase_of_mem hp,card_insert_of_notMem (v.fresh hp)];omega
        have h3:2*((insert p s).card+(u.erase p).card)*
            (num23 (insert p s) (u.erase p) e x).divisors.card≤C:=by
          rw [h1,card_erase_of_mem hp,card_insert_of_notMem (v.fresh hp),
            show s.card+1+(u.card-1)=s.card+u.card by omega];exact hd
        have low:=ih _ h2 (v.notice hp) (by rw [h1];exact ha) (by rw [h1];exact hn)
          (by rw [h1];exact he) h3 rfl
        have h4:C*x*(tot22 (insert p s))^2≤(C*x*(tot22 s)^2)^3:=by
          have hh:tot22 (insert p s)=(p-1)*tot22 s:=prod_insert (v.fresh hp)
          rw [hh,mul_pow]
          have h5:=Nat.pow_le_pow_left ((Nat.sub_le p 1).trans hb) 2
          linarith only [Nat.mul_le_mul_right (C*x*(tot22 s)^2) h5]
        rw [h1] at low
        refine low.trans ((Nat.pow_le_pow_left h4 _).trans_eq ?_)
        rw [←pow_mul,card_insert_of_notMem (v.fresh hp),pow_succ 2,card_erase_of_mem hp]
        have hh:6^u.card=6^(u.card-1)*6:=by rw [←pow_succ,show u.card-1+1=u.card by omega]
        rw [hh];ring
    · push Not at h
      obtain ⟨hs,hu⟩:=h
      subst s;subst u
      simpa [num23,size22,tot22] using Nat.le_mul_of_pos_left x hc

theorem cascade23 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ))
    (hn:¬∃ k:ℕ,n=2^k) (he:¬Except23 n) :
    n≤(2*n.primeFactors.card*n.divisors.card)^(6^n.primeFactors.card) := by
  have v:State23 ∅ n.primeFactors n.factorization 1:=
    ⟨⟨by simp,by simp,by decide,by simp⟩,full22 n,by simp⟩
  have hi:num23 ∅ n.primeFactors n.factorization 1=n:=by
    simp only [num23,size22,prod_empty,mul_one,one_mul]
    exact (Nat.prod_primeFactors_pow_factorization h.ne').symm
  have h1:=three_blocks6 h hn ha
  have h2:0<n.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,h.ne'⟩⟩
  have h3:=v.cascade (by rwa [hi]) (by rwa [hi]) (by rwa [hi])
    (C:=2*n.primeFactors.card*n.divisors.card) (by positivity) (by simp [hi])
  simpa [hi,tot22] using h3

#print axioms State23.cascade
#print axioms cascade23
end OeisA245212
