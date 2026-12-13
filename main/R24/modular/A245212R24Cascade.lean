import A245212Cascade23
import A245212R24Advance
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


theorem State23.cascade24 (v:State23 s u e x)
    (r:Resonance23 p H t (num23 s u e x))
    {L:ℕ} (hc:0<L) (hd:2*(s.card+u.card+2)*(num23 s u e x).divisors.card≤L)
    {i:ℕ} (hi:i≤2) :
    num23 s u e x≤(bank24 L p H t x s i)^(cost24 i*(2^s.card*6^u.card)) := by
  generalize hk:s.card+2*u.card+i=k
  induction k using Nat.strong_induction_on generalizing s u x i with
  | h k ih =>
    let C:=L*coeff24 p H t i
    by_cases h:s.Nonempty ∨ u.Nonempty
    · rcases v.advance24 r h hd hi with (⟨q,hp,hb⟩|⟨q,hp,hb⟩)|⟨j,hj,hb⟩
      · change _≤C*x*(tot22 s)^2 at hb
        have h1:=v.n_absorb hp
        have hs:0<s.card:=card_pos.mpr ⟨q,hp⟩
        have h2:(s.erase q).card+2*u.card+i<k:=by rw [card_erase_of_mem hp];omega
        have h3:2*((s.erase q).card+u.card+2)*(num23 (s.erase q) u e (q^e q*x)).divisors.card≤L:=by
          rw [h1,card_erase_of_mem hp]
          exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega:s.card-1+u.card+2≤s.card+u.card+2))).trans hd
        have low:=ih _ h2 (v.absorb hp) (by rw [h1];exact r) h3 hi rfl
        have h4:C*(q^e q*x)*(tot22 (s.erase q))^2≤(C*x*(tot22 s)^2)^2:=by
          have h5:=Nat.mul_le_mul_left (C*(q^e q*x)) (Nat.pow_le_pow_left (v.near.tot_drop hp) 2)
          have h6:=(Nat.pow_le_pow_right (v.near.hp q hp).pos (Nat.le_succ (e q))).trans hb
          exact h5.trans (by linarith only [Nat.mul_le_mul_right (C*x*(tot22 s)^2) h6])
        rw [h1] at low
        change _≤(C*x*(tot22 s)^2)^(cost24 i*(2^s.card*6^u.card))
        refine low.trans ((Nat.pow_le_pow_left h4 _).trans_eq ?_)
        rw [←pow_mul,card_erase_of_mem hp]
        have hh:2^s.card=2^(s.card-1)*2:=by rw [←pow_succ,show s.card-1+1=s.card by omega]
        rw [hh];ring
      · change _≤C*x*(tot22 s)^2 at hb
        have h1:=v.n_notice hp
        have hu:0<u.card:=card_pos.mpr ⟨q,hp⟩
        have h2:(insert q s).card+2*(u.erase q).card+i<k:=by
          rw [card_erase_of_mem hp,card_insert_of_notMem (v.fresh hp)];omega
        have h3:2*((insert q s).card+(u.erase q).card+2)*
            (num23 (insert q s) (u.erase q) e x).divisors.card≤L:=by
          rw [h1,card_erase_of_mem hp,card_insert_of_notMem (v.fresh hp),
            show s.card+1+(u.card-1)=s.card+u.card by omega];exact hd
        have low:=ih _ h2 (v.notice hp) (by rw [h1];exact r) h3 hi rfl
        have h4:C*x*(tot22 (insert q s))^2≤(C*x*(tot22 s)^2)^3:=by
          have hh:tot22 (insert q s)=(q-1)*tot22 s:=prod_insert (v.fresh hp)
          rw [hh,mul_pow]
          have h5:=Nat.pow_le_pow_left ((Nat.sub_le q 1).trans hb) 2
          linarith only [Nat.mul_le_mul_right (C*x*(tot22 s)^2) h5]
        rw [h1] at low
        change _≤(C*x*(tot22 s)^2)^(cost24 i*(2^s.card*6^u.card))
        refine low.trans ((Nat.pow_le_pow_left h4 _).trans_eq ?_)
        rw [←pow_mul,card_insert_of_notMem (v.fresh hp),pow_succ 2,card_erase_of_mem hp]
        have hh:6^u.card=6^(u.card-1)*6:=by rw [←pow_succ,show u.card-1+1=u.card by omega]
        rw [hh];ring

      · have hjk:s.card+2*u.card+j<k:=by omega
        have ht:=ih _ hjk v r hd (hj.le.trans hi) rfl
        rw [pow_mul] at ht ⊢
        exact ht.trans (Nat.pow_le_pow_left hb _)
    · push Not at h
      obtain ⟨hs,hu⟩:=h
      subst s;subst u
      have h1:0<C:=Nat.mul_pos hc (r.coeff24pos i)
      have h2:0<cost24 i:=by rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide
      have h3:=Nat.le_mul_of_pos_left x h1
      have h4:=Nat.pow_le_pow_right (Nat.mul_pos h1 v.near.hx) h2
      rw [pow_one] at h4
      simpa [C,bank24,potential24,num23,size22,tot22] using h3.trans h4

theorem Resonance23.cascade24 (r:Resonance23 p H t n) :
    n≤(2*(n.primeFactors.card+2)*n.divisors.card)^(8*6^n.primeFactors.card) := by
  have v:State23 ∅ n.primeFactors n.factorization 1:=
    ⟨⟨by simp,by simp,by decide,by simp⟩,full22 n,by simp⟩
  have hi:num23 ∅ n.primeFactors n.factorization 1=n:=by
    simp only [num23,size22,prod_empty,mul_one,one_mul]
    exact (Nat.prod_primeFactors_pow_factorization r.xpos.ne').symm
  have h2:0<n.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,r.xpos.ne'⟩⟩
  have h3:=v.cascade24 (by rw [hi];exact r)
    (L:=2*(n.primeFactors.card+2)*n.divisors.card) (by positivity) (by simp [hi])
    (i:=2) (by decide)
  simpa [hi,bank24,potential24,coeff24,cost24,tot22] using h3

#print axioms State23.cascade24
#print axioms Resonance23.cascade24
end OeisA245212
