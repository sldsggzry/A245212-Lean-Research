import A245212Box21
import A245212R22Minimum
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

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem Block22.tot_pos (v:Block22 s e x) : 0<tot22 s :=
  prod_pos fun i hi=>Nat.sub_pos_of_lt (v.hp i hi).one_lt

theorem Block22.tot_drop (v:Block22 s e x) (hp:p∈s) : tot22 (s.erase p)≤tot22 s := by
  have hu:tot22 (s.erase p)*(p-1)=tot22 s:=prod_erase_mul s (fun t=>t-1) hp
  exact (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt (v.hp p hp).one_lt)).trans_eq hu

theorem Block22.ladder (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    (hn:¬ ∃ t:ℕ, size22 s e*x=2^t)
    {C:ℕ} (hc:0<C) (hc':2*s.card*(size22 s e*x).divisors.card≤C) :
    size22 s e*x ≤ (C*x*(tot22 s)^2)^(2^s.card) := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · subst s
      simpa [size22,tot22] using Nat.le_mul_of_pos_left x hc
    obtain ⟨p,hp,hp'⟩:=min_block22 v ha hn hs
    have ht:=cut22 hp e x
    have hg:p^e p≤C*x*(tot22 s)^2:=by
      have h0:=Nat.pow_le_pow_right (v.hp p hp).pos (Nat.le_succ (e p))
      have h1:=(Nat.mul_le_mul_right (x*(tot22 s)^2) hc')
      exact h0.trans (hp'.trans (by linarith only [h1]))
    have hh:C*(p^e p*x)*(tot22 (s.erase p))^2≤(C*x*(tot22 s)^2)^2:=by
      have h2:=Nat.mul_le_mul_left (C*(p^e p*x)) (Nat.pow_le_pow_left (v.tot_drop hp) 2)
      exact h2.trans (by linarith only [Nat.mul_le_mul_right (C*x*(tot22 s)^2) hg])
    have hu:2*(s.erase p).card*(size22 (s.erase p) e*(p^e p*x)).divisors.card≤C:=by
      rw [←ht,card_erase_of_mem hp]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).trans hc'
    rw [ht] at ha hn ⊢
    have h3:=ih (s.erase p) (erase_ssubset hp) (v.split hp) ha hn hu
    refine h3.trans ((Nat.pow_le_pow_left hh _).trans_eq ?_)
    rw [←pow_mul,card_erase_of_mem hp,←pow_succ',show (s.card-1).succ=s.card by have:=card_pos.mpr hs;omega]

theorem full22 (n:ℕ) : Block22 n.primeFactors n.factorization 1 :=
  ⟨fun _ hi=>(Nat.mem_primeFactors.mp hi).1,fun _ hi=>support_pos hi,
    by decide,fun _ _=>Nat.coprime_one_right _⟩

theorem ladder22 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ t:ℕ,n=2^t) :
    n≤(2*n.primeFactors.card*n.divisors.card*(tot22 n.primeFactors)^2)^(2^n.primeFactors.card) := by
  have hs:1<n:=by
    by_contra! h1;apply hn;exact ⟨0,by rw [pow_zero];omega⟩
  have hc:0<n.primeFactors.card:=card_pos.mpr (Nat.nonempty_primeFactors.mpr hs)
  have hd:0<n.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,h.ne'⟩⟩
  have he:size22 n.primeFactors n.factorization*1=n:=by
    rw [mul_one];exact (Nat.prod_primeFactors_pow_factorization h.ne').symm
  have ht:=(full22 n).ladder (by rw [he];exact ha) (by rw [he];exact hn)
    (C:=2*n.primeFactors.card*n.divisors.card) (by positivity) (by rw [he])
  rwa [he,mul_one] at ht

#print axioms Block22.tot_pos
#print axioms Block22.tot_drop
#print axioms Block22.ladder
#print axioms full22
#print axioms ladder22
end OeisA245212
