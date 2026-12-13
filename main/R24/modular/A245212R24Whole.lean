import A245212Cascade23
import A245212R24Tau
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


theorem Block22.charge24 (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    (hs:s.Nonempty) {L:ℕ} (hc:2*s.card*(size22 s e*x).divisors.card≤L) :
    ∃ q∈s,q≤L*x := by
  have w:State23 ∅ s e x:=⟨⟨by simp,by simp,v.hx,by simp⟩,v,by simp⟩
  have he:num23 ∅ s e x=size22 s e*x:=by simp [num23,size22,mul_comm]
  have h:a (num23 ∅ s e x)=(σ 1 (num23 ∅ s e x):ℤ):=by rwa [he]
  have hh:=w.strict h hs
  have hz:z23 ∅ e x (tau22 s e)≠0:=by
    simp only [res23,z23,prod_empty,mul_one] at hh ⊢;omega
  by_contra! hb
  have hu:∀ i∈s,(↑(L*x+1):ℤ)≤ i:=by
    intro i hi;exact_mod_cast (show L*x+1≤ i from hb i hi)
  have hl:=w.min h hz (Int.natCast_nonneg (L*x+1)) (by simp) hu
  rw [w.near.d] at hl
  have h1: L*x+1≤((∅:Finset ℕ).card+s.card)*tau22 s e*
    (2*x*(size22 ∅ e*x).divisors.card*(tot22 ∅)^2):=by exact_mod_cast hl
  rw [v.tau] at hc
  simp only [card_empty,zero_add,tot22,prod_empty,size22,one_mul] at h1
  linarith only [h1,Nat.mul_le_mul_right x hc]

theorem Block22.entire24 (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    {L:ℕ} (hc:2*s.card*(size22 s e*x).divisors.card≤L) :
    L*(size22 s e*x)≤(L*x)^(tau22 s e) := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · subst s; simp [size22,tau22]
    obtain ⟨q,hq,hb⟩:=v.charge24 ha hs hc
    have h1:=cut22 hq e x
    have h2:2*(s.erase q).card*(size22 (s.erase q) e*(q^e q*x)).divisors.card≤L:=by
      rw [←h1,card_erase_of_mem hq]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).trans hc
    rw [h1] at ha ⊢
    have hh:=ih (s.erase q) (erase_ssubset hq) (v.split hq) ha h2
    have he:L*(q^e q*x)≤(L*x)^(e q+1):=by
      rw [pow_succ]
      exact (show L*(q^e q*x)=q^e q*(L*x) by ring).trans_le
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _))
    refine hh.trans ((Nat.pow_le_pow_left he _).trans_eq ?_)
    rw [←pow_mul,tau22,tau22,mul_prod_erase _ (fun i=>e i+1) hq]

theorem entire24 (h:0<n) (ha:a n=(σ 1 n:ℤ)) :
    (2*n.primeFactors.card*n.divisors.card)*n≤
      (2*n.primeFactors.card*n.divisors.card)^n.divisors.card := by
  have he:size22 n.primeFactors n.factorization=n:=
    (Nat.prod_primeFactors_pow_factorization h.ne').symm
  have hh:=(full22 n).entire24 (by rwa [he,mul_one])
    (L:=2*n.primeFactors.card*n.divisors.card) (by rw [he,mul_one])
  rwa [←(full22 n).tc,he,mul_one,mul_one] at hh

#print axioms Block22.charge24
#print axioms Block22.entire24
#print axioms entire24
end OeisA245212
