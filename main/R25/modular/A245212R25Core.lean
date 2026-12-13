import A245212Hybrid24
import A245212R25Parity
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


variable {p H t x:ℕ}

theorem two_prime_parts25 {m:ℕ} (h:m.primeFactors.card=2) :
    ∃ u v a b:ℕ, u.Prime ∧ v.Prime ∧ u<v ∧ m=u^(a+1)*v^(b+1) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at h
  | one => simp at h
  | prime_pow p e hp he => rw [Nat.primeFactors_prime_pow he.ne' hp,card_singleton] at h;omega
  | coprime x y hx hy hc _ _ =>
    rw [Nat.primeFactors_mul (by omega : x≠0) (by omega : y≠0),
        Finset.card_union_of_disjoint hc.disjoint_primeFactors] at h
    have h0:= Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hx)
    have h1:= Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hy)
    obtain ⟨u,a,hu,rfl⟩ := one_block6 hx (by omega)
    obtain ⟨v,b,hv,rfl⟩ := one_block6 hy (by omega)
    have hnep : u≠v:= by
      intro he
      subst v
      have hnot := Finset.disjoint_left.mp hc.disjoint_primeFactors
        (show u ∈ (u^(a+1)).primeFactors by rw [Nat.primeFactors_prime_pow (by omega) hu];simp)
      exact hnot (by rw [Nat.primeFactors_prime_pow (by omega) hu];simp)
    rcases lt_or_gt_of_ne hnep with hn|hn
    · exact ⟨u,v,a,b,hu,hv,hn,rfl⟩
    · exact ⟨v,u,b,a,hv,hu,hn,mul_comm _ _⟩

theorem Resonance23.core25 (w:Resonance23 p H t x) (h:x.primeFactors.card=2) :
    ∃ k ℓ a:ℕ, 0<k ∧ 0<a ∧ ℓ.Prime ∧ Odd ℓ ∧ x=2^k*ℓ^a := by
  obtain ⟨u,v,k,b,hu,hv,h0,he⟩:=two_prime_parts25 h
  have ho:=hv.odd_of_ne_two (by have:=hu.two_le;omega)
  have h1:u=2:=by
    by_contra h1
    have hh:=odd_two_prime_strict hu hv (hu.odd_of_ne_two h1) ho h0 k b
    rw [←he] at hh
    exact w.low.1.not_ge hh.le
  subst u
  exact ⟨k+1,v,b+1,Nat.succ_pos _,Nat.succ_pos _,hv,ho,he⟩

theorem Resonance23.evenCore25 (w:Resonance23 p H 2 x) (h:x.primeFactors.card=2) :
    ∃ k ℓ a:ℕ, 0<k ∧ 0<a ∧ ℓ.Prime ∧ Odd ℓ ∧ x=2^k*ℓ^(2*a) := by
  obtain ⟨k,ℓ,b,hk,hb,hl,ho,he⟩:=w.core25 h
  subst x
  obtain ⟨a,ha⟩:=w.oddExponent25 hl ho
  exact ⟨k,ℓ,a,hk,by omega,hl,ho,by rw [show b=2*a by omega]⟩

#print axioms two_prime_parts25
#print axioms Resonance23.core25
#print axioms Resonance23.evenCore25
end OeisA245212
