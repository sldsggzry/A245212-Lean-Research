import A245212Clocks20
import A245212R21Height
import A245212R21Sharp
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


theorem Pair21.sixth {p q x e b:ℕ} (v:Pair21 p q x e b) :
    max (p^e) (q^b) ≤ (11*p*q*x)^6 := by
  have hi:=pow_le_pow_left₀ (sq_nonneg (F x)) (global21 v.pos) 2
  have hj:=mul_le_mul_of_nonneg_left hi (show 0≤((p:ℤ)*q)^6 by positivity)
  have hv : max ((p:ℤ)^e) ((q:ℤ)^b)≤(11*(p:ℤ)*q*x)^6:=by
    linarith only [v.height,hj,show 0≤((p:ℤ)*q)^6*(x:ℤ)^6 by positivity]
  exact_mod_cast hv

theorem Pair21.indices {p q x e b:ℕ} (v:Pair21 p q x e b) :
    e≤Nat.log p ((11*p*q*x)^6) ∧ b≤Nat.log q ((11*p*q*x)^6) := by
  exact ⟨Nat.le_log_of_pow_le v.hp.one_lt ((le_max_left _ _).trans v.sixth),
    Nat.le_log_of_pow_le v.hq.one_lt ((le_max_right _ _).trans v.sixth)⟩

/-- Uniform in the base cofactor and both primes; no bound on how many
distinct prime factors are in the cofactor. -/
theorem sixth_power21 {p q x e b:ℕ} (hp:p.Prime) (hq:q.Prime) (hl:p<q)
    (hx:0<x) (hc:(p*q).Coprime x) (he:0<e) (hb:0<b)
    (ha:a (p^e*(q^b*x))=(σ 1 (p^e*(q^b*x)):ℤ)) :
    max (p^e) (q^b) ≤ (11*p*q*x)^6 :=
  (show Pair21 p q x e b from ⟨⟨he,hb,ha⟩,hp,hq,hl,hx,hc⟩).sixth

/-- Exact reduction to an explicit finite rectangle, not a claim that
the rectangle is empty. -/
theorem rectangle21 {p q x:ℕ} (hp:p.Prime) (hq:q.Prime) (hl:p<q)
    (hx:0<x) (hc:(p*q).Coprime x) :
    (∀ e b:ℕ, 0<e → 0<b →
      (a (p^e*(q^b*x))=(σ 1 (p^e*(q^b*x)):ℤ) ↔ ∃ t:ℕ, p^e*(q^b*x)=2^t)) ↔
    (∀ e b:ℕ, 0<e → 0<b →
      e≤Nat.log p ((11*p*q*x)^6) → b≤Nat.log q ((11*p*q*x)^6) →
      (a (p^e*(q^b*x))=(σ 1 (p^e*(q^b*x)):ℤ) ↔ ∃ t:ℕ, p^e*(q^b*x)=2^t)) := by
  constructor
  · intro h e b he hb _ _
    exact h e b he hb
  · intro h e b he hb
    refine ⟨fun ha=>?_,sufficiency⟩
    have v:Pair21 p q x e b:=⟨⟨he,hb,ha⟩,hp,hq,hl,hx,hc⟩
    exact (h e b he hb v.indices.1 v.indices.2).mp ha

#print axioms Pair21.sixth
#print axioms Pair21.indices
#print axioms sixth_power21
#print axioms rectangle21
end OeisA245212
