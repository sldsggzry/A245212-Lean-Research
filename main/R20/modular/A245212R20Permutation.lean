import A245212Supply19
import A245212R20Rigid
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


theorem section20 {p q:ℕ} (hp:p.Prime) (hc:p.Coprime q) (r i j:ℕ) :
    (q:ℤ)^(r+(p-1)*i) ≡ (q:ℤ)^(r+(p-1)*j) [ZMOD (p:ℤ)] := by
  rw [pow_add,pow_add,pow_mul,pow_mul]
  have h:=fermat20 hp hc
  have hi := h.pow i
  have hj := h.pow j
  rw [one_pow] at hi hj
  exact (hi.trans hj.symm).mul_left _

theorem section_iff20 {p q d:ℕ} (hp:p.Prime) (hq:q.Prime) (hc:p.Coprime q)
    {A B:ℤ} (ha:¬(p:ℤ)∣A) (hu:¬(p:ℤ)∣(q:ℤ)-1) (r i j:ℕ) :
    W20 A B q (r+(p-1)*i) ≡ W20 A B q (r+(p-1)*j) [ZMOD (p:ℤ)^d] ↔
    i ≡ j [MOD p^d] := by
  rw [weight_iff20 hp hq hc ha hu (section20 hp hc r i j)]
  have hh:p.Coprime (p-1):=(Nat.coprime_self_sub_right hp.one_lt.le).mpr (Nat.coprime_one_right _)
  constructor
  · intro ht
    exact Nat.ModEq.cancel_left_of_coprime (hh.pow_left d).gcd_eq_one
      (Nat.ModEq.add_left_cancel' r ht)
  · intro ht;exact (ht.mul_left _).add_left _

/-- Independent of any conjectured solution: on each section of exponents
modulo p−1, the linear combination permutes all residues modulo p^d. -/
theorem permutation20 {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hc:p.Coprime q)
    {A B:ℤ} (ha:¬(p:ℤ)∣A) (hu:¬(p:ℤ)∣(q:ℤ)-1) (r d:ℕ) :
    Function.Bijective (fun i:ZMod (p^d)=>
      (W20 A B q (r+(p-1)*i.val):ZMod (p^d))) := by
  let _ : NeZero (p^d) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  apply Finite.injective_iff_bijective.mp
  intro i j hij
  rw [ZMod.intCast_eq_intCast_iff,Nat.cast_pow] at hij
  have h: i.val ≡ j.val [MOD p^d]:=(section_iff20 hp hq hc ha hu _ _ _).mp hij
  exact ZMod.val_injective _ (h.eq_of_lt_of_lt i.val_lt j.val_lt)

/-- There is exactly one residue class of indices t yielding the prescribed
target, for exponents r+(p-1)t. -/
theorem unique_class20 {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hc:p.Coprime q)
    {A B:ℤ} (ha:¬(p:ℤ)∣A) (hu:¬(p:ℤ)∣(q:ℤ)-1) (r d:ℕ) (z:ℤ) :
    ∃ i:ℕ, i<p^d ∧ ∀ t:ℕ,
      W20 A B q (r+(p-1)*t) ≡ z [ZMOD (p:ℤ)^d] ↔ t ≡ i [MOD p^d] := by
  let _ : NeZero (p^d) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  obtain ⟨i,hi⟩:=(permutation20 (B:=B) hp hq hc ha hu r d).2 (z:ZMod (p^d))
  rw [ZMod.intCast_eq_intCast_iff,Nat.cast_pow] at hi
  refine ⟨i.val,i.val_lt,fun t=>?_⟩
  rw [←section_iff20 (B:=B) hp hq hc ha hu r t i.val]
  exact ⟨fun hj=>hj.trans hi.symm,fun hj=>hj.trans hi⟩

#print axioms section20
#print axioms section_iff20
#print axioms permutation20
#print axioms unique_class20
end OeisA245212
