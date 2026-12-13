import A245212Supply19
import A245212R20Weight
import A245212R20Rise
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


theorem weight_down20 {p q b c d:ℕ} (hp:p.Prime) (hq:q.Prime) (hc:p.Coprime q)
    {A B:ℤ} (ha:¬(p:ℤ)∣A) (hu:¬(p:ℤ)∣(q:ℤ)-1)
    (hx:(q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)])
    (hw:W20 A B q b ≡ W20 A B q c [ZMOD (p:ℤ)^d]) : b ≡ c [MOD p^d] := by
  induction d with
  | zero => rw [pow_zero];exact Nat.modEq_one
  | succ d ih =>
    have h0:=Int.modEq_iff_dvd.mpr ((pow_dvd_pow (p:ℤ) (Nat.le_succ d)).trans
      (Int.modEq_iff_dvd.mp hw))
    have h1:=ih h0
    rcases le_total b c with h2|h2
    · exact weight_step20 hp hq hc ha hu (raise20 hp hc h2 hx h1) hw
    · exact (weight_step20 hp hq hc ha hu (raise20 hp hc h2 hx.symm h1.symm) hw.symm).symm

theorem weight_up20 {p q b c d:ℕ} (hp:p.Prime) (hq:q.Prime) (hc:p.Coprime q)
    {A B:ℤ} (hu:¬(p:ℤ)∣(q:ℤ)-1) (hx:(q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)])
    (he:b ≡ c [MOD p^d]) : W20 A B q b ≡ W20 A B q c [ZMOD (p:ℤ)^d] := by
  have hq' : (q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)^(d+1)] := by
    rcases le_total b c with h|h
    · exact raise20 hp hc h hx he
    · exact (raise20 hp hc h hx.symm he.symm).symm
  have h1:=(pow_dvd_pow (p:ℤ) (Nat.le_succ d)).trans (Int.modEq_iff_dvd.mp hq')
  have h2:=Nat.modEq_iff_dvd.mp he;rw [Nat.cast_pow] at h2
  rw [Int.modEq_iff_dvd]
  apply cancel_unit20 hp hu
  apply cancel_unit20 hp hu
  rw [mul_assoc _ ((q:ℤ)-1),←pow_two,weight_diff20 hq]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _) _)

theorem weight_iff20 {p q b c d:ℕ} (hp:p.Prime) (hq:q.Prime) (hc:p.Coprime q)
    {A B:ℤ} (ha:¬(p:ℤ)∣A) (hu:¬(p:ℤ)∣(q:ℤ)-1)
    (hx:(q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)]) :
    W20 A B q b ≡ W20 A B q c [ZMOD (p:ℤ)^d] ↔ b ≡ c [MOD p^d] :=
  ⟨weight_down20 hp hq hc ha hu hx,weight_up20 hp hq hc hu hx⟩

#print axioms weight_down20
#print axioms weight_up20
#print axioms weight_iff20
end OeisA245212
