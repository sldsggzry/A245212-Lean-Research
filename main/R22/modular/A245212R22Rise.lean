import A245212Box21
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


def slope22 (s : Finset ℕ) (w : ℕ → ℤ) := ∑ i ∈ s, ∏ t ∈ s.erase i, w t

theorem slope_insert22 {s : Finset ℕ} {i:ℕ} (hi:i∉s) (w:ℕ→ℤ) :
    slope22 (insert i s) w = ∏ t ∈ s,w t + w i * slope22 s w := by
  unfold slope22
  rw [sum_insert hi,erase_insert hi,mul_sum]
  congr 1
  refine sum_congr rfl (fun t ht=>?_)
  have he:i≠t:=by intro h;subst t;exact hi ht
  rw [erase_insert_of_ne he,prod_insert (by simpa [he] using hi)]

theorem tangent22 {s:Finset ℕ} {w:ℕ→ℤ} (hw:∀ t∈s,0≤w t) :
    ∏ t∈s,w t + slope22 s w ≤ ∏ t∈s,(w t + 1) ∧
    ∏ t∈s,(w t + 1) ≤ ∏ t∈s,w t + slope22 s (fun t=>w t+1) := by
  induction s using Finset.induction_on with
  | empty => simp [slope22]
  | @insert i s hi ih =>
    have ha:=hw i (mem_insert_self _ _)
    have hb:∀ t∈s,0≤w t:=fun t ht=>hw t (mem_insert_of_mem ht)
    obtain ⟨hl,hu⟩:=ih hb
    have hp:∏ t∈s,w t ≤ ∏ t∈s,(w t+1):=prod_le_prod hb (fun t _=>by omega)
    have hz:0≤slope22 s (fun t=>w t+1):=by
      exact sum_nonneg (fun _ _=>prod_nonneg fun t ht=>by have:=hb t (mem_of_mem_erase ht);omega)
    rw [prod_insert hi,prod_insert hi,slope_insert22 hi,slope_insert22 hi]
    constructor
    · linarith only [hp,mul_le_mul_of_nonneg_left hl ha]
    · linarith only [hz,mul_le_mul_of_nonneg_left hu ha]

theorem scale_slope22 {s:Finset ℕ} {w:ℕ→ℤ} {M:ℤ} (hw:∀ t∈s,0≤w t)
    (hm:∀ t∈s,M≤w t) :
    M*slope22 s w≤(s.card:ℤ)*∏ t∈s,w t := by
  unfold slope22
  rw [mul_sum]
  calc
    _ ≤ ∑ _∈s, ∏ t∈s,w t :=by
      refine sum_le_sum fun i hi=>?_
      conv_rhs => rw [←mul_prod_erase s w hi]
      exact mul_le_mul_of_nonneg_right (hm i hi)
        (prod_nonneg (fun t ht=>hw t (mem_of_mem_erase ht)))
    _ = _ := by rw [sum_const,nsmul_eq_mul]

#print axioms slope_insert22
#print axioms tangent22
#print axioms scale_slope22
end OeisA245212
