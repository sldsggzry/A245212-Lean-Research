import A245212Supply19
import A245212R20Projection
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


theorem F_unit20 {p:ℕ} (hp:p.Prime) (e:ℕ) : ¬(p:ℤ)∣F (p^e) := by
  have h:=H_unit20 hp (by omega:0<e+1)
  rw [H,F_step hp,add_sub_cancel_right] at h
  exact h

theorem transfer20 {k m p e x d:ℕ} (h:Hit18 k m) (v:Split17 m p e x) (he:0<e)
    (hd:d≤e) :
    ((p:ℤ)^d∣(E18 k:ℤ)*L x ↔ (p:ℤ)^d∣C20 k p*S x) := by
  have ht : (p:ℤ)^d∣P (p^e)*(P x-S x):=by
    rw [P_pp v.pr]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hd) _) _
  refine ⟨fun hf=>residue20 h v he ht hf,?_⟩
  intro hu
  apply cancel_unit20 v.pr (F_unit20 v.pr e)
  have hw:=dvd_sub (dvd_mul_of_dvd_right ht ((E18 k:ℤ)+M18 k)) (dvd_mul_of_dvd_left hu (H (p^e)))
  rw [projection20 h v,←mul_assoc ((E18 k:ℤ)+M18 k),sub_sub_cancel] at hw
  rw [L,mul_right_comm]
  exact hw

#print axioms F_unit20
#print axioms transfer20
end OeisA245212
