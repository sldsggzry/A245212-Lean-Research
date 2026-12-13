import A245212Clocks20
import A245212R21Local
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


theorem local_rest21 {x:ℕ} (hx:0<x) (h2:¬2∣x) (h3:¬3∣x) : F x^2≤(x:ℤ)^3 := by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [F,P]
  | prime_pow p e hp he =>
    have h0:=hp.two_le
    have h1:p≠2:=by rintro rfl;exact h2 (dvd_pow_self _ he.ne')
    have h4:p≠3:=by rintro rfl;exact h3 (dvd_pow_self _ he.ne')
    have h5:p≠4:=by rintro rfl;exact (show ¬Nat.Prime 4 by decide) hp
    rw [Nat.cast_pow,←pow_mul,Nat.mul_comm e]
    exact local_five21 hp (by omega)
  | coprime x y hx hy hc ix iy =>
    rw [F_mul hc,Nat.cast_mul,mul_pow,mul_pow]
    have hv:=ix (by omega) (fun h=>h2 (dvd_mul_of_dvd_left h _))
      (fun h=>h3 (dvd_mul_of_dvd_left h _))
    have hw:=iy (by omega) (fun h=>h2 (dvd_mul_of_dvd_right h _))
      (fun h=>h3 (dvd_mul_of_dvd_right h _))
    exact mul_le_mul hv hw (sq_nonneg _) (by positivity)

/-- Sharp global constant, with equality attained by x = 24. -/
theorem sharp21 {x:ℕ} (hx:0<x) : 13824*F x^2 ≤ 117649*(x:ℤ)^3 := by
  obtain ⟨e,y,v⟩:=split17 hx Nat.prime_two
  obtain ⟨b,z,w⟩:=split17 v.pos ep3
  have hr:=local_rest21 w.pos (fun h=>v.clear (h.trans w.right.dvd)) w.clear
  have h1:=mul_le_mul (local_two21 e) (local_three21 b) (by positivity) (by positivity)
  have h2:=mul_le_mul h1 hr (sq_nonneg _) (by positivity)
  rw [v.f,w.f,v.eq,w.eq]
  push_cast
  rw [Nat.mul_comm 3 e,Nat.mul_comm 3 b,pow_mul (2:ℤ),pow_mul (3:ℤ)] at h2
  linarith only [h2]

theorem sharp_attained21 : 13824*F 24^2 = 117649*(24:ℤ)^3 := by
  rw [show (24:ℕ)=2^3*3^1 by decide,F_mul (by decide:Nat.Coprime (2^3) (3^1)),F_two,ep3_1.2]
  norm_num

theorem global21 {x:ℕ} (hx:0<x) : F x^2≤9*(x:ℤ)^3 := by
  linarith only [sharp21 hx,show 0≤(x:ℤ)^3 by positivity]

#print axioms local_rest21
#print axioms sharp21
#print axioms sharp_attained21
#print axioms global21
end OeisA245212
