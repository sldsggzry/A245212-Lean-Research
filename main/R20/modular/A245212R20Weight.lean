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


def W20 (A B:ℤ) (q b:ℕ) : ℤ := A*F (q^b)+B*S (q^b)

theorem coefficient20 {q:ℕ} (hq:q.Prime) (A B:ℤ) (b:ℕ) :
    ((q:ℤ)-1)^2*W20 A B q b =
    (A*((q:ℤ)-1)*(b+1:ℤ)+B*((q:ℤ)-1)-A)*(q:ℤ)^(b+1) - (B*((q:ℤ)-1)-A) := by
  have h1:=H_coeff hq b
  rw [H,P_pp hq] at h1
  have h2:=S_geom hq b
  rw [W20,pow_succ (q:ℤ) b]
  rw [pow_succ] at h2
  linarith only [congrArg (fun z:ℤ=>((q:ℤ)-1)*A*z) h1,congrArg (fun z:ℤ=>(B*((q:ℤ)-1)-A)*z) h2]

theorem weight_diff20 {q:ℕ} (hq:q.Prime) (A B:ℤ) (b c:ℕ) :
    (W20 A B q c-W20 A B q b)*((q:ℤ)-1)^2 =
    (A*((q:ℤ)-1)*(c+1:ℤ)+B*((q:ℤ)-1)-A)*((q:ℤ)^c-q^b)*q+
    (((c:ℤ)-b)*A*((q:ℤ)-1))*(q:ℤ)^(b+1) := by
  rw [mul_comm, mul_sub,coefficient20 hq,coefficient20 hq,pow_succ (q:ℤ) c,pow_succ (q:ℤ) b]
  ring

theorem weight_step20 {p q b c d:ℕ} (hp:p.Prime) (hq:q.Prime) (hc:p.Coprime q)
    {A B:ℤ} (ha:¬(p:ℤ)∣A) (hu:¬(p:ℤ)∣(q:ℤ)-1)
    (hx:(q:ℤ)^b ≡ (q:ℤ)^c [ZMOD (p:ℤ)^d])
    (hw:W20 A B q b ≡ W20 A B q c [ZMOD (p:ℤ)^d]) : b ≡ c [MOD p^d] := by
  have hh:=dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp hw) (((q:ℤ)-1)^2)
  rw [weight_diff20 hq] at hh
  have h1:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hx)
    (A*((q:ℤ)-1)*(c+1:ℤ)+B*((q:ℤ)-1)-A)) (q:ℤ)
  have h2:=dvd_sub hh h1
  rw [add_sub_cancel_left,←Nat.cast_pow q (b+1),←Nat.cast_pow p d] at h2
  have h3:=stripN19 ((hc.pow_right (b+1)).pow_left d) h2
  rw [Nat.cast_pow] at h3
  rw [Nat.modEq_iff_dvd,Nat.cast_pow]
  exact cancel_unit20 hp ha (cancel_unit20 hp hu h3)

#print axioms coefficient20
#print axioms weight_diff20
#print axioms weight_step20
end OeisA245212
