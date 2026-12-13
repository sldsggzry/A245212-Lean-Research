import A245212Clocks20
import A245212R21Pair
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


theorem nonzero_single21 {p y e:ℕ} (hp:p.Prime) (hy:1<y) (hc:p.Coprime y) (he:0<e)
    (ha:a (p^e*y)=(σ 1 (p^e*y):ℤ)) :
    (p:ℤ)^e≤|axisC20 p y| := by
  have hy0:0<y:=by omega
  have hne : axisC20 p y ≠ 0 := by
    intro hz
    have h : D (p^e*y)=0 := sub_eq_zero.mpr ha
    rw [prime_ray20 hp hy0 hc,hz,mul_zero,sub_zero] at h
    have hd := (mul_eq_zero.mp h).resolve_left (P_pp_pos hp e).ne'
    apply hy.ne'
    apply (two_solutions_only_dyadic20 (i:=0) (j:=1) hp hy0 hc (by decide) _ _).2
    all_goals apply sub_eq_zero.mp;change D _=0;rw [prime_ray20 hp hy0 hc,hz,hd];ring
  apply Int.le_of_dvd (abs_pos.mpr hne)
  have hh : (p:ℤ)^e∣axisC20 p y:=obstruction20 (show Split17 (p^e*y) p e y from ⟨hp,hy0,hc,rfl⟩) he ha
  rcases le_total 0 (axisC20 p y) with hn|hn
  · rwa [abs_of_nonneg hn]
  · rwa [abs_of_nonpos hn,dvd_neg]

theorem double_F21 {q:ℕ} (hq:q.Prime) (b:ℕ) : F (q^b)≤2*(q:ℤ)^b*((b:ℤ)+1) := by
  have h1:=H_coeff hq b
  rw [H] at h1
  have h2:=s5_pos (Nat.pow_pos hq.pos (n:=b))
  have h3:=P_pp_pos hq b
  have h4:=(show (2:ℤ)≤q by exact_mod_cast hq.two_le)
  have h5 : F (q^b)≤2*P (q^b):=by
    apply le_of_mul_le_mul_left _ (show 0<(q:ℤ)-1 by omega)
    linarith only [h1,h2,mul_le_mul_of_nonneg_right h4 h3.le]
  rw [P_pp hq,←mul_assoc] at h5;exact h5

theorem axis_limit21 {p q x e b:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hx:0<x) (hc:p.Coprime q) (hp':p.Coprime x) (hq':q.Coprime x) (h:Hit20 p q x e b) :
    (p:ℤ)^e ≤ 2*((p:ℤ)*q)*((e:ℤ)+b+2)*F x*q^b := by
  have hy:1<q^b*x:=(Nat.one_lt_pow h.hb.ne' hq.one_lt).trans_le (Nat.le_mul_of_pos_right _ hx)
  have h1:=nonzero_single21 hp hy ((hc.pow_right b).mul_right hp') h.he h.eq
  have hs:=s5_pos (show 0<q^b*x by omega)
  have hf:=fs5 (show 0<q^b*x by omega)
  have h2 : |axisC20 p (q^b*x)|≤(p:ℤ)*F (q^b*x):=by
    rw [axisC20,abs_le]
    have h3 : 1≤(p:ℤ):=by exact_mod_cast hp.one_le
    constructor
    · linarith only [hs,hf,mul_le_mul_of_nonneg_left hf (Int.natCast_nonneg p)]
    · linarith only [hs,hf,mul_le_mul_of_nonneg_right h3 (hs.le.trans hf),mul_le_mul_of_nonneg_right h3 hs.le]
  have h3:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (double_F21 hq b)
    (f5_pos hx).le) (Int.natCast_nonneg p)
  rw [←F_mul (hq'.pow_left _)] at h3
  have hu : (b:ℤ)+1≤q*((e:ℤ)+b+2):=by
    have hq1 : (1:ℤ)≤q:=by exact_mod_cast hq.one_le
    exact (show (b:ℤ)+1≤(e:ℤ)+b+2 by omega).trans (le_mul_of_one_le_left (by positivity) hq1)
  have hv:=mul_le_mul_of_nonneg_left hu
    (show 0≤2*(p:ℤ)*F x*q^b by have:=f5_pos hx;positivity)
  exact (h1.trans h2).trans (h3.trans (by linarith only [hv]))

#print axioms nonzero_single21
#print axioms double_F21
#print axioms axis_limit21
end OeisA245212
