import A245212R11All
import A245212R12Pair

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

structure Constraints12 (h x y z w : ℕ) : Prop where
  xp : x.Prime
  yp : y.Prime
  ox : Odd x
  oy : Odd y
  xr : x%4=1
  xy : x<y
  yz : y<z
  nx : NearPrefix h 36 36 1 1 x 4
  cut : 0<g10 h x
  yl : lowY10 h x<y
  yu : y≤highY10 h x
  pair : Pair12 (A10 h x y) (B10 h x y) (D10 h x y) (E10 h x y) (F10 h x y) z w
  near : z≤hiT10 h x y
  zbound : 4*u10 x y<2^h → z≤4*h*u10 x y+1
  wbound : 4*(u10 x y*z)<2^h → w≤2*h*(u10 x y*z)+1
  finish : 2^h≤2*(u10 x y*z*w^2)
  lattice : period7 h ≤ 2*(u10 x y*z*w^2)

/-- A common divisor smaller than both remaining primes must already
divide the leading coefficient; this works for composite divisors too. -/
theorem small_common12 {A v w t r d : ℕ}
    (p : Pair12 A (3*v+w) (4*v+w) (2*v+w) (v+w) r t)
    (hd : 0<d) (ht : d<r) (hv : d ∣ v) (hw : d ∣ w) : d ∣ A := by
  have hb : d ∣ 3*v+w := dvd_add (dvd_mul_of_dvd_right hv 3) hw
  have hc : d ∣ 4*v+w := dvd_add (dvd_mul_of_dvd_right hv 4) hw
  have he : d ∣ A*t^2*r := by
    rw [p.symm]
    exact dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left hc _)
  have ct := (p.ht.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (ht.trans p.rt))).symm
  have cr := (p.hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd ht)).symm
  exact (ct.pow_right 2).dvd_of_dvd_mul_right (cr.dvd_of_dvd_mul_right he)

theorem two_unblocked12 {h x y z w : ℕ} (p : Constraints12 h x y z w) :
    blocked11 (A10 h x y) (v10 h x y) (w10 h x y) y=false := by
  apply unblock11
  intro d hd hle hv hw
  exact small_common12 p.pair hd (hle.trans_lt p.yz) hv hw

theorem one_unblocked12 {h x y z w : ℕ} (p : Constraints12 h x y z w) :
    blocked11 (G10 h x) (V10 h x) (W10 h x) (lowY10 h x)=false := by
  apply unblock11
  intro d hd hle hv hw
  have hy := hle.trans_lt p.yl
  have hv' : d ∣ v10 h x y := dvd_mul_of_dvd_left hv _
  have hw' : d ∣ w10 h x y := dvd_mul_of_dvd_left hw _
  have ha := small_common12 p.pair hd (hy.trans p.yz) hv' hw'
  have hb := dvd_add ha (dvd_add (dvd_mul_of_dvd_right hv' 6) hw')
  have hp := p.pair.ha
  unfold A10 at hb hp
  rw [Nat.sub_add_cancel (Nat.lt_of_sub_pos hp).le] at hb
  exact (p.yp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hy)).symm.pow_right 2 |>.dvd_of_dvd_mul_right hb

#print axioms small_common12
#print axioms two_unblocked12
#print axioms one_unblocked12
end OeisA245212
