import A245212R12All
import A245212R13Verify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

structure Constraints13 (h x y z w : ℕ) : Prop where
  xp : x.Prime
  yp : y.Prime
  ox : Odd x
  oy : Odd y
  yr : y%4=1
  xy : x<y
  yz : y<z
  nx : NearPrefix h 36 36 1 1 x 4
  cut : 0<g11 h x
  yl : lowY11 h x<y
  yu : y≤highY11 h x
  pair : Pair12 (A11 h x y) (B11 h x y) (D11 h x y) (E11 h x y) (F11 h x y) z w
  near : z≤hiT11 h x y
  zbound : 4*u11 x y<2^h → z≤4*h*u11 x y+1
  wbound : 4*(u11 x y*z)<2^h → w≤2*h*(u11 x y*z)+1
  finish : 2^h≤2*(u11 x y*z*w^2)
  lattice : period7 h ≤ 2*(u11 x y*z*w^2)

theorem two_unblocked13 {h x y z w : ℕ} (p : Constraints13 h x y z w) :
    blocked11 (A11 h x y) (v11 h x y) (w11 h x y) y=false := by
  apply unblock11
  intro d hd hle hv hw
  exact small_common12 p.pair hd (hle.trans_lt p.yz) hv hw

theorem one_unblocked13 {h x y z w : ℕ} (p : Constraints13 h x y z w) :
    blocked11 (G11 h x) (V11 h x) (W11 h x) (lowY11 h x)=false := by
  apply unblock11
  intro d hd hle hv hw
  have hy := hle.trans_lt p.yl
  have hv' : d ∣ v11 h x y := dvd_mul_of_dvd_left hv _
  have hw' : d ∣ w11 h x y := dvd_mul_of_dvd_left hw _
  have ha := small_common12 p.pair hd (hy.trans p.yz) hv' hw'
  have hb := dvd_add ha (dvd_add (dvd_mul_of_dvd_right hv' 6) hw')
  have hp := p.pair.ha
  unfold A11 at hb hp
  rw [Nat.sub_add_cancel (Nat.lt_of_sub_pos hp).le] at hb
  exact (p.yp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hy)).symm.dvd_of_dvd_mul_right hb

#print axioms two_unblocked13
#print axioms one_unblocked13
end OeisA245212
