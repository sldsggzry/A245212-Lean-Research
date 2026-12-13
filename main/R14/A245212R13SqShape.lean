import A245212R12All
import A245212R13SqPair

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

theorem ASq13_eq (h x y : ℕ) :
    ASq13 h x y = tailGap7 h 1 7 (36*x) (rf 1 x) (rs 1 x) y := by
  unfold ASq13 G10 vSq13 wSq13 V10 W10 tailGap7 rGap rLeft rRight
  congr 1 <;> ring

theorem ASq13_mono {h x i y : ℕ} (hi : 0 < i) (hy : i≤y) : ASq13 h x i≤ASq13 h x y := by
  rw [ASq13_eq,ASq13_eq]
  exact Nat.le_of_mul_le_mul_right (le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 1))
    (scaled_gap7 hy h 1 7 (36*x) (rf 1 x) (rs 1 x))) (Nat.pow_pos hi)

structure ConstraintsSq13 (h x y z w : ℕ) : Prop where
  xp : x.Prime
  yp : y.Prime
  ox : Odd x
  oy : Odd y
  xr : x%4=1
  yr : y%4=1
  xy : x<y
  yz : y<z
  nx : NearPrefix h 36 36 1 1 x 4
  cut : 0<g10 h x
  yl : lowYSq13 h x<y
  yu : y≤highY10 h x
  pair : PairSq13 (ASq13 h x y) (BSq13 h x y) (CSq13 h x y) (DSq13 h x y) (ESq13 h x y) (FSq13 h x y) z w
  near : z≤hiTSq13 h x y
  zbound : 4*uSq13 x y<2^h → z≤4*h*uSq13 x y+1
  wbound : 4*(uSq13 x y*z^2)<2^h → w≤2*h*(uSq13 x y*z^2)+1
  finish : 2^h≤2*(uSq13 x y*z^2*w^2)
  lattice : period7 h ≤ 2*(uSq13 x y*z^2*w^2)


theorem small_commonSq13 {A v w t r d : ℕ}
    (p : PairSq13 A (6*v+w) (3*v+w) (4*v+w) (2*v+w) (v+w) r t)
    (hd : 0<d) (ht : d<r) (hv : d ∣ v) (hw : d ∣ w) : d ∣ A := by
  have h (i : ℕ) : d ∣ i*v+w := dvd_add (dvd_mul_of_dvd_right hv i) hw
  have ht' (a b c : ℕ) : d ∣ top10 (a*v+w) (b*v+w) (c*v+w) r :=
    dvd_add (dvd_add (dvd_mul_of_dvd_left (h _) _) (dvd_mul_of_dvd_left (h _) _)) (h _)
  have he : d ∣ A*r^2*t^2 := by
    rw [p.poly]
    have hf := ht' 3 2 1
    rw [one_mul] at hf
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left
      (dvd_add (dvd_mul_of_dvd_left (h 6) _) (h 3)) _)
      (dvd_mul_of_dvd_left (ht' 6 4 2) _)) hf
  have ct := (p.ht.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (ht.trans p.rt))).symm
  have cr := (p.hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd ht)).symm
  exact (cr.pow_right 2).dvd_of_dvd_mul_right ((ct.pow_right 2).dvd_of_dvd_mul_right he)

theorem two_unblockedSq13 {h x y z w : ℕ} (p : ConstraintsSq13 h x y z w) :
    blocked11 (ASq13 h x y) (vSq13 h x y) (wSq13 h x y) y=false := by
  apply unblock11
  intro d hd hle hv hw
  exact small_commonSq13 p.pair hd (hle.trans_lt p.yz) hv hw

theorem one_unblockedSq13 {h x y z w : ℕ} (p : ConstraintsSq13 h x y z w) :
    blocked11 (G10 h x) (V10 h x) (W10 h x) (lowYSq13 h x)=false := by
  apply unblock11
  intro d hd hle hv hw
  have hy := hle.trans_lt p.yl
  have hv' : d ∣ vSq13 h x y := dvd_mul_of_dvd_left hv _
  have hw' : d ∣ wSq13 h x y := dvd_mul_of_dvd_left hw _
  have ha := small_commonSq13 p.pair hd (hy.trans p.yz) hv' hw'
  have hb := dvd_add ha (dvd_add (dvd_mul_of_dvd_right hv' 9) hw')
  have hp := p.pair.ha
  unfold ASq13 at hb hp
  rw [Nat.sub_add_cancel (Nat.lt_of_sub_pos hp).le] at hb
  exact (p.yp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hy)).symm.dvd_of_dvd_mul_right hb

#print axioms ASq13_eq
#print axioms ASq13_mono
#print axioms small_commonSq13
#print axioms two_unblockedSq13
#print axioms one_unblockedSq13
end OeisA245212
