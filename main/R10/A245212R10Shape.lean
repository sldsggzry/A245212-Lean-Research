import A245212R9All
import A245212R10Verify
import A245212R10Split
import A245212R10Dual
import A245212R10Monotone

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


theorem parity210 {p : ℕ} (ho : Odd p) : ∃ a, rf 2 p=4*a+2 := by
  obtain ⟨t,rfl⟩:=ho
  refine ⟨3*t^2+4*t+1,?_⟩
  norm_num [rf]
  ring

theorem parity_screen10 {x y z w : ℕ}
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (ow : Odd w)
    (hd : 8 ∣ rf 1 x * rf 2 y * rf 2 z * rf 1 w -
      rs 1 x * rs 2 y * rs 2 z * rs 1 w) : x%4=1 := by
  have hm : rs 1 x * rs 2 y * rs 2 z * rs 1 w ≤ rf 1 x * rf 2 y * rf 2 z * rf 1 w :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (rp_order 1 ox.pos).2.1 (rp_order 2 oy.pos).2.1)
      (rp_order 2 oz.pos).2.1) (rp_order 1 ow.pos).2.1
  obtain ⟨a,ha⟩:=parity210 oy
  obtain ⟨b,hb⟩:=parity210 oz
  by_contra hx
  have hd' : 8 ∣ rs 1 x * rs 2 y * rs 2 z * rs 1 w := by
    have hx4 : 4 ∣ rs 1 x := by rw [Nat.odd_iff] at ox; norm_num [rs]; omega
    have hw2 : 2 ∣ rs 1 w := by rw [Nat.odd_iff] at ow; norm_num [rs]; omega
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx4 _) _) hw2
  have hh' := dvd_add hd hd'
  rw [Nat.sub_add_cancel hm,ha,hb] at hh'
  have hv : ∃ q, rf 1 x*(4*a+2)*(4*b+2)*rf 1 w=8*q+4 := by
    refine ⟨(((2*x+1)*(2*a+1))*(2*b+1))*w+
      ((2*x+1)*(2*a+1))*b+(2*x+1)*a+x,?_⟩
    norm_num [rf]
    ring
  obtain ⟨q,hq⟩:=hv
  omega

theorem A10_eq (h x y : ℕ) :
    A10 h x y = tailGap7 h 2 4 (36*x) (rf 1 x) (rs 1 x) y := by
  unfold A10 G10 v10 w10 V10 W10 tailGap7 rGap rLeft rRight
  congr 1 <;> ring

theorem A10_mono {h x i y : ℕ} (hi : 0 < i) (hy : i≤y) : A10 h x i≤A10 h x y := by
  rw [A10_eq,A10_eq]
  exact Nat.le_of_mul_le_mul_right (le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 2))
    (scaled_gap7 hy h 2 4 (36*x) (rf 1 x) (rs 1 x))) (Nat.pow_pos hi)

structure Constraints10 (h x y z w : ℕ) : Prop where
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
  pair : Pair10 (A10 h x y) (B10 h x y) (D10 h x y) (E10 h x y) (F10 h x y) z w
  near : z≤hiT10 h x y
  zbound : 4*u10 x y<2^h → z≤4*h*u10 x y+1
  wbound : 4*(u10 x y*z^2)<2^h → w≤2*h*(u10 x y*z^2)+1
  finish : 2^h≤2*(u10 x y*z^2*w)
  lattice : period7 h ≤ 2*(u10 x y*z^2*w)

theorem pair_of_polynomial10 {A V W z w : ℕ} (ha : 0<A) (hv : 0<V)
    (hz : z.Prime) (hw : w.Prime) (oz : Odd z) (hzw : z<w)
    (he : A*z^2*w=(3*V+W)*z^2+(4*V+W)*z*w+(2*V+W)*(z+w)+(V+W)) :
    Pair10 A (3*V+W) (4*V+W) (2*V+W) (V+W) z w := by
  have hz3 : 3≤z := by have := hz.two_le;rw [Nat.odd_iff] at oz;omega
  have hbot : (4*V+W)*z+(2*V+W)<A*z^2 := by
    by_contra! hn
    have hh := Nat.mul_le_mul_right w hn
    linarith only [hh,he,hv,Nat.zero_le W,Nat.zero_le ((3*V+W)*z^2),Nat.zero_le ((2*V+W)*z)]
  refine ⟨ha,hz,hw,oz,hzw,Nat.sub_pos_of_lt hbot,?_,
    mixed_transform10 hz3 (by omega) he⟩
  unfold top10 bot10
  rw [Nat.sub_mul,he]
  have hp : (3*V+W)*z^2+(4*V+W)*z*w+(2*V+W)*(z+w)+(V+W) =
      (3*V+W)*z^2+(2*V+W)*z+(V+W)+((4*V+W)*z+(2*V+W))*w := by ring
  rw [hp,Nat.add_sub_cancel]
#print axioms parity210
#print axioms parity_screen10
#print axioms A10_eq
#print axioms A10_mono
#print axioms pair_of_polynomial10
end OeisA245212
