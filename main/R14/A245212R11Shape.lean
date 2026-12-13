import A245212R10All
import A245212R11Verify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

theorem A11_eq (h x y : ℕ) :
    A11 h x y = tailGap7 h 1 4 (36*x^2) (rf 2 x) (rs 2 x) y := by
  unfold A11 G11 v11 w11 V11 W11 tailGap7 rGap rLeft rRight
  congr 1 <;> ring

theorem A11_mono {h x i y : ℕ} (hi : 0 < i) (hy : i≤y) : A11 h x i≤A11 h x y := by
  rw [A11_eq,A11_eq]
  exact Nat.le_of_mul_le_mul_right (le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 1))
    (scaled_gap7 hy h 1 4 (36*x^2) (rf 2 x) (rs 2 x))) (Nat.pow_pos hi)

structure Constraints11 (h x y z w : ℕ) : Prop where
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
  pair : Pair10 (A11 h x y) (B11 h x y) (D11 h x y) (E11 h x y) (F11 h x y) z w
  near : z≤hiT11 h x y
  zbound : 4*u11 x y<2^h → z≤4*h*u11 x y+1
  wbound : 4*(u11 x y*z^2)<2^h → w≤2*h*(u11 x y*z^2)+1
  finish : 2^h≤2*(u11 x y*z^2*w)
  lattice : period7 h ≤ 2*(u11 x y*z^2*w)

#print axioms A11_eq
#print axioms A11_mono
end OeisA245212
