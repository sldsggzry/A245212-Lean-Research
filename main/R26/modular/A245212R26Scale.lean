import A245212Tips25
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


theorem scale26 {R A s u v J D p y t w f:ℤ}
    (hr:0<R) (ha:0<A) (hs:0<s) (hu:0<u) (hv0:0≤v) (hv:v≤u)
    (hp:3≤p) (hy:y=p-1) (ht:2≤t) (hw:1≤w)
    (hJ:0<J*R-u) (hD:0<D*R-p*u)
    (hU:2*p*(J*R-u)≤3*A*R)
    (hW:t*w*(D*R-p*u)≤s*R)
    (hE:t*y*w*(D*R-p*u)=y*(s*R-v)-t*(f*R+u)) :
    R≤18*A^2*s*u := by
  have h1:1≤J:=by
    have h2:=pos_of_mul_pos_left (show 0<J*R by omega) hr.le
    omega
  have h3:1≤D:=by
    have h4:=pos_of_mul_pos_left (show 0<D*R from (mul_pos (by omega) hu).trans
      (sub_pos.mp hD)) hr.le
    omega
  have h5:A≤A^2:=by nlinarith only [ha]
  have h6:A≤A^2*s:=h5.trans (le_mul_of_one_le_right (sq_nonneg _) (by omega))
  have h7:u≤A*u:=le_mul_of_one_le_left hu.le (by omega)
  have h8:=mul_le_mul_of_nonneg_right h6 hu.le
  by_cases hh:R≤2*u
  · linarith only [hh,h7,h8,hu]
  have hpA:p≤3*A:=by
    apply le_of_mul_le_mul_right _ hr
    have hh':=le_mul_of_one_le_left hr.le h1
    have h₀:=mul_le_mul_of_nonneg_left (show R≤2*(J*R-u) by omega) (by omega:0≤p)
    linarith only [hU,h₀]
  by_cases hh':R≤2*p*u
  · linarith only [hh',mul_le_mul_of_nonneg_right hpA hu.le,h8,h7,hu]
  have ht0:0<t:=by omega
  have hy0:0<y:=by omega
  have hp0:0<p:=by omega
  have hw0:0<w:=by omega
  have htw:t*w≤2*s:=by
    apply le_of_mul_le_mul_right _ hr
    have hd:=le_mul_of_one_le_left hr.le h3
    have h₀:=mul_le_mul_of_nonneg_left (show R≤2*(D*R-p*u) by linarith only [hd,hh'])
      (mul_pos ht0 hw0).le
    linarith only [hW,h₀]
  let M:=t*y*w*D-y*s+t*f
  have hm:M*R=t*y*w*p*u-y*v-t*u:=by
    unfold M;linarith only [hE]
  have hm0:0<M:=by
    apply pos_of_mul_pos_left _ hr.le
    rw [hm]
    have h10:t+y<t*y*w*p:=by
      have h11:t≤t*y:=le_mul_of_one_le_right ht0.le (by omega)
      have h12:y≤t*y:=le_mul_of_one_le_left hy0.le (by omega)
      have h13:t*y≤t*y*w:=le_mul_of_one_le_right (by positivity) hw
      linarith only [h11,h12,h13,mul_le_mul_of_nonneg_left hp
        (show 0≤t*y*w by positivity),ht0]
    linarith only [mul_lt_mul_of_pos_right h10 hu,mul_le_mul_of_nonneg_left hv hy0.le]
  have hupper:t*w*(y*p)≤2*s*((3*A)^2):=by
    rw [sq]
    exact mul_le_mul htw (mul_le_mul (by omega) hpA hp0.le (by positivity))
      (by positivity) (by positivity)
  have hv':0≤y*v+t*u:=by
    positivity
  linarith only [le_mul_of_one_le_left hr.le (show 1≤M by omega),hm,hv',
    mul_le_mul_of_nonneg_right hupper hu.le]

#print axioms scale26
end OeisA245212
