import A245212Clocks20
import A245212R21Nonzero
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


theorem algebraic_gap21 {X Y K N T U R z:ℤ}
    (hx:0<X) (hy:0<Y) (hk:0<K) (hn:0<N) (ht:1≤T) (hu:1≤U)
    (hc:3*N≤2*K*R) (hz:z≠0)
    (h:X*Y*z+(K*(U-1)-N)*Y+(K*(T-1)-N)*X+K+N=0) :
    min X Y≤K*(T+U+2*R+1) := by
  let W:=max X Y
  have h1:X≤W:=le_max_left _ _
  have h2:Y≤W:=le_max_right _ _
  have hw:0<W:=hx.trans_le h1
  have h3 : min X Y*W=X*Y:=by
    rcases le_total X Y with hh|hh
    · simp [W,min_eq_left hh,max_eq_right hh]
    · simp [W,min_eq_right hh,max_eq_left hh,mul_comm]
  have ha:=mul_le_mul_of_nonneg_left h1 hn.le
  have hb:=mul_le_mul_of_nonneg_left h2 hn.le
  have hn' : N≤K*R:=by linarith only [hn,hc]
  have hg:=mul_le_mul_of_nonneg_right hn' hw.le
  apply le_of_mul_le_mul_right _ hw
  rw [h3]
  have hxy:=mul_pos hx hy
  by_cases hl:0<z
  · have hs:=mul_le_mul_of_nonneg_left (show 1≤z by omega) hxy.le
    have h4:=mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr ht)) hx.le
    have h5:=mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hu)) hy.le
    have h6:=mul_nonneg (mul_nonneg hk.le (show 0≤T+U+1 by omega)) hw.le
    linarith only [h,hs,h4,h5,h6,ha,hb,hg,hk,hn]
  · have hs:=mul_le_mul_of_nonneg_left (show z≤-1 by omega) hxy.le
    have h4:=mul_le_mul_of_nonneg_left h1 (mul_nonneg hk.le (show 0≤T by omega))
    have h5:=mul_le_mul_of_nonneg_left h2 (mul_nonneg hk.le (show 0≤U by omega))
    have h6:=mul_le_mul_of_nonneg_left (show 1≤W by omega) (show 0≤K+N by omega)
    linarith only [h,hs,h4,h5,h6,hg,mul_pos hn hw,mul_pos hn hx,mul_pos hn hy,mul_pos hk hx,mul_pos hk hy]

theorem Pair21.lowerBlock {p q x e b:ℕ} (v:Pair21 p q x e b) :
    min ((p:ℤ)^e) ((q:ℤ)^b) ≤ ((p:ℤ)*q)^2*F x*((e:ℤ)+b+6) := by
  have hp : (2:ℤ)≤p:=by exact_mod_cast v.hp.two_le
  have hq : (2:ℤ)≤q:=by exact_mod_cast v.hq.two_le
  have hx:0<(p:ℤ)^(e+1):=by positivity
  have hy:0<(q:ℤ)^(b+1):=by positivity
  have ht:=T21.low v.hp v.he
  have hu:=T21.low v.hq v.hb
  have h:=algebraic_gap21 hx hy v.posK v.posN (show 1≤T21 p e by omega) (show 1≤T21 q b by omega)
    v.capN v.notzero v.cancel
  have h0 : min ((p:ℤ)^e) ((q:ℤ)^b) ≤ min ((p:ℤ)^(e+1)) ((q:ℤ)^(b+1)):=
    min_le_min (pow_le_pow_right₀ (by omega) (by omega)) (pow_le_pow_right₀ (by omega) (by omega))
  have hpq : (p:ℤ)≤p*(q:ℤ):=le_mul_of_one_le_right (by omega) (by omega)
  have hqp : (q:ℤ)≤p*(q:ℤ):=le_mul_of_one_le_left (by omega) (by omega)
  have hR : R21 p q ≤ (p:ℤ)*q:=by unfold R21;linarith only [hp,hq]
  have ht' : T21 p e≤(p:ℤ)*q*((e:ℤ)+1):=mul_le_mul_of_nonneg_right (show (p:ℤ)-1≤p*(q:ℤ) by omega) (by positivity)
  have hu' : T21 q b≤(p:ℤ)*q*((b:ℤ)+1):=mul_le_mul_of_nonneg_right (show (q:ℤ)-1≤p*(q:ℤ) by omega) (by positivity)
  have h4 : T21 p e+T21 q b+2*R21 p q+1 ≤ (p:ℤ)*q*((e:ℤ)+b+6):=by
    linarith only [ht',hu',hR,hpq,hp]
  have h5:=mul_le_mul_of_nonneg_left h4 v.posK.le
  exact ((h0.trans h).trans h5).trans_eq (by unfold K21;ring)

#print axioms algebraic_gap21
#print axioms Pair21.lowerBlock
end OeisA245212
