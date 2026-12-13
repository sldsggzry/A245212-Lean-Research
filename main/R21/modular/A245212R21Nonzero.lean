import A245212Clocks20
import A245212R21Identity
import A245212R21Swap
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


theorem slope_pos21 {K N T U X Y:ℤ} (hK:0<K) (hN:0<N) (hX:0<X) (hY:0<Y)
    (ht:0≤K*(T-1)-N) (hu:0≤K*(U-1)-N) :
    0<(K*(U-1)-N)*Y+(K*(T-1)-N)*X+K+N := by
  linarith only [mul_nonneg ht hX.le,mul_nonneg hu hY.le,hK,hN]

theorem high_pos21 {K N R T U X Y:ℤ} (hK:0<K) (hN:0<N) (hX:0<X) (hY:0<Y)
    (hr:3*N≤2*K*R) (ht:R+1≤T) (hu:1≤U) (hs:U≤R→2*Y≤X) :
    0<(K*(U-1)-N)*Y+(K*(T-1)-N)*X+K+N := by
  have h1: N≤2*(K*(T-1)-N):=by
    linarith only [hr,mul_le_mul_of_nonneg_left ht hK.le]
  by_cases h2:U≤R
  · have h3:=mul_le_mul_of_nonneg_left (hs h2) hN.le
    have h4:=mul_le_mul_of_nonneg_right h1 hX.le
    have h5:=mul_nonneg (mul_nonneg hK.le (sub_nonneg.mpr hu)) hY.le
    linarith only [hK,hN,h3,h4,h5]
  have h3:R+1≤U:=by omega
  exact slope_pos21 hK hN hX hY (by omega) (by
    linarith only [hr,hN,mul_le_mul_of_nonneg_left h3 hK.le])

theorem Pair21.notzero {p q x e b:ℕ} (v:Pair21 p q x e b) : Z21 p q x e b≠0 := by
  intro hz
  have hp:=v.hp.two_le
  have hq:=v.q3
  have hl:=v.lt
  have he:=v.he
  have hb:=v.hb
  have hX : 0<(p:ℤ)^(e+1):=by positivity
  have hY : 0<(q:ℤ)^(b+1):=by positivity
  have ht:=T21.low v.hp he
  have hu:=T21.low v.hq hb
  have hh:=v.cancel
  rw [hz,mul_zero,zero_add] at hh
  apply (ne_of_gt _ : _≠(0:ℤ)) hh
  rcases v.exactQ hz with hd|hd|hd
  · have h1:=tau_prime_forces_ratio20 v.hq v.pos hd
    have h2 : N21 p q x < K21 p q x*((p:ℤ)-1) := by
      unfold N21 K21 R21
      linarith only [mul_lt_mul_of_pos_left h1 (show 0<(p:ℤ)*q*((p:ℤ)-1)
        by exact mul_pos (by positivity) (by omega))]
    exact slope_pos21 v.posK v.posN hX hY
      (sub_nonneg.mpr (h2.le.trans (mul_le_mul_of_nonneg_left (by omega) v.posK.le)))
      (sub_nonneg.mpr (h2.le.trans (mul_le_mul_of_nonneg_left (by omega) v.posK.le)))
  · apply high_pos21 v.posK v.posN hX hY v.capN _ (by omega)
    · intro hr
      have hr' : b+1≤p-1:=by
        rw [T21,R21,mul_comm ((p:ℤ)-1)] at hr
        have h3:=le_of_mul_le_mul_left hr (show 0<(q:ℤ)-1 by omega)
        omega
      exact_mod_cast high_shift21 hp hl (by omega) hd (by omega) hr'
    · have h1 : (q:ℤ)≤e+1:=by exact_mod_cast Nat.le_of_dvd (Nat.succ_pos e) hd
      rw [R21,T21];linarith only [mul_le_mul_of_nonneg_left h1 (show 0≤(p:ℤ)-1 by omega),
        (show 2≤(p:ℤ) by omega)]
  · rw [add_comm ((K21 p q x*(T21 q b-1)-N21 p q x)*(q:ℤ)^(b+1))]
    apply high_pos21 v.posK v.posN hY hX v.capN _ (by omega)
    · intro hr
      have hr' : e+1≤q-1:=by
        rw [T21,R21] at hr
        have h3:=le_of_mul_le_mul_left hr (show 0<(p:ℤ)-1 by omega)
        omega
      exact_mod_cast low_shift21 hp hl (by omega) hd hr'
    · have h1 : (p:ℤ)≤b+1:=by exact_mod_cast hl.le.trans (Nat.le_of_dvd (Nat.succ_pos b) hd)
      rw [R21,T21];linarith only [mul_le_mul_of_nonneg_left h1 (show 0≤(q:ℤ)-1 by omega),
        (show 2≤(q:ℤ) by omega)]

#print axioms slope_pos21
#print axioms high_pos21
#print axioms Pair21.notzero
end OeisA245212
