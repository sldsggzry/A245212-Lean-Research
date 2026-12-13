import A245212Clocks20
import A245212R21Gap
import A245212R21Solo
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


theorem Pair21.upperBlock {p q x e b:ℕ} (v:Pair21 p q x e b) :
    max ((p:ℤ)^e) ((q:ℤ)^b) ≤ 2*((p:ℤ)*q)^3*F x^2*((e:ℤ)+b+6)^2 := by
  have hp : (2:ℤ)≤p:=by exact_mod_cast v.hp.two_le
  have hq : (2:ℤ)≤q:=by exact_mod_cast v.hq.two_le
  have hx:=f5_pos v.pos
  have hp' :=axis_limit21 v.hp v.hq v.pos v.pq v.px v.qx v.toHit20
  have hq' :=axis_limit21 v.hq v.hp v.pos v.pq.symm v.qx v.px v.toHit20.flip
  have hu : max ((p:ℤ)^e) ((q:ℤ)^b) ≤
      (2*((p:ℤ)*q)*((e:ℤ)+b+2)*F x)*min ((p:ℤ)^e) ((q:ℤ)^b) := by
    rcases le_total ((p:ℤ)^e) ((q:ℤ)^b) with h|h
    · rw [max_eq_right h,min_eq_left h]
      linarith only [hq']
    · rw [max_eq_left h,min_eq_right h]
      exact hp'
  have hu':=hu.trans (mul_le_mul_of_nonneg_left v.lowerBlock (by positivity))
  exact hu'.trans (by linarith only [show 0<((p:ℤ)*q)^3*F x^2*((e:ℤ)+b+6) by positivity])

theorem Pair21.height {p q x e b:ℕ} (v:Pair21 p q x e b) :
    max ((p:ℤ)^e) ((q:ℤ)^b) ≤ 16384*((p:ℤ)*q)^6 * F x^4 := by
  have hp : (2:ℤ)≤p:=by exact_mod_cast v.hp.two_le
  have hq : (2:ℤ)≤q:=by exact_mod_cast v.hq.two_le
  have hx:=f5_pos v.pos
  let H:=max ((p:ℤ)^e) ((q:ℤ)^b)
  let r:=max e b
  have h0 : 0<H:=(show 0<(p:ℤ)^e by positivity).trans_le (le_max_left _ _)
  have h1 : (2:ℤ)^r≤H:=by
    unfold H r
    rcases le_total e b with h|h
    · rw [max_eq_right h]
      exact (pow_le_pow_left₀ (by norm_num) hq _).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (pow_le_pow_left₀ (by norm_num) hp _).trans (le_max_left _ _)
  have h2 : ((r:ℤ)+3)^4≤256*(2:ℤ)^r:=by exact_mod_cast power_growth21 r
  have h3 : ((e:ℤ)+b+6)^4≤4096*H:=by
    have ha:=pow_le_pow_left₀ (show 0≤(e:ℤ)+b+6 by positivity)
      (show (e:ℤ)+b+6≤2*((r:ℤ)+3) by unfold r;omega) 4
    linarith only [ha,h2,h1]
  have h4:=pow_le_pow_left₀ h0.le v.upperBlock 2
  have h5:=mul_le_mul_of_nonneg_left h3 (show 0≤((p:ℤ)*q)^6*F x^4 by positivity)
  apply le_of_mul_le_mul_right _ h0
  change H*H≤16384*((p:ℤ)*q)^6*F x^4*H
  linarith only [h4,h5]

/-- No assumptions on coprimality to F(x), primes minus one, or supports.
The cofactor x may itself contain arbitrarily many primes. -/
theorem two_prime_height21 {p q x e b:ℕ} (hp:p.Prime) (hq:q.Prime) (hl:p<q)
    (hx:0<x) (hc:(p*q).Coprime x) (he:0<e) (hb:0<b)
    (ha:a (p^e*(q^b*x))=(σ 1 (p^e*(q^b*x)):ℤ)) :
    max ((p:ℤ)^e) ((q:ℤ)^b) ≤ 16384*((p:ℤ)*q)^6 * F x^4 :=
  (show Pair21 p q x e b from ⟨⟨he,hb,ha⟩,hp,hq,hl,hx,hc⟩).height

#print axioms Pair21.upperBlock
#print axioms Pair21.height
#print axioms two_prime_height21
end OeisA245212
