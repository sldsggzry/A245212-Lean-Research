import A245212Denominator18
import A245212R19Nine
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

set_option maxHeartbeats 300000
theorem Part17.remove19 {m x y t : ℕ} (h : Part17 m y)
    (hy : 0<y) (hc : y.Coprime x) (he : m=x*t) : Part17 t y := by
  have hd : y∣t:=hc.dvd_of_dvd_mul_left (he ▸ h.dvd)
  obtain ⟨a,ha⟩:=hd
  obtain ⟨u,hu,hmu⟩:=h
  have hh : u=x*a:=by
    apply Nat.mul_left_cancel hy
    rw [←hmu,he,ha];ring
  rw [hh] at hu
  exact ⟨a,hu.of_dvd_right (dvd_mul_left _ _),ha⟩

theorem Six19.no7high {m : ℕ} (h : Six19 m) (h7 : ¬Part17 m (7^1))
    {e : ℕ} (he : 3≤e) (hx : Part17 m (7^e)) : False := by
  have h19:=(h.force19 h7).pd (by decide)
  have h37:=(h.force37 h7).pd (by decide)
  obtain ⟨x,hc,hm⟩:=hx
  have hp : Nat.Prime 19:=by decide
  have hp' : Nat.Prime 37:=by decide
  have h0:=h.toHit18.pos
  have hx : Split17 m 7 e x:=by
    refine ⟨ep7, Nat.pos_of_ne_zero (by intro he';rw [he',mul_zero] at hm;omega),
      hc.of_dvd_left (dvd_pow_self _ (by omega)),hm⟩
  obtain ⟨b,t,hy⟩:=split17 hx.pos hp
  have hb:=hy.powpos (hx.from_prime hp (by decide) h19)
  have ht:=hy.from_prime hp' (by decide) (hx.from_prime hp' (by decide) h37)
  have hu:=mul_le_mul (i17_mono hp hb) (pmin17 hy.pos hp' ht)
    (i17_pos (Nat.pow_pos hp'.pos)).le (i17_pos (Nat.pow_pos hp.pos)).le
  rw [←hy.i] at hu
  have hi:=mul_le_mul (i17_mono ep7 he) hu
    (mul_nonneg (i17_pos (Nat.pow_pos hp.pos)).le (i17_pos (Nat.pow_pos hp'.pos)).le)
    (i17_pos (Nat.pow_pos ep7.pos)).le
  rw [←hx.i,h.ival,i17_pp,i17_pp,i17_pp,ep7_3.1,pponeS17 hp,pponeS17 hp'] at hi
  norm_num at hi


#print axioms Part17.remove19
#print axioms Six19.no7high
end OeisA245212
