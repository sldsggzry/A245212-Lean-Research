import A245212Hybrid24
import A245212R25Tip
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


variable {p e x q b:ℕ}

theorem Tip25.cube (w:Tip25 p e x q b) (hb:2≤b) :
    p^(e+1)≤4*x ∧ q^(b+1)≤(4*x)^4 := by
  have hq:=Int.natCast_pos.mpr w.hq.pos
  have hY:0<Y25 p e:=pow_pos (Int.natCast_pos.mpr w.v.pr.pos) _
  have hs:=s5_pos w.v.xpos
  have hh:=w.upper
  have h1:(q:ℤ)^b≤S (p^e*x):=by
    rw [pow_succ,mul_comm] at hh
    exact le_of_mul_le_mul_left hh hq
  have h2:(q:ℤ)^2≤S (p^e*x):=
    (pow_le_pow_right₀ (show (1:ℤ)≤q by omega) hb).trans h1
  have h3:S (p^e*x)≤Y25 p e*S x:=by
    have hs':=s5_pos (show 0<p^e*x by have:=w.pos;omega)
    have h0:=w.v.bp
    have h4:=le_mul_of_one_le_left hs'.le (show 1≤b22 p by omega)
    rw [w.v.linear25.2] at h4
    linarith only [h4,hs]
  have h5:Y25 p e≤S x:=by
    apply le_of_mul_le_mul_left _ hY
    rw [←sq]
    exact (pow_le_pow_left₀ hY.le w.big.le 2).trans (h2.trans h3)
  have h6:=w.v.values.2.2.1.le
  have h7:=h5.trans h6
  have h8:=mul_le_mul h7 h6 hs.le (show 0≤4*(x:ℤ) by positivity)
  have h9:=h3.trans h8
  have h10:(q:ℤ)≤4*x*(4*x:ℤ):=by
    have h11:=(h2.trans h9)
    exact (show (q:ℤ)≤(q:ℤ)^2 by nlinarith only [hq]).trans h11
  have hu:(q:ℤ)^(b+1)≤(4*(x:ℤ))^4:=by
    exact hh.trans ((mul_le_mul h10 h9 (h1.trans' (by positivity)) (by positivity)).trans_eq (by ring))
  unfold Y25 at h7
  exact ⟨by exact_mod_cast h7,by exact_mod_cast hu⟩

#print axioms Tip25.cube
end OeisA245212
