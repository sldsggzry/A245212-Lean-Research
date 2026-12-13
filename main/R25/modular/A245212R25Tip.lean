import A245212Hybrid24
import A245212R25Linear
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


/-- Here b+1 is the exponent of the remaining prime q. -/
structure Tip25 (p e x q b:ℕ) : Prop where
  v:Resonance23 p (e+1) (b+2) x
  hq:q.Prime
  cop:(p^e*x).Coprime (q^(b+1))
  eq:a (p^e*x*q^(b+1))=(σ 1 (p^e*x*q^(b+1)):ℤ)

variable {p e x q b:ℕ}

theorem Tip25.pos (w:Tip25 p e x q b) : 1<p^e*x :=
  w.v.low.2.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos w.v.pr.pos))

theorem Tip25.tail (w:Tip25 p e x q b) :
    (q:ℤ)^(b+1)*E25 p e x (b+2)=F (p^e*x)*F (q^b)+S (p^e*x)*S (q^b) := by
  have h:=gap_eq23 (show 0<p^e*x by have:=w.pos;omega) (Nat.pow_pos w.hq.pos)
    w.cop w.eq (show (q^(b+1)).divisors.card=b+2 by
      rw [←ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow w.hq])
  rw [Nat.cast_pow,F_step w.hq,S_step w.hq,add_sub_cancel_right,add_sub_cancel_right] at h
  exact h

theorem Tip25.first (w:Tip25 p e x q b) :
    F (p^e*x)+S (p^e*x)≤q*E25 p e x (b+2) := by
  have h:=w.tail
  rw [pow_succ, mul_assoc] at h
  have hx:0<p^e*x:=by have:=w.pos;omega
  have h0:=Nat.pow_pos w.hq.pos (n:=b)
  have hq:=(sigma_base6 h0)
  rw [Nat.cast_pow] at hq
  apply le_of_mul_le_mul_left _ (show 0<(q:ℤ)^b by exact_mod_cast h0)
  rw [h,mul_add,mul_comm _ (F _),mul_comm _ (S _)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hq.trans (fs5 h0)) (f5_pos hx).le)
    (mul_le_mul_of_nonneg_left hq (s5_pos hx).le)

theorem Tip25.big (w:Tip25 p e x q b) : Y25 p e < q := by
  have hv:=w.v
  obtain ⟨_,_,h3⟩:=hv.est25
  have h2:=mul_lt_mul_of_pos_left h3 (Int.natCast_pos.mpr w.hq.pos)
  apply lt_of_mul_lt_mul_right _ (s5_pos hv.xpos).le
  exact hv.floor25.1.trans_lt ((le_add_of_nonneg_right
    (s5_pos (show 0<p^e*x by have:=w.pos;omega)).le).trans_lt (w.first.trans_lt h2))

theorem Tip25.upper (w:Tip25 p e x q b) :
    (q:ℤ)^(b+1)≤q*S (p^e*x) := by
  have hg:=(w.cop.symm.of_dvd_left (dvd_pow_self q (Nat.succ_pos b).ne'))
  have ha:=w.eq
  rw [mul_comm (p^e*x)] at ha
  have h:=nonzero_single21 w.hq w.pos hg (Nat.succ_pos b) ha
  have h1:=w.first.trans (mul_le_mul_of_nonneg_left (w.v.est25.2.2.le.trans w.v.floor25.2)
     (Int.natCast_nonneg q))
  have hf:=f5_pos (show 0<p^e*x by have:=w.pos;omega)
  have hs:=s5_pos (show 0<p^e*x by have:=w.pos;omega)
  exact h.trans (abs_le.mpr (by unfold axisC20;constructor <;> linarith only [h1,hf,hs]))

#print axioms Tip25.pos
#print axioms Tip25.tail
#print axioms Tip25.first
#print axioms Tip25.big
#print axioms Tip25.upper
end OeisA245212
