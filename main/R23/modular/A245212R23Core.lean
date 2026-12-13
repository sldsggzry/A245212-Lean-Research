import A245212Radical22
import A245212R23Unique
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

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t:ℕ}


structure Resonance23 (p H t x:ℕ) : Prop where
  pr:p.Prime
  div:p∣H
  hpos:0<H
  far:2≤t
  xpos:0<x
  cop:p.Coprime x
  slope:(t:ℤ)*F x<b22 p*S x
  eq:(p:ℤ)*t*((b22 p*H-1)*F x) + (p:ℤ)*b22 p*S x =
    2*P x*(b22 p)^2*H*t

variable {H:ℕ}

theorem one23 (v:Block22 {p} e x) (ht:2≤t) (hd:p∣e p+1)
    (hs:(t:ℤ)*F x<b22 p*S x) (hz:z23 {p} e x t=0) :
    Resonance23 p (e p+1) t x := by
  have h:=mem_singleton_self p
  have hp:=v.hp p h
  refine ⟨hp,hd,Nat.succ_pos _,ht,v.hx,v.cop p h,hs,?_⟩
  have hi:(↑(p-1):ℤ)=b22 p:=by rw [Nat.cast_sub hp.one_le];simp [b22]
  simp only [z23,k22,d22,c22,rad22,tau22,tot22,u22,prod_singleton,hi] at hz
  push_cast at hz ⊢
  linarith only [hz]

theorem Resonance23.tp (v:Resonance23 p H t x) : t+1<p := by
  have h1:=mul_le_mul_of_nonneg_left (fs5 v.xpos) (Int.natCast_nonneg t)
  have h2:=lt_of_mul_lt_mul_right (h1.trans_lt v.slope) (s5_pos v.xpos).le
  unfold b22 at h2;omega

theorem Resonance23.bp (v:Resonance23 p H t x) : 0<b22 p:=by
  unfold b22;have:=v.tp;omega

theorem Resonance23.gap (v:Resonance23 p H t x) :
    b22 p*H*t*(2*b22 p*P x - (p:ℤ)*F x) =
      (p:ℤ)*(b22 p*S x - (t:ℤ)*F x) := by
  linarith only [v.eq]

theorem Resonance23.delta (v:Resonance23 p H t x) :
    (p:ℤ)*F x < 2*b22 p*P x := by
  have h1:=mul_pos (Int.natCast_pos.mpr v.pr.pos) (sub_pos.mpr v.slope)
  rw [←v.gap] at h1
  exact sub_pos.mp (pos_of_mul_pos_right h1 (by have:=v.bp;positivity))

theorem Resonance23.small (v:Resonance23 p H t x) :
    (t*x.divisors.card)≤2*(p-2) := by
  have h1:=abundancy_square5 v.xpos
  have h2:=mul_lt_mul_of_pos_right v.delta (f5_pos v.xpos)
  have h3:S x*(x.divisors.card:ℤ)*p<2*b22 p*F x:=by
    apply lt_of_mul_lt_mul_right _ (p5_pos v.xpos).le
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg x)
    have hf:=mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg p)
    have hg:=mul_lt_mul_of_pos_right h2 (Int.natCast_pos.mpr v.xpos)
    unfold P at *
    linarith only [hf,hg]
  have h4:=mul_lt_mul_of_pos_right h3 (Int.natCast_pos.mpr (by have:=v.far;omega:0<t))
  have h5:=mul_lt_mul_of_pos_right v.slope (v.bp)
  have h6:(t:ℤ)*x.divisors.card*p<2*(b22 p)^2:=by
    apply lt_of_mul_lt_mul_right _ (s5_pos v.xpos).le
    linarith only [h4,h5]
  have hp:2<(p:ℤ):=by have:=v.tp;have:=v.far;omega
  have h7:(t:ℤ)*x.divisors.card < 2*((p:ℤ)-2)+1:=by
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg p)
    unfold b22 at h6
    linarith only [h6,hp]
  have hh:(↑(t*x.divisors.card):ℤ)≤↑(2*(p-2):ℕ):=by
    push_cast [Nat.cast_sub v.pr.two_le];omega
  exact_mod_cast hh

#print axioms one23
#print axioms Resonance23.tp
#print axioms Resonance23.bp
#print axioms Resonance23.gap
#print axioms Resonance23.delta
#print axioms Resonance23.small
end OeisA245212
