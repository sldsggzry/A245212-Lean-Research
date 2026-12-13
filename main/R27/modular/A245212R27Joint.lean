import A245212Quartet26
import A245212R27Binary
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


variable {p h t k l e:ℕ}

theorem Duo27.iBound (b:Duo27 p h t k l e) :
    ((l:ℤ)-1)*l≤I26 l e ∧ I26 l e≤(l:ℤ)^2*((e:ℤ)+1) := by
  have hl:0<(l:ℤ)-1:=by have:=b.lp;omega
  have h1:=mul_le_mul_of_nonneg_left (show (1:ℤ)≤e by have:=b.he;omega) hl.le
  have hq:=Int.natCast_pos.mpr b.pr.pos
  unfold I26
  constructor
  · rw [mul_comm _ (l:ℤ)]
    apply mul_le_mul_of_nonneg_left _ hq.le
    linarith only [h1,show (3:ℤ)≤l by have:=b.lp;omega]
  · rw [sq,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hq.le
    linarith only [Int.natCast_nonneg e]

theorem Duo27.joint (b:Duo27 p h t k l e) :
    min (2^(k+1)) (l^e)≤18*(k+1)^2*(e+1)^2*l^6*((k+1)+l^2*(e+1)) := by
  have hx:1<X26 k:=one_lt_pow₀ (by decide) (Nat.succ_pos k).ne'
  have hn:0<(l:ℤ)^e:=by exact_mod_cast b.pos
  have hl:0<(l:ℤ)-1:=by have:=b.lp;omega
  have hq:=Int.natCast_pos.mpr b.pr.pos
  have ha:=b.aBound.1
  have hi:0<I26 l e:=(mul_pos hl hq).trans_le b.iBound.1
  have hx0:0<X26 k-1:=by omega
  have hx1:0<X26 k:=by omega
  let u:=A26 k+I26 l e*l^e
  have hu:0<u:=by unfold u;positivity
  have h0:=b.v.use26 (R:=X26 k*l^e) (A:=((l:ℤ)-1)^2*((k:ℤ)+1)*((e:ℤ)+1))
    (s:=((l:ℤ)-1)*l) (f:=k*I26 l e) (u:=u)
    (v:=((l:ℤ)-1)*(X26 k-1)+((l:ℤ)-1)*l*l^e) (M:=((l:ℤ)-1)^2)
    (by positivity) (by positivity) (by positivity) hu (by positivity)
    (add_le_add b.aBound.2.1 (mul_le_mul_of_nonneg_right b.iBound.1 hn.le)) (by positivity)
    (by rw [b.split.1];ring)
    (by rw [b.split.2.1,mul_left_comm,b.regular.1];unfold u A26;ring)
    (by
      rw [b.split.2.2]
      linarith only [congrArg (fun z:ℤ=>((l:ℤ)-1)*(X26 k-1)*z) b.regular.2.1])
  let m:=min (X26 k) ((l:ℤ)^e)
  have hm:0≤m:=le_min hx1.le hn.le
  have hu':m*u≤(((k:ℤ)+1)+l^2*((e:ℤ)+1))*(X26 k*l^e):=by
    have h1:=mul_le_mul (show m≤(l:ℤ)^e from min_le_right _ _) b.aBound.2.2 ha.le hn.le
    have h2:=mul_le_mul (show m≤X26 k from min_le_left _ _)
      (mul_le_mul_of_nonneg_right b.iBound.2 hn.le) (mul_pos hi hn).le hx1.le
    unfold u;linarith only [h1,h2]
  have h1:((l:ℤ)-1)≤l:=by omega
  have h2:X26 k*l^e≤18*((l:ℤ)^2*(k+1)*((e:ℤ)+1))^2*(l*l:ℤ)*u:=by
    apply h0.trans;gcongr
  have h3:m≤18*((k:ℤ)+1)^2*((e:ℤ)+1)^2*l^6*(((k:ℤ)+1)+l^2*((e:ℤ)+1)):=by
    apply le_of_mul_le_mul_right _ (mul_pos hx1 hn)
    linarith only [mul_le_mul_of_nonneg_left h2 hm,
      mul_le_mul_of_nonneg_left hu' (show 0≤18*((l:ℤ)^2*(k+1)*((e:ℤ)+1))^2*(l*l:ℤ) by positivity)]
  unfold m X26 at h3
  exact_mod_cast h3

#print axioms Duo27.iBound
#print axioms Duo27.joint
end OeisA245212
