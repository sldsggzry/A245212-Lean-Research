import A245212Quartet26
import A245212R27Blocks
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

theorem Duo27.spread (b:Duo27 p h t k l e) :
    (k+1-l)*e≤l := by
  let s:=k+1-l
  have hs:(s:ℤ)=k+1-(l:ℤ):=by unfold s;have:=b.start;omega
  have hX:0<X26 k:=by unfold X26;positivity
  have h0:=b.v.U.1
  have h1:=b.cross
  rw [b.split.2.2,←hs] at h1
  have h2:(s:ℤ)*H (l^e)<S (l^e):=by
    apply lt_of_mul_lt_mul_left _ hX.le
    linarith only [h0,h1,b.regular.2.2,f5_pos b.pos]
  have hl:=b.lp
  by_cases he:e=1
  · subst e
    have hu:H (l^1)=1:=by
      rw [H,F_step b.pr 0,add_sub_cancel_right];norm_num [F,P]
    rw [hu,pponeS17 b.pr,mul_one] at h2
    change s*1≤l
    omega
  have h3:=mul_lt_mul_of_pos_left h2 (show 0<((l:ℤ)-1)*l by
    exact mul_pos (by omega) (by omega))
  have h4:=congrArg (fun z:ℤ=>(s:ℤ)*z) b.digit
  have h5:(s:ℤ)*((e:ℤ)*(l-1)-1)<((l:ℤ)-1)*l:=by
    apply lt_of_mul_lt_mul_right _ (s5_pos b.pos).le
    linarith only [h3,h4,show 0≤(s:ℤ)*((e:ℤ)+1) by positivity]
  have h6:(s:ℤ)<l-1:=by
    by_contra! hh
    have ha:(l:ℤ)≤e*((l:ℤ)-1)-1:=by
      linarith only [mul_le_mul_of_nonneg_right (show (2:ℤ)≤e by have:=b.he;omega)
        (show 0≤(l:ℤ)-1 by omega),show (3:ℤ)≤l by omega]
    exact h5.not_ge (mul_le_mul hh ha (by omega) (by omega))
  by_contra! hh
  change l<s*e at hh
  have h7:(l:ℤ)+1≤s*(e:ℤ):=by exact_mod_cast hh
  linarith only [h5,h6,mul_le_mul_of_nonneg_right h7 (show 0≤(l:ℤ)-1 by omega)]

theorem Duo27.flat (b:Duo27 p h t k l e) (h0:k+1=l) :
    2^l≤2*e ∧ e<2^l := by
  have hl:=b.lp
  have h1:=b.cross
  rw [show (k:ℤ)+1-l=0 by omega,zero_mul,zero_add,b.split.2.2] at h1
  have h2:=b.v.lower27
  rw [b.split.2.2] at h2
  have h3:(l:ℤ)*H (l^e)≤e*S (l^e):=by
    apply le_of_mul_le_mul_left _ (show 0<(l:ℤ)-1 by omega)
    have h4:=S_pp_lower20 b.pr e
    linarith only [b.digit,h4]
  have h4:(X26 k-1)<2*(e:ℤ):=by
    apply lt_of_mul_lt_mul_right _ (s5_pos b.pos).le
    linarith only [h1,h2,h3]
  have he1:((e:ℤ)-1)*S (l^e)<l*H (l^e):=by
    apply lt_of_mul_lt_mul_left _ (show 0≤(l:ℤ)-1 by omega)
    have h5:=mul_nonneg (show 0≤(l:ℤ)-2 by omega) (s5_pos b.pos).le
    linarith only [b.digit,h5,Int.natCast_nonneg e]
  have h5:(e:ℤ)<X26 k:=by
    apply lt_of_mul_lt_mul_right _ (s5_pos b.pos).le
    linarith only [h1,he1,b.v.U.1]
  unfold X26 at *
  rw [h0] at h4 h5
  exact ⟨by exact_mod_cast (show (2:ℤ)^l≤2*(e:ℤ) by omega),by exact_mod_cast h5⟩

#print axioms Duo27.spread
#print axioms Duo27.flat
end OeisA245212
