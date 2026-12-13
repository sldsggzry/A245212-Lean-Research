import A245212Quartet26
import A245212R27Row
import A245212R27Nums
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


variable {p h t k l e t x:ℕ}

theorem Resonance23.reject27 {G C T:ℕ} {M:ℤ}
    (v:Resonance23 p h t x) (hm:0<M)
    (hG:(G:ℤ)=M*F x) (hC:(C:ℤ)=M*S x) (hT:(T:ℤ)=M*(2*P x))
    (hr:row27 G C T=true) : False := by
  let y:=p-1
  have hy:(y:ℤ)=b22 p:=by unfold y b22;have:=v.pr.one_le;omega
  let U:=T-G
  have h0:G<T:=by
    have hw:=mul_pos hm v.U.1
    unfold u23 at hw
    have h1:(G:ℤ)<T:=by linarith only [hG,hT,hw]
    exact_mod_cast h1
  have hu:(U:ℤ)=M*u23 x:=by
    rw [show U=T-G by rfl,Nat.cast_sub h0.le,hG,hT,u23,mul_sub]
  have hd:(y:ℤ)*U-G=M*delta23 p x:=by rw [hy,hu,hG,delta23];ring
  have h2:G<y*U:=by
    have hh:=sub_pos.mp (hd.trans_gt (mul_pos hm v.U.2))
    exact_mod_cast hh
  obtain ⟨ha,hb,w,hw0,hw⟩:=v.gate27
  refine row27_sound (U:=U) (y:=y) hr rfl (Nat.sub_pos_of_lt h0) ?_ h2 ?_ v.far ?_ ?_ ?_ ?_
  · have hh:2*(U:ℤ)<C:=by rw [hu,hC];linarith only [mul_lt_mul_of_pos_left ha hm]
    exact_mod_cast hh
  · have hh:2*((y:ℤ)*U-G)<C:=by rw [hd,hC];linarith only [mul_lt_mul_of_pos_left hb hm]
    exact_mod_cast (show 2*(↑(y*U-G):ℤ)<C by rw [Nat.cast_sub h2.le,Nat.cast_mul];exact hh)
  · have hh:=v.yDiv
    apply Int.natCast_dvd_natCast.mp
    rw [hy,Nat.cast_mul,hG,mul_left_comm]
    exact dvd_mul_of_dvd_right hh _
  · have hc:t*G<y*C:=by
      have hh:t*(G:ℤ)<y*(C:ℤ):=by
        rw [hG,hC,hy]
        have hsl:=v.slope
        linarith only [mul_lt_mul_of_pos_left hsl hm]
      exact_mod_cast hh
    apply Int.natCast_dvd_natCast.mp
    refine ⟨w,?_⟩
    push_cast [Nat.cast_sub hc.le,Nat.cast_sub h2.le]
    rw [hd,hy,hG,hC]
    linarith only [congrArg (fun z:ℤ=>M*z) hw]

  · have hu':t*((G:ℤ)+y*((y:ℤ)*U-G))≤y*(C:ℤ):=by
      rw [hd,hy,hG,hC]
      have h1:=mul_pos (mul_pos (Int.natCast_pos.mpr (by have:=v.far;omega:0<t)) v.bp) v.U.2
      have h2:=le_mul_of_one_le_right h1.le (show 1≤(w:ℤ) by omega)
      linarith only [congrArg (fun z:ℤ=>M*z) hw,mul_le_mul_of_nonneg_left h2 hm.le]
    exact_mod_cast (show (t:ℤ)*((G:ℤ)+y*↑(y*U-G))≤y*(C:ℤ) by
      rw [Nat.cast_sub h2.le,Nat.cast_mul];exact hu')
  · exact Int.natCast_pos.mp (hG.trans_gt (mul_pos hm (f5_pos v.xpos)))

theorem Duo27.reject (b:Duo27 p h t k l e) (h0:tri27 l e (k+1-l)=true) : False := by
  unfold tri27 at h0
  dsimp only at h0
  rw [show l+(k+1-l)-1=k by have:=b.start;omega] at h0
  exact b.v.reject27 (sq_pos_of_pos (show 0<(l:ℤ)-1 by have:=b.lp;omega))
    b.nums.1 b.nums.2.1 b.nums.2.2 h0

#print axioms Resonance23.reject27
#print axioms Duo27.reject
end OeisA245212
