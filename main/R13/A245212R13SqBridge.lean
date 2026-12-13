import A245212R12All
import A245212R13SqShape

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-- Reconnect the exact original definition to all bounds used by the
coverage checker, including the stronger reduced-period bound. -/
theorem constraints_of_eqSq13 {k x y z w : ℕ} (hk3 : 3≤k+1)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (ow : Odd w)
    (hxy : x<y) (hyz : y<z) (hzw : z<w)
    (ha : a (2^k*(x*y*z^2*w^2)) = (σ 1 (2^k*(x*y*z^2*w^2)) : ℤ)) :
    ConstraintsSq13 (k+1) x y z w := by
  have hk : 2≤k+1 := by omega
  have hx3 : 3≤x := by have := hx.two_le;rw [Nat.odd_iff] at ox;omega
  have ho : signatureOK 3 [(x,0),(y,0),(z,1),(w,1)] :=
    ⟨hx3,hx,ox,hxy,hy,oy,hyz,hz,oz,hzw,hw,ow,True.intro⟩
  obtain ⟨hm,hf⟩ := sig_fp ho
  have hmp : Odd (x*y*z^2*w^2) := ((ox.mul oy).mul oz.pow).mul ow.pow
  have hfi : Fingerprint (x*y*z^2*w^2) (↑(36*x*y*z^2*w^2 : ℕ))
      (↑(rf 1 x * rf 1 y * rf 2 z * rf 2 w : ℕ))
      (↑(rs 1 x * rs 1 y * rs 2 z * rs 2 w : ℕ)) := by
    simpa only [sigT,sigM,sigF,sigS,Nat.reduceAdd,Nat.reduceMul,mul_one,pow_one,mul_assoc] using hf
  have he := ray_nat hmp hfi ha
  have hit : sigHit (k+1) 36 1 1 [(x,0),(y,0),(z,1),(w,1)] := by
    simpa only [sigHit,sigM,sigF,sigS,Nat.reduceAdd,mul_one,one_mul,mul_assoc,pow_one] using he
  have hn : NearPrefix (k+1) 36 36 1 1 x 4 := by
    simpa only [sigT,mul_one,Nat.reduceAdd,Nat.reduceMul,List.length_cons,List.length_nil,pow_one] using
      sig_near (by decide : 0<1) (by decide : 0<1) hx ho.2.2.2 hit
  have hv := (rp_order 1 hx.pos).1.trans_le (rp_order 1 hx.pos).2.1
  have hv' := Nat.mul_pos hv ((rp_order 1 hy.pos).1.trans_le (rp_order 1 hy.pos).2.1)
  have hw' := Nat.mul_pos (rp_order 1 hx.pos).1 (rp_order 1 hy.pos).1
  have hit' := sig_peel hit
  simp only [one_mul,Nat.reduceAdd,pow_one] at hit'
  have hn' : NearPrefix (k+1) 18 (36*x) (rf 1 x) (rs 1 x) y 3 := by
    simpa only [sigT,mul_one,Nat.reduceAdd,Nat.reduceMul,List.length_cons,List.length_nil,pow_one] using
      sig_near hv (rp_order 1 hx.pos).1 hy ho.2.2.2.2.2.2 hit'
  have hn'' : NearPrefix (k+1) 9 (36*x*y) (rf 1 x*rf 1 y) (rs 1 x*rs 1 y) z 2 := by
    simpa only [sigT,mul_one,Nat.reduceAdd,Nat.reduceMul,List.length_cons,List.length_nil,pow_one] using
      sig_near hv' hw' hz ho.2.2.2.2.2.2.2.2.2 (sig_peel hit')
  have hv'' := Nat.mul_pos hv' ((rp_order 2 hz.pos).1.trans_le (rp_order 2 hz.pos).2.1)
  have hw'' := Nat.mul_pos hw' (rp_order 2 hz.pos).1
  have hn''' : NearPrefix (k+1) 3 (36*x*y*z^2)
      (rf 1 x*rf 1 y*rf 2 z) (rs 1 x*rs 1 y*rs 2 z) w 1 := by
    simpa only [sigT,mul_one,Nat.reduceAdd,Nat.reduceMul,List.length_cons,List.length_nil,pow_one] using
      sig_near hv'' hw'' hw ho.2.2.2.2.2.2.2.2.2.2.2.2 (sig_peel (sig_peel hit'))
  have hwv := Nat.mul_le_mul (rp_order 1 hx.pos).2.1 (rp_order 1 hy.pos).2.1
  have hwv' := Nat.mul_le_mul hwv (rp_order 2 hz.pos).2.1
  have hstep := rLeft_step (k+1) (36*x) 1 y
  rw [pow_one] at hstep
  have hp : 9*vSq13 (k+1) x y+wSq13 (k+1) x y<G10 (k+1) x*y := by
    have hh := hn''.1
    rw [hstep] at hh
    unfold rRight at hh
    unfold vSq13 wSq13 V10 W10 G10
    linarith only [hh]
  have hg : 18*V10 (k+1) x + W10 (k+1) x < G10 (k+1) x := by
    have ht := hn'.1
    unfold rRight at ht
    unfold V10 W10 G10
    linarith only [ht]
  have hgp : 0<g10 (k+1) x := Nat.sub_pos_of_lt hg
  have hgg : g10 (k+1) x+ (18*V10 (k+1) x+W10 (k+1) x)=G10 (k+1) x :=
    Nat.sub_add_cancel hg.le
  have h1 : 1<x*y*z^2*w^2 :=
      one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le
        (one_lt_mul_of_lt_of_le hx.one_lt
          hy.one_lt.le) (Nat.one_le_pow _ _ hz.pos)) (Nat.one_le_pow _ _ hw.pos)
  obtain ⟨j,hj,hl,_⟩ := primitive_ray7 k hmp h1 ha
  rw [L,hfi.2.1,hfi.2.2,← Nat.cast_mul] at hl
  have hprim : rf 1 x * rf 1 y * rf 2 z * rf 2 w -
      rs 1 x * rs 1 y * rs 2 z * rs 2 w = period7 (k+1)*j := by omega
  have hd8 : 8 ∣ rf 1 x * rf 1 y * rf 2 z * rf 2 w -
      rs 1 x * rs 1 y * rs 2 z * rs 2 w := by
    rw [hprim,period7]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow 2 hk3 : (2:ℕ)^3 ∣ 2^(k+1)) _) _
  have hx4 := parity_screen10 ox oz ow oy (by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hd8)
  have hy4 := parity_screen10 oy oz ow ox (by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hd8)
  refine ⟨hx,hy,ox,oy,hx4,hy4,hxy,hyz,hn,hgp,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply max_lt hxy
    apply (Nat.div_lt_iff_lt_mul hgp).mpr
    have hb := hp
    unfold vSq13 wSq13 at hb
    rw [← hgg] at hb
    norm_num [rf,rs] at hb
    linarith only [hb]
  · have hh : rGap (k+1) 18 (36*x) (rf 1 x) (rs 1 x) = g10 (k+1) x := by
      unfold rGap rRight g10 G10 V10 W10
      rw [mul_comm _ 18]
    have ht := near_bound hn'
    rw [hh] at ht
    exact ht
  · have hv0 : 0<vSq13 (k+1) x y := Nat.mul_pos
      (Nat.mul_pos (show 0<rAlpha (k+1) from Nat.succ_pos _) hv)
      ((rp_order 1 hy.pos).1.trans_le (rp_order 1 hy.pos).2.1)
    apply pair_of_sq13 (Nat.sub_pos_of_lt hp) hv0 hz hw oz hzw
    have hb : G10 (k+1) x*y*z^2*w^2=(9*vSq13 (k+1) x y+wSq13 (k+1) x y)*z^2*w^2+
        ((BSq13 (k+1) x y*z+CSq13 (k+1) x y)*w^2+
          top10 (BSq13 (k+1) x y) (DSq13 (k+1) x y) (ESq13 (k+1) x y) z*w+
          top10 (CSq13 (k+1) x y) (ESq13 (k+1) x y) (FSq13 (k+1) x y) z) := by
      unfold G10 BSq13 CSq13 DSq13 ESq13 FSq13 vSq13 wSq13 V10 W10 top10
      unfold rRight at he
      unfold rLeft at he ⊢
      norm_num [rf,rs] at he ⊢
      linarith only [he]
    change ASq13 (k+1) x y*z^2*w^2=(BSq13 (k+1) x y*z+CSq13 (k+1) x y)*w^2+
          top10 (BSq13 (k+1) x y) (DSq13 (k+1) x y) (ESq13 (k+1) x y) z*w+
          top10 (CSq13 (k+1) x y) (ESq13 (k+1) x y) (FSq13 (k+1) x y) z
    rw [ASq13,Nat.sub_mul,Nat.sub_mul,hb,Nat.add_sub_cancel_left]
  · have hb := near_bound hn''
    rw [hiTSq13,ASq13_eq,G10]
    unfold tailGap7
    rw [pow_one,← hstep]
    exact hb
  · exact gap_step_bound hk (by omega) hn''
  · exact gap_step_bound hk (by omega) hn'''
  · exact finish_bound hk (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      ((rp_order 2 hw.pos).2.2 (by decide)) hw'') (Nat.mul_le_mul_right _ hwv')) he
  · have h1 := dyadic_bound9 hk he
    have h2 := Nat.le_mul_of_pos_right (period7 (k+1)) hj
    unfold uSq13
    omega
#print axioms constraints_of_eqSq13
end OeisA245212
