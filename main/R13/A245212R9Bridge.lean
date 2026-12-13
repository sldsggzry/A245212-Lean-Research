import A245212Round8
import A245212R9Verify
import A245212R9Slice
import A245212R9Foundation

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-- Reconnect the exact original definition to all bounds used by the
coverage checker, including the stronger reduced-period bound. -/
theorem constraints_of_eq9 {k x y z w : ℕ} (hk : 2≤k+1)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (ow : Odd w)
    (hxy : x<y) (hyz : y<z) (hzw : z<w)
    (ha : a (2^k*(x^2*y^2*z*w)) = (σ 1 (2^k*(x^2*y^2*z*w)) : ℤ)) :
    Constraints9 (k+1) x y z w := by
  have hx3 : 3≤x := by have := hx.two_le;rw [Nat.odd_iff] at ox;omega
  have ho : signatureOK 3 [(x,1),(y,1),(z,0),(w,0)] :=
    ⟨hx3,hx,ox,hxy,hy,oy,hyz,hz,oz,hzw,hw,ow,True.intro⟩
  obtain ⟨hm,hf⟩ := sig_fp ho
  have hmp : Odd (x^2*y^2*z*w) := ((ox.pow.mul oy.pow).mul oz).mul ow
  have hfi : Fingerprint (x^2*y^2*z*w) (↑(36*x^2*y^2*z*w : ℕ))
      (↑(rf 2 x * rf 2 y * rf 1 z * rf 1 w : ℕ))
      (↑(rs 2 x * rs 2 y * rs 1 z * rs 1 w : ℕ)) := by
    simpa only [sigT,sigM,sigF,sigS,Nat.reduceAdd,Nat.reduceMul,mul_one,pow_one,mul_assoc] using hf
  have he := ray_nat hmp hfi ha
  have hit : sigHit (k+1) 36 1 1 [(x,1),(y,1),(z,0),(w,0)] := by
    simpa only [sigHit,sigM,sigF,sigS,Nat.reduceAdd,mul_one,one_mul,mul_assoc,pow_one] using he
  have hn : NearPrefix (k+1) 36 36 1 1 x 4 := by
    simpa only [sigT,mul_one,Nat.reduceAdd,Nat.reduceMul,List.length_cons,List.length_nil] using
      sig_near (by decide : 0<1) (by decide : 0<1) hx ho.2.2.2 hit
  have hv := (rp_order 2 hx.pos).1.trans_le (rp_order 2 hx.pos).2.1
  have hv' := Nat.mul_pos hv ((rp_order 2 hy.pos).1.trans_le (rp_order 2 hy.pos).2.1)
  have hw' := Nat.mul_pos (rp_order 2 hx.pos).1 (rp_order 2 hy.pos).1
  have hit' := sig_peel hit
  simp only [one_mul,Nat.reduceAdd] at hit'
  have hn' : NearPrefix (k+1) 12 (36*x^2) (rf 2 x) (rs 2 x) y 3 := by
    simpa only [sigT,mul_one,Nat.reduceAdd,Nat.reduceMul,List.length_cons,List.length_nil] using
      sig_near hv (rp_order 2 hx.pos).1 hy ho.2.2.2.2.2.2 hit'
  have hn'' : NearPrefix (k+1) 4 (36*x^2*y^2) (rf 2 x*rf 2 y) (rs 2 x*rs 2 y) z 2 := by
    simpa only [sigT,mul_one,Nat.reduceAdd,Nat.reduceMul,List.length_cons,List.length_nil] using
      sig_near hv' hw' hz ho.2.2.2.2.2.2.2.2.2 (sig_peel hit')
  have hv'' := Nat.mul_pos hv' ((rp_order 1 hz.pos).1.trans_le (rp_order 1 hz.pos).2.1)
  have hw'' := Nat.mul_pos hw' (rp_order 1 hz.pos).1
  have hn''' : NearPrefix (k+1) 2 (36*x^2*y^2*z)
      (rf 2 x*rf 2 y*rf 1 z) (rs 2 x*rs 2 y*rs 1 z) w 1 := by
    simpa only [sigT,mul_one,Nat.reduceAdd,Nat.reduceMul,List.length_cons,List.length_nil,pow_one] using
      sig_near hv'' hw'' hw ho.2.2.2.2.2.2.2.2.2.2.2.2 (sig_peel (sig_peel hit'))
  have hwv := Nat.mul_le_mul (rp_order 2 hx.pos).2.1 (rp_order 2 hy.pos).2.1
  have hwv' := Nat.mul_le_mul hwv (rp_order 1 hz.pos).2.1
  have hp : 4*v9 (k+1) x y+w9 (k+1) x y<G9 (k+1) x*y^2 := by
    have hh := hn''.1
    rw [rLeft_step (k+1) (36*x^2) 2 y] at hh
    unfold rRight at hh
    unfold v9 w9 V9 W9 G9
    norm_num [rf,rs] at hh ⊢
    linarith only [hh]
  refine ⟨hx,hy,ox,oy,hxy,hyz,hzw,hn,?_,hp,?_,?_,?_,?_,?_,?_⟩
  · have hh := hn'.1
    unfold rRight at hh
    unfold V9 W9 G9
    linarith only [hh]
  · have hb : G9 (k+1) x*y^2*z*w=(4*v9 (k+1) x y+w9 (k+1) x y)*z*w+
        (B9 (k+1) x y*(z+w)+C9 (k+1) x y) := by
      unfold G9 B9 C9 v9 w9 V9 W9
      unfold rRight at he
      unfold rLeft at he ⊢
      norm_num [rf,rs] at he ⊢
      linarith only [he]
    rw [A9,Nat.sub_mul,Nat.sub_mul,hb,Nat.add_sub_cancel_left]
  · rw [A9_eq,G9,← rLeft_step (k+1) (36*x^2) 2 y]
    exact near_bound hn''
  · exact gap_step_bound hk (by omega) hn''
  · exact gap_step_bound hk (by omega) hn'''
  · exact finish_bound hk (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      ((rp_order 1 hw.pos).2.2 (by decide)) hw'') (Nat.mul_le_mul_right _ hwv')) he
  · have h1 : 1<x^2*y^2*z*w :=
      one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le
        (one_lt_mul_of_lt_of_le (Nat.one_lt_pow (by decide) hx.one_lt)
        (Nat.one_le_pow _ _ hy.pos)) hz.one_lt.le) hw.one_lt.le
    obtain ⟨j,hj,hl,_⟩ := primitive_ray7 k hmp h1 ha
    rw [L,hfi.2.1,hfi.2.2,← Nat.cast_mul] at hl
    have h1 := dyadic_bound9 hk he
    have h2 := Nat.le_mul_of_pos_right (period7 (k+1)) hj
    unfold u9
    omega
#print axioms constraints_of_eq9
end OeisA245212
