import A245212Radical22
import A245212R23Residual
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


theorem State23.min (v:State23 s u e x)
    (ha:a (num23 s u e x)=(σ 1 (num23 s u e x):ℤ)) (hz:z23 s e x (tau22 u e)≠0)
    {m:ℤ} (hm:0≤m) (hy:∀ i∈s,m≤y22 e i) (hu:∀ i∈u,m≤ i) :
    m ≤ ((s.card:ℤ)+u.card)*tau22 u e*d22 s e x := by
  have r:=v.near
  let t:=tau22 u e
  have ht:0<(t:ℤ):=Int.natCast_pos.mpr v.far.tau_pos
  have hpk:=mul_pos ht r.pk
  have hpd:=r.pc.trans_le r.cLe
  have hres:=v.res ha
  have hfar:=v.far_bound ha hm hu
  change 0≤res23 s e x t at hres
  change m*res23 s e x t ≤
    (u.card:ℤ)*t*d22 s e x*∏ i∈s,y22 e i at hfar
  change z23 s e x t≠0 at hz
  change m≤((s.card:ℤ)+u.card)*t*d22 s e x
  have hpa:∀ i∈s, 0≤w22 e i:=fun i hi=>((r.py i hi).trans_le (r.pw i hi)).le
  have hpb:∀ i∈s, 0≤y22 e i-1:=fun i hi=>by have:=r.py i hi;omega
  have hu:∏ i∈s,w22 e i=(∏ i∈s,u22 e i)*∏ i∈s,y22 e i:=prod_mul_distrib
  have h0:=prod_pos r.py
  unfold res23 at hres hfar
  have h2:=mul_nonneg r.pc.le (prod_nonneg hpb)
  apply le_of_mul_le_mul_right _ h0
  unfold z23 at hz
  rcases lt_or_gt_of_ne hz with hn|hn
  · have he:=mul_le_mul_of_nonneg_right (show (t:ℤ)*k22 s x*∏ i∈s,u22 e i+c22 s x+1≤(t:ℤ)*d22 s e x
      by omega) h0.le
    have h3:=mul_le_mul_of_nonneg_left (tangent22 hpa).2 hpk.le
    rw [hu] at h3
    have h4:=mul_le_mul_of_nonneg_left (prod_le_prod hpb
      (fun i _=>show y22 e i-1≤y22 e i by omega)) r.pc.le
    have h5:∏ i∈s,y22 e i≤res23 s e x t+(t:ℤ)*k22 s x * slope22 s (fun i=>w22 e i+1):=by
      unfold res23;linarith only [he,h3,h4]
    have hh:=mul_le_mul_of_nonneg_left h5 hm
    unfold res23 at hh
    have h6:=scale_slope22 (s:=s) (w:=fun i=>w22 e i+1) (M:=m)
      (fun i hi=>by have:=hpa i hi;omega) (fun i hi=>by have:=hy i hi;have:=r.pw i hi;omega)
    have h7:=mul_le_mul_of_nonneg_left h6 hpk.le
    have h8:=mul_le_mul_of_nonneg_left (show (t:ℤ)*k22 s x*∏ i∈s,(w22 e i+1)≤(t:ℤ)*d22 s e x*∏ i∈s,y22 e i
      by linarith only [hres,h2]) (Int.natCast_nonneg s.card)
    linarith only [hh,h7,h8,hfar]
  · have he:=mul_le_mul_of_nonneg_right (show (t:ℤ)*d22 s e x+1≤(t:ℤ)*k22 s x*∏ i∈s,u22 e i+c22 s x
      by omega) h0.le
    have h3:=mul_le_mul_of_nonneg_left (prod_le_prod hpa
      (fun i _=>show w22 e i≤w22 e i+1 by omega)) hpk.le
    rw [hu] at h3
    have h4:=(tangent22 hpb).2
    simp only [sub_add_cancel] at h4
    have h5:∏ i∈s,y22 e i≤c22 s x*slope22 s (y22 e):=by
      linarith only [he,hres,h3,mul_le_mul_of_nonneg_left h4 r.pc.le]
    have hh:=mul_le_mul_of_nonneg_left h5 hm
    have h6:=scale_slope22 (fun i hi=>(r.py i hi).le) hy
    have h7:=mul_le_mul_of_nonneg_left h6 r.pc.le
    have h8:=mul_le_mul_of_nonneg_right (r.cLe.trans (le_mul_of_one_le_left hpd.le (show 1≤(t:ℤ) by omega)))
      (mul_nonneg (Int.natCast_nonneg s.card) h0.le)
    linarith only [hh,h7,h8,mul_nonneg (Int.natCast_nonneg u.card) (mul_nonneg (mul_nonneg ht.le hpd.le) h0.le)]

#print axioms State23.min
end OeisA245212
