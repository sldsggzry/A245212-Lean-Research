import A245212Cascade23
import A245212R24Far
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

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


theorem State23.floor24 (v:State23 s u e x) (h:Fit24 (num23 s u e x) A B C)
    (hz:z24 s e x (tau22 u e) A B C≠0)
    {m:ℤ} (hm:0≤m) (hy:∀ i∈s,m≤y22 e i) (hu:∀ i∈u,m≤ i)
    (hg:m*slack24 (num23 s u e x) A B C≤4*(C:ℤ)*P (num23 s u e x)) :
    m ≤ ((s.card:ℤ)+u.card+2)*C*tau22 u e*d22 s e x := by
  have r:=v.near
  let tt:=tau22 u e
  have ht:0<(tt:ℤ):=Int.natCast_pos.mpr v.far.tau_pos
  have hpk:=mul_pos (mul_pos (Int.natCast_pos.mpr h.pa) ht) r.pk
  have hpc:=mul_nonneg (Int.natCast_nonneg B) r.pc.le
  have hpd:=mul_pos (mul_pos (Int.natCast_pos.mpr h.pc) ht) (r.pc.trans_le r.cLe)
  have hres:=v.res24_le h
  have hfar:=v.horizon h hm hu hg
  change 0≤res24 s e x tt A B C at hres
  change m*res24 s e x tt A B C ≤
    ((u.card:ℤ)+2)*C*tt*d22 s e x*∏ i∈s,y22 e i at hfar
  change z24 s e x tt A B C≠0 at hz
  change m≤((s.card:ℤ)+u.card+2)*C*tt*d22 s e x
  have hpa:∀ i∈s, 0≤w22 e i:=fun i hi=>((r.py i hi).trans_le (r.pw i hi)).le
  have hpb:∀ i∈s, 0≤y22 e i-1:=fun i hi=>by have:=r.py i hi;omega
  have hu:∏ i∈s,w22 e i=(∏ i∈s,u22 e i)*∏ i∈s,y22 e i:=prod_mul_distrib
  have h0:=prod_pos r.py
  unfold res24 at hres hfar
  have h2:=mul_nonneg hpc (prod_nonneg hpb)
  apply le_of_mul_le_mul_right _ h0
  unfold z24 at hz
  rcases lt_or_gt_of_ne hz with hn|hn
  · have he:=mul_le_mul_of_nonneg_right (show (A:ℤ)*tt*k22 s x*∏ i∈s,u22 e i+(B:ℤ)*c22 s x+1≤(C:ℤ)*tt*d22 s e x
      by omega) h0.le
    have h3:=mul_le_mul_of_nonneg_left (tangent22 hpa).2 hpk.le
    rw [hu] at h3
    have h4:=mul_le_mul_of_nonneg_left (prod_le_prod hpb
      (fun i _=>show y22 e i-1≤y22 e i by omega)) hpc
    have h5:∏ i∈s,y22 e i≤res24 s e x tt A B C+(A:ℤ)*tt*k22 s x * slope22 s (fun i=>w22 e i+1):=by
      unfold res24;linarith only [he,h3,h4]
    have hh:=mul_le_mul_of_nonneg_left h5 hm
    unfold res24 at hh
    have h6:=scale_slope22 (s:=s) (w:=fun i=>w22 e i+1) (M:=m)
      (fun i hi=>by have:=hpa i hi;omega) (fun i hi=>by have:=hy i hi;have:=r.pw i hi;omega)
    have h7:=mul_le_mul_of_nonneg_left h6 hpk.le
    have h8:=mul_le_mul_of_nonneg_left (show (A:ℤ)*tt*k22 s x*∏ i∈s,(w22 e i+1)≤(C:ℤ)*tt*d22 s e x*∏ i∈s,y22 e i
      by linarith only [hres,h2]) (Int.natCast_nonneg s.card)
    linarith only [hh,h7,h8,hfar]
  · have he:=mul_le_mul_of_nonneg_right (show (C:ℤ)*tt*d22 s e x+1≤(A:ℤ)*tt*k22 s x*∏ i∈s,u22 e i+(B:ℤ)*c22 s x
      by omega) h0.le
    have h3:=mul_le_mul_of_nonneg_left (prod_le_prod hpa
      (fun i _=>show w22 e i≤w22 e i+1 by omega)) hpk.le
    rw [hu] at h3
    have h4:=(tangent22 hpb).2
    simp only [sub_add_cancel] at h4
    have h5:∏ i∈s,y22 e i≤(B:ℤ)*c22 s x*slope22 s (y22 e):=by
      linarith only [he,hres,h3,mul_le_mul_of_nonneg_left h4 hpc]
    have hh:=mul_le_mul_of_nonneg_left h5 hm
    have h6:=scale_slope22 (fun i hi=>(r.py i hi).le) hy
    have h7:=mul_le_mul_of_nonneg_left h6 hpc
    have h8:=mul_le_mul_of_nonneg_right (v.weightC h)
      (mul_nonneg (Int.natCast_nonneg s.card) h0.le)
    linarith only [hh,h7,h8,mul_nonneg (show 0≤(u.card:ℤ)+2 by positivity) (mul_nonneg hpd.le h0.le)]

#print axioms State23.floor24
end OeisA245212
