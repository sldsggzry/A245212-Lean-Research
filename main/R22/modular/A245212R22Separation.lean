import A245212Box21
import A245212R22Nozero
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

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem Block22.radLe (v:Block22 s e x) : rad22 s≤tot22 s*tau22 s e := by
  rw [tot22,tau22,←prod_mul_distrib]
  refine prod_le_prod (fun _ _=>Nat.zero_le _) ?_
  intro i hi
  have h:=(v.hp i hi).two_le
  exact (show i≤(i-1)*2 by omega).trans (Nat.mul_le_mul_left _ (by have:=v.he i hi;omega))

theorem Block22.cLe (v:Block22 s e x) : c22 s x≤d22 s e x := by
  have h1:=(s5_pos v.hx).le
  have h2:=mul_le_mul_of_nonneg_right (show (rad22 s:ℤ)≤(tot22 s:ℤ)*tau22 s e
    by exact_mod_cast v.radLe) h1
  have h3:=mul_le_mul_of_nonneg_left (S_le_P x)
    (show 0≤(tot22 s:ℤ)*tau22 s e by positivity)
  have h4:=mul_le_mul_of_nonneg_right (h2.trans h3) (Int.natCast_nonneg (tot22 s))
  unfold c22 d22
  rw [←v.tot]
  linarith only [h4,show 0≤P x*(tot22 s:ℤ)^2*tau22 s e by have:=p5_pos v.hx;positivity]

theorem Block22.min (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ)) (hz:z22 s e x≠0)
    {m:ℤ} (hm:0≤m) (hy:∀ i∈s,m≤y22 e i) :
    m ≤ (s.card:ℤ)*d22 s e x := by
  have hpa:∀ i∈s, 0≤w22 e i:=fun i hi=>((v.py i hi).trans_le (v.pw i hi)).le
  have hpb:∀ i∈s, 0≤y22 e i-1:=fun i hi=>by have:=v.py i hi;omega
  have hu:∏ i∈s,w22 e i=(∏ i∈s,u22 e i)*∏ i∈s,y22 e i:=prod_mul_distrib
  have h0:=prod_pos v.py
  have h1:=v.cancel ha
  have h2:=mul_nonneg v.pc.le (prod_nonneg hpb)
  apply le_of_mul_le_mul_right _ h0
  unfold z22 at hz
  rcases lt_or_gt_of_ne hz with hn|hn
  · have he:=mul_le_mul_of_nonneg_right (show k22 s x*∏ i∈s,u22 e i+c22 s x+1≤d22 s e x
      by omega) h0.le
    have h3:=mul_le_mul_of_nonneg_left (tangent22 hpa).2 v.pk.le
    rw [hu] at h3
    have h4:=mul_le_mul_of_nonneg_left (prod_le_prod hpb
      (fun i _=>show y22 e i-1≤y22 e i by omega)) v.pc.le
    have h5:∏ i∈s,y22 e i≤k22 s x * slope22 s (fun i=>w22 e i+1):=by
      linarith only [he,h1,h3,h4]
    have hh:=mul_le_mul_of_nonneg_left h5 hm
    have h6:=scale_slope22 (s:=s) (w:=fun i=>w22 e i+1) (M:=m)
      (fun i hi=>by have:=hpa i hi;omega) (fun i hi=>by have:=hy i hi;have:=v.pw i hi;omega)
    have h7:=mul_le_mul_of_nonneg_left h6 v.pk.le
    have h8:=mul_le_mul_of_nonneg_left (show k22 s x*∏ i∈s,(w22 e i+1)≤d22 s e x*∏ i∈s,y22 e i
      by linarith only [h1,h2]) (Int.natCast_nonneg s.card)
    linarith only [hh,h7,h8]
  · have he:=mul_le_mul_of_nonneg_right (show d22 s e x+1≤k22 s x*∏ i∈s,u22 e i+c22 s x
      by omega) h0.le
    have h3:=mul_le_mul_of_nonneg_left (prod_le_prod hpa
      (fun i _=>show w22 e i≤w22 e i+1 by omega)) v.pk.le
    rw [hu] at h3
    have h4:=(tangent22 hpb).2
    simp only [sub_add_cancel] at h4
    have h5:∏ i∈s,y22 e i≤c22 s x*slope22 s (y22 e):=by
      linarith only [he,h1,h3,mul_le_mul_of_nonneg_left h4 v.pc.le]
    have hh:=mul_le_mul_of_nonneg_left h5 hm
    have h6:=scale_slope22 (fun i hi=>(v.py i hi).le) hy
    have h7:=mul_le_mul_of_nonneg_left h6 v.pc.le
    have h8:=mul_le_mul_of_nonneg_right v.cLe
      (mul_nonneg (Int.natCast_nonneg s.card) h0.le)
    linarith only [hh,h7,h8]

#print axioms Block22.radLe
#print axioms Block22.cLe
#print axioms Block22.min
end OeisA245212
