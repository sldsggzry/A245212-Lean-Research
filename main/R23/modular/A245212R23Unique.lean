import A245212Radical22
import A245212R23Forced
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


theorem Block22.nonneg23 (v:Block22 s e x) {i j:ℕ} (hi:i∈s) (hj:j∈s) (hij:i≠j)
    (ht:2≤t) (hb:i≤e j+1) :
    c22 s x*∏ z∈s.erase i,y22 e z ≤ gain23 s e x t i := by
  have hh:c22 s x≤core22 s e x i:=
    le_of_not_gt (fun h=>(v.bad hj hi hij.symm h).not_ge hb)
  have hg:=mul_le_mul_of_nonneg_right (show (2:ℤ)≤t by exact_mod_cast ht) (v.core i hi).le
  exact mul_le_mul_of_nonneg_right (by omega) (prod_pos (v.rest hi).py).le

theorem Block22.pair23 (v:Block22 s e x) {i j:ℕ} (hi:i∈s) (hj:j∈s) (hij:i≠j)
    (ht:2≤t) {q:ℕ} (hq:∀ z∈s,z≤q) (hb:q≤e j+1) :
    0≤gain23 s e x t i+gain23 s e x t j := by
  have hgi:=v.nonneg23 hi hj hij ht ((hq i hi).trans hb)
  have hge:0≤gain23 s e x t i:=(mul_pos v.pc (prod_pos (v.rest hi).py)).le.trans hgi
  by_cases hh:c22 s x≤core22 s e x j
  · have h0:=le_mul_of_one_le_left (v.core j hj).le (show 1≤(t:ℤ) by omega)
    exact add_nonneg hge (mul_nonneg (sub_nonneg.mpr (hh.trans h0)) (prod_pos (v.rest hj).py).le)
  have hji:=v.bad hi hj hij (lt_of_not_ge hh)
  have hy:2*y22 e i ≤ y22 e j:=by
    unfold y22
    have hq1:0<q:=(v.hp j hj).pos.trans_le (hq j hj)
    have hj3:3≤j:=by have:=v.he i hi;omega
    have h0:2*i^(e i+1)≤ i^(e i+1+1):=by
      rw [pow_succ' i (e i+1)]; exact Nat.mul_le_mul_right _ (v.hp i hi).two_le
    exact_mod_cast h0.trans ((Nat.pow_le_pow_left (hq i hi) (e i+1+1)).trans
      ((Nat.pow_le_pow_right hq1 hji).trans ((exchange21 hj3 (hq j hj)).trans
        (Nat.pow_le_pow_right (v.hp j hj).pos hb))))
  have hcomp:2*∏ t∈s.erase j,y22 e t ≤ ∏ t∈s.erase i,y22 e t:=by
    apply le_of_mul_le_mul_left _ (v.py i hi)
    rw [←mul_assoc,mul_comm (y22 e i) 2]
    exact (mul_le_mul_of_nonneg_right hy (prod_pos (v.rest hj).py).le).trans
      (by rw [mul_prod_erase _ _ hi,mul_prod_erase _ _ hj])
  have hr:=mul_le_mul_of_nonneg_left hcomp v.pc.le

  have hs':=mul_nonneg (mul_nonneg (Int.natCast_nonneg t) (v.core j hj).le) (prod_pos (v.rest hj).py).le
  have hpos:=mul_pos v.pc (prod_pos (v.rest hj).py)
  unfold gain23 at *
  linarith only [hr,hgi,hs',hpos]

theorem Block22.bad23 (v:Block22 s e x) (hr:0<res23 s e x t) (hz:z23 s e x t=0)
    (ht:2≤t) :
    ∃ q, s={q} ∧ q∣e q+1 ∧ (t:ℤ)*F x < b22 q*S x := by
  have hg:=v.tangent23 hr hz
  obtain ⟨i,hi,hn⟩:∃ i∈s,gain23 s e x t i<0:=by
    by_contra! h;exact hg.not_ge (sum_nonneg h)
  have hl:(t:ℤ)*core22 s e x i<c22 s x:=by
    by_contra! h
    exact hn.not_ge (mul_nonneg (sub_nonneg.mpr h) (prod_pos (v.rest hi).py).le)
  have hs:s.Nonempty:=⟨i,hi⟩
  let q:=s.max' hs
  have hq:q∈s:=max'_mem s hs
  have hb:∀ z∈s,z≤q:=fun z hz=>le_max' s z hz
  have hi':t< i:=by
    by_contra! h
    have h0:=mul_le_mul_of_nonneg_left (v.rest hi).ub (mul_nonneg (Int.natCast_nonneg t) v.pk.le)
    have h1:=mul_le_mul (fs5 v.hx) (show b22 i≤(t:ℤ) by unfold b22;omega)
      (v.pb i hi).le (f5_pos v.hx).le
    have h2:=mul_le_mul_of_nonneg_right h1 (mul_nonneg (Int.natCast_nonneg (rad22 s))
      (prod_pos (v.rest hi).pb).le)
    unfold core22 c22 k22 at hl
    rw [←mul_prod_erase s b22 hi] at hl
    unfold k22 at h0
    linarith only [hl,h0,h2]
  have h3:3≤q:=by have:=hb i hi;omega
  rcases v.force23 hq h3 hb hz with htq|hxq|⟨j,hj,hd⟩
  · have:=Nat.le_of_dvd (by omega:0<t) htq;have:=hb i hi;omega
  · exact (hn.not_ge ((v.forceTau hq hb hxq i hi).le.trans (v.inc23 (by omega) i hi))).elim
  have hmax:=Nat.le_of_dvd (Nat.succ_pos _) hd
  by_cases hm:1<s.card
  · obtain ⟨k,hk,hkj⟩:=exists_mem_ne hm j
    have hu:∀ z∈s.erase j,0≤gain23 s e x t z:=by
      intro z hz
      obtain ⟨hzj,hz⟩:=mem_erase.mp hz
      exact (mul_pos v.pc (prod_pos (v.rest hz).py)).le.trans
        (v.nonneg23 hz hj hzj ht ((hb z hz).trans hmax))
    have hh:=single_le_sum hu (mem_erase.mpr ⟨hkj,hk⟩)
    rw [←sum_erase_add s _ hj] at hg
    exact (hg.not_ge ((v.pair23 hk hj hkj ht hb hmax).trans (add_le_add_left hh _))).elim
  have hs':s={q}:=eq_singleton_iff_unique_mem.mpr
    ⟨hq,fun z hz=>card_le_one_iff.mp (by omega:s.card≤1) hz hq⟩
  have hjq:=card_le_one_iff.mp (by omega:s.card≤1) hj hq
  have hiq:=card_le_one_iff.mp (by omega:s.card≤1) hi hq
  rw [hjq] at hd
  rw [hiq,hs'] at hl
  simp only [core22,c22,k22,erase_singleton,prod_empty,mul_one,prod_singleton,rad22] at hl
  refine ⟨q,hs',hd,?_⟩
  apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg q)
  linarith only [hl]

#print axioms Block22.nonneg23
#print axioms Block22.pair23
#print axioms Block22.bad23
end OeisA245212
