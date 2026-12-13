import A245212Box21
import A245212R22Tangent
import A245212R22Boost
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


theorem Block22.swap (v:Block22 s e x) {i j:ℕ} (hi:i∈s) (hj:j∈s) (hij:i≠j)
    {t:ℕ} (ht:t∈s) (hti:t≠i) (htj:t≠j) (hto:3≤t) {q:ℕ} (hq:∀ t∈s,t≤q) (hb:q≤e j+1) :
    0<gain22 s e x i+gain22 s e x j := by
  have hg:=v.good hi hj hij ht hti htj hto ((hq i hi).trans hb)
  have hgi:=mul_le_mul_of_nonneg_right
    (show c22 s x ≤ 2*(core22 s e x i - c22 s x) by omega) (prod_pos (v.rest hi).py).le
  unfold gain22
  by_cases hh:c22 s x≤core22 s e x j
  · exact add_pos_of_pos_of_nonneg (mul_pos (by have:=v.pc;omega) (prod_pos (v.rest hi).py))
      (mul_nonneg (sub_nonneg.mpr hh) (prod_pos (v.rest hj).py).le)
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
  have hs':=mul_pos (v.core j hj) (prod_pos (v.rest hj).py)
  linarith only [hr,hgi,hs']

theorem Block22.forceIndex (v:Block22 s e x) {j:ℕ} (hj:j∈s)
    (hs:3≤s.card) {q:ℕ} (hq:∀ t∈s,t≤q) (hb:q≤e j+1) :
    0<∑ i∈s,gain22 s e x i := by
  have htwo:1<(s.erase j).card:=by rw [card_erase_of_mem hj];omega
  obtain ⟨t,ht,ht2⟩:=exists_mem_ne htwo 2
  obtain ⟨i,hi,hit⟩:=exists_mem_ne htwo t
  obtain ⟨htj,ht⟩:=mem_erase.mp ht
  obtain ⟨hij,hi⟩:=mem_erase.mp hi
  have hto:3≤t:=by have:=(v.hp t ht).two_le;omega
  have hu:∀ t∈s.erase j,0≤gain22 s e x t:=by
    intro t ht
    obtain ⟨htj,ht⟩:=mem_erase.mp ht
    have hh:c22 s x≤core22 s e x t:=le_of_not_gt (fun h=>
      (v.bad hj ht htj.symm h).not_ge ((hq t ht).trans hb))
    exact mul_nonneg (sub_nonneg.mpr hh) (prod_pos (v.rest ht).py).le
  have hr:=single_le_sum hu (mem_erase.mpr ⟨hij,hi⟩)
  rw [←sum_erase_add s _ hj]
  exact (v.swap hi hj hij ht hit.symm htj hto hq hb).trans_le (add_le_add_left hr _)

theorem Block22.notzero (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    (hs:3≤s.card) :
    z22 s e x≠0 := by
  intro hz
  have hn:s.Nonempty:=card_pos.mp (by omega)
  let q:=s.max' hn
  have hq:q∈s:=max'_mem s hn
  have hb:∀ t∈s,t≤q:=fun t ht=>le_max' s t ht
  have h3:3≤q:=by
    obtain ⟨i,hi,hneq⟩:=exists_mem_ne (by omega:1<s.card) q
    have:=(v.hp i hi).two_le;have:=hb i hi;omega
  apply (v.tangent ha hz).not_gt
  rcases v.force hq h3 hb hz with h|⟨j,hj,h⟩
  · exact sum_pos (v.forceTau hq hb h) hn
  · exact v.forceIndex hj hs hb h

#print axioms Block22.swap
#print axioms Block22.forceIndex
#print axioms Block22.notzero
end OeisA245212
