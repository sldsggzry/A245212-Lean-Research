import A245212Box21
import A245212R22Force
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


theorem Block22.boost (v:Block22 s e x) (hp:p∈s) {a:ℤ}
    (hu:a * ∏ i∈s.erase p,b22 i≤ ∏ i∈s.erase p,u22 e i) :
    (e p:ℤ)*a*∏ i∈s,b22 i ≤ ∏ i∈s,u22 e i := by
  rw [←mul_prod_erase s b22 hp,←mul_prod_erase s (u22 e) hp]
  have h1:=mul_le_mul_of_nonneg_left hu (mul_nonneg (v.pb p hp).le (Int.natCast_nonneg (e p)))
  have h2:=mul_le_mul_of_nonneg_right (v.pu p hp)
    (prod_pos (fun i hi=>((v.rest hp).pb i hi).trans_le ((v.rest hp).bu i hi))).le
  linarith only [h1,h2]

theorem Block22.singleBoost (v:Block22 s e x) (hp:p∈s) :
    (e p:ℤ)*∏ i∈s,b22 i ≤ ∏ i∈s,u22 e i := by
  simpa using v.boost hp (a:=1) (by simpa using (v.rest hp).ub)

theorem Block22.crux (v:Block22 s e x) (hp:p∈s) {a:ℤ}
    (hu:a*b22 p * ∏ i∈s.erase p,b22 i ≤ ∏ i∈s.erase p,u22 e i) :
    a*c22 s x≤core22 s e x p := by
  unfold core22 c22 k22
  rw [←mul_prod_erase s b22 hp]
  have h1:=mul_le_mul_of_nonneg_left hu
    (mul_nonneg (Int.natCast_nonneg (rad22 s)) (s5_pos v.hx).le)
  have h2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fs5 v.hx)
    (Int.natCast_nonneg (rad22 s)))
    (prod_pos (fun i hi=>((v.rest hp).pb i hi).trans_le ((v.rest hp).bu i hi))).le
  linarith only [h1,h2]

theorem Block22.bad (v:Block22 s e x) {i j:ℕ} (hi:i∈s) (hj:j∈s) (hij:i≠j)
    (h:core22 s e x j<c22 s x) : e i+1<j := by
  by_contra! hn
  have hu:=(v.rest hj).singleBoost (mem_erase.mpr ⟨hij,hi⟩)
  have ht:=v.crux hj (a:=1) ((mul_le_mul_of_nonneg_right
    (show 1*b22 j ≤ (e i:ℤ) by unfold b22;omega) (prod_pos (v.rest hj).pb).le).trans hu)
  linarith only [h,ht]

theorem Block22.oddBoost (v:Block22 s e x) (hp:p∈s) (ho:3≤p) :
    3 * ∏ i∈s,b22 i ≤ 2*∏ i∈s,u22 e i := by
  have hk:b22 p≤b22 p*(e p:ℤ) :=le_mul_of_one_le_right (v.pb p hp).le (by have:=v.he p hp;omega)
  have hb:2≤b22 p:=by unfold b22;omega
  have hl:3*b22 p≤2*u22 e p:=by unfold u22;linarith only [hk,hb]
  rw [←mul_prod_erase s b22 hp,←mul_prod_erase s (u22 e) hp]
  have h1:=mul_le_mul_of_nonneg_right hl (prod_pos (v.rest hp).pb).le
  have h2:=mul_le_mul_of_nonneg_left (v.rest hp).ub ((v.pb p hp).le.trans (v.bu p hp))
  linarith only [h1,h2]

theorem Block22.good (v:Block22 s e x) {i j t:ℕ} (hi:i∈s) (hj:j∈s) (hij:i≠j)
    (ht:t∈s) (hti:t≠i) (htj:t≠j) (hto:3≤t) (hb:i≤e j+1) :
    3*c22 s x≤2*core22 s e x i := by
  have hj':j∈s.erase i:=mem_erase.mpr ⟨hij.symm,hj⟩
  have r:=(v.rest hi).rest hj'
  have h1:=r.oddBoost (mem_erase.mpr ⟨htj,mem_erase.mpr ⟨hti,ht⟩⟩) hto
  have h2:b22 i*b22 j≤u22 e j:=
    (mul_le_mul_of_nonneg_right (show b22 i≤(e j:ℤ) by unfold b22;omega) (v.pb j hj).le).trans
      (by rw [mul_comm];exact v.pu j hj)
  have h3:3*b22 i * ∏ k∈s.erase i,b22 k ≤ 2*∏ k∈s.erase i,u22 e k:=by
    rw [←mul_prod_erase (s.erase i) b22 hj',←mul_prod_erase (s.erase i) (u22 e) hj']
    have h4:=mul_le_mul_of_nonneg_left h1 (mul_nonneg (v.pb i hi).le (v.pb j hj).le)
    have h5:=mul_le_mul_of_nonneg_right h2
      (prod_pos (fun k hk=>(r.pb k hk).trans_le (r.bu k hk))).le
    linarith only [h4,h5]
  unfold core22 c22 k22
  rw [←mul_prod_erase s b22 hi]
  have h4:=mul_le_mul_of_nonneg_left h3
    (mul_nonneg (Int.natCast_nonneg (rad22 s)) (s5_pos v.hx).le)
  have h5:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fs5 v.hx)
    (Int.natCast_nonneg (rad22 s)))
    (prod_pos (fun k hk=>((v.rest hi).pb k hk).trans_le ((v.rest hi).bu k hk))).le
  linarith only [h4,h5]

#print axioms Block22.boost
#print axioms Block22.singleBoost
#print axioms Block22.crux
#print axioms Block22.bad
#print axioms Block22.oddBoost
#print axioms Block22.good
end OeisA245212
