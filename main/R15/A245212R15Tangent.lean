import A245212R14All
import A245212R15Forced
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

/-- A product dominates its tangent if all coordinates move in the
same direction. The downward case only requires nonnegative endpoints. -/
theorem tangent15 {s : Finset ℕ} {x y : ℕ → ℚ}
    (hx : ∀ i ∈ s, 0≤x i) (hy : ∀ i ∈ s, 0≤y i)
    (hs : (∀ i ∈ s, x i ≤ y i) ∨ (∀ i ∈ s, y i ≤ x i)) :
    (∏ j ∈ s, y j) + (∑ i ∈ s, (x i-y i)*(∏ j ∈ s.erase i, y j)) ≤ ∏ j ∈ s, x j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hx' := fun i (hi : i∈s) => hx i (Finset.mem_insert_of_mem hi)
    have hy' := fun i (hi : i∈s) => hy i (Finset.mem_insert_of_mem hi)
    have hp' := Finset.mem_insert_self p s
    have hs' : (∀ i ∈ s, x i ≤ y i) ∨ (∀ i ∈ s, y i ≤ x i) :=
      hs.imp (fun h i hi => h i (Finset.mem_insert_of_mem hi))
        (fun h i hi => h i (Finset.mem_insert_of_mem hi))
    have h1 := mul_le_mul_of_nonneg_left (ih hx' hy' hs') (hy p hp')
    have h2 : (x p-y p)*(∏ j ∈ s, y j) ≤ (x p-y p)*(∏ j ∈ s, x j) := by
      rcases hs with h|h
      · exact mul_le_mul_of_nonpos_left (Finset.prod_le_prod hx' (fun i hi => h i
          (Finset.mem_insert_of_mem hi))) (sub_nonpos.mpr (h p hp'))
      · exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod hy' (fun i hi => h i
          (Finset.mem_insert_of_mem hi))) (sub_nonneg.mpr (h p hp'))
    have he : (∑ i ∈ s, (x i-y i)*(∏ j ∈ (insert p s).erase i, y j)) =
        y p*(∑ i ∈ s, (x i-y i)*(∏ j ∈ s.erase i, y j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hn : i≠p := by rintro rfl;exact hp hi
      rw [Finset.erase_insert_of_ne hn.symm,Finset.prod_insert (fun h => hp (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.prod_insert hp,Finset.prod_insert hp,Finset.sum_insert hp,
      Finset.erase_insert hp,he]
    linarith only [h1,h2]

/-- Keep far primes at their lower endpoints, restore only high
powers on the near bases. -/
def mid15 (B : ℕ) (h : ℕ → ℕ) (p : ℕ) :=
  if B<p then far15 (h p) else full15 h p

def rise15 (C : W15) (s : Finset ℕ) (w : ℕ → W15) (p : ℕ) : ℚ :=
  ((C.f * ff15 (s.erase p) w) / ((p:ℚ)-1)) * (w p).s

def gain15 (C : W15) (s : Finset ℕ) (w : ℕ → W15) (h : ℕ → ℕ) (p : ℕ) : ℚ :=
  u15 p (h p) * (rise15 C s w p - C.s * ss15 s w)

theorem Cut15.mid {s h B T p} (c : Cut15 s h B T) (hp : p∈s) :
    tight15 (mid15 B h p) ∧ (mid15 B h p).f≤(full15 h p).f ∧
    (mid15 B h p).s≤(full15 h p).s ∧ (B<p → (mid15 B h p).s<(full15 h p).s) ∧
    (app15 B T h p).f≤(mid15 B h p).f ∧ (mid15 B h p).s≤(app15 B T h p).s := by
  obtain ⟨hq,hh⟩:=c.val p hp
  obtain ⟨ht,_,hA,_,hs,hb⟩:=exactBounds15 hq.two_le hh
  unfold mid15 app15
  split_ifs
  · exact ⟨(farTight15 hh).1,ht.1,hs.le,fun _ => hs,le_rfl,le_rfl⟩
  · exact ⟨ht,le_rfl,le_rfl,by omega,hA.le,hb.le⟩
  · exact ⟨ht,le_rfl,le_rfl,by omega,le_rfl,le_rfl⟩

theorem Cut15.midLe {s h B T} {C : W15} (c : Cut15 s h B T) (hc : 0≤C.f) (hd : 0<C.s) :
    join15 C s (mid15 B h)≤join15 C s (full15 h) ∧
    ((∃ p ∈ s, B<p) → join15 C s (mid15 B h)<join15 C s (full15 h)) := by
  have hf : ff15 s (mid15 B h)≤ff15 s (full15 h) :=
    Finset.prod_le_prod (fun _ hp => zero_le_one.trans (c.mid hp).1.1) (fun _ hp => (c.mid hp).2.1)
  have hs (i) (hi : i∈s) := (c.mid hi).1.2.2.1
  have hs' (i) (hi : i∈s) := (c.mid hi).2.2.1
  have hm := mul_le_mul_of_nonneg_left hf hc
  refine ⟨add_le_add hm (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun i hi => (hs i hi).le) hs') hd.le),?_⟩
  rintro ⟨i,hi,hb⟩
  exact add_lt_add_of_le_of_lt hm (mul_lt_mul_of_pos_left
    (Finset.prod_lt_prod hs hs' ⟨i,hi,(c.mid hi).2.2.2.1 hb⟩) hd)

theorem Cut15.gain {s h B T} {C : W15} (c : Cut15 s h B T) (hc : 0≤C.f) (hd : 0<C.s) :
    join15 C s (app15 B T h) +
      (∑ i ∈ locks15 s h B T, gain15 C s (app15 B T h) h i) ≤ join15 C s (mid15 B h) := by
  let w:=app15 B T h
  let v:=mid15 B h
  have hF := tangent15 (s:=s) (x:=fun i => (v i).f) (y:=fun i => (w i).f)
    (fun i hi => zero_le_one.trans (c.mid hi).1.1) (fun i hi => zero_le_one.trans (c.basic hi).1.1)
    (Or.inr (fun i hi => (c.mid hi).2.2.2.2.1))
  have hS := tangent15 (s:=s) (x:=fun i => (v i).s) (y:=fun i => (w i).s)
    (fun i hi => (c.mid hi).1.2.2.1.le) (fun i hi => (c.basic hi).1.2.2.1.le)
    (Or.inl (fun i hi => (c.mid hi).2.2.2.2.2))
  have ht := add_le_add (mul_le_mul_of_nonneg_left hF hc) (mul_le_mul_of_nonneg_left hS hd.le)
  rw [mul_add,mul_add,add_add_add_comm,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib] at ht
  refine le_trans (add_le_add le_rfl ?_) ht
  rw [locks15,Finset.sum_filter]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hL : i≤B ∧ T < i^h i
  · rw [if_pos hL,gain15,rise15,ss15,← Finset.mul_prod_erase _ (fun j => (app15 B T h j).s) hi]
    change u15 i (h i) * ((C.f * ff15 (s.erase i) w / (i-1:ℚ)) * (w i).s -
      C.s * ((w i).s * ss15 (s.erase i) w)) =
      C.f * (((v i).f-(w i).f)*ff15 (s.erase i) w) + C.s * (((v i).s-(w i).s)*ss15 (s.erase i) w)
    have hvi : v i=exact15 i (h i) := if_neg hL.1.not_gt
    have hwi : w i=sat15 i (h i) := c.app hL
    rw [hvi,hwi]
    simp only [exact15,sat15]
    ring
  · have he : v i=w i := by
      unfold v w mid15 app15
      split_ifs <;> first | rfl | omega
    rw [if_neg hL,he]
    simp
#print axioms tangent15
#print axioms Cut15.mid
#print axioms Cut15.midLe
#print axioms Cut15.gain
end OeisA245212
