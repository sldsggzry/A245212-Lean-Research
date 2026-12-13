import A245212R14All
import A245212R15Bad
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

theorem totalRise15 {L : Finset ℕ} {m r : ℕ} {u v : ℕ → ℚ} {S : ℚ}
    (hm : m∈L) (hr : 3≤r) (hL : L.card≤r) (hS : 0<S)
    (hu : ∀ i ∈ L, 0<u i) (hv : ∀ i ∈ L, 0≤v i)
    (ha : ∀ i ∈ L, 5/4*S≤v i ∨ 8*(r:ℚ)*u i<u m) :
    0<∑ i ∈ L, u i*(v i-S) := by
  have hr' : (3:ℚ)≤r := by exact_mod_cast hr
  have h0 : (0:ℚ)<8*r := by linarith
  have hum := hu _ hm
  have h1 : 5/4*S≤v m := (ha _ hm).resolve_right (by
    have := mul_le_mul_of_nonneg_right (by linarith : (1:ℚ)≤8*r) hum.le
    linarith)
  have hlarge : 2*(r:ℚ)*(u m*S)≤8*(r:ℚ)*(u m*(v m-S)) := by
    nlinarith only [mul_le_mul_of_nonneg_left h1 (mul_pos h0 hum).le]
  have hpiece (i) (hi : i∈L.erase m) : -(u m*S) ≤ 8*(r:ℚ)*(u i*(v i-S)) := by
    have hh:=Finset.mem_of_mem_erase hi
    rcases ha i hh with h|h
    · exact (neg_nonpos.mpr (mul_pos hum hS).le).trans (mul_nonneg h0.le
        (mul_nonneg (hu i hh).le (by linarith)))
    · have ha' := mul_nonneg (mul_pos h0 (hu i hh)).le (hv i hh)
      nlinarith only [ha',mul_le_mul_of_nonneg_right h.le hS.le]
  have hsum := Finset.sum_le_sum hpiece
  rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at hsum
  have hc : ((L.erase m).card:ℚ)≤r := by
    exact_mod_cast (le_trans (Finset.card_le_card (Finset.erase_subset m L)) hL)
  have hp := mul_pos (by linarith : (0:ℚ)<r) (mul_pos hum hS)
  rw [← Finset.add_sum_erase L (fun i => u i*(v i-S)) hm]
  apply pos_of_mul_pos_right _ h0.le
  nlinarith only [hsum,hlarge,hp,mul_le_mul_of_nonneg_right hc (mul_pos hum hS).le]

theorem Cut15.multiple {s h B T R} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hR : step15 s.card≤R) (hT : T=B^R)
    (hm : 2≤(locks15 s h B T).card) (he : join15 one15 s (app15 B T h)=2) :
    2<join15 one15 s (full15 h) := by
  let L:=locks15 s h B T
  let w:=app15 B T h
  have hL0 : L.Nonempty := Finset.card_pos.mp (by change 2≤L.card at hm;omega)
  obtain ⟨m,hm',hmin⟩:=Finset.exists_min_image L (fun i => i^(h i)) hL0
  have hL : L.card≤s.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hS : 0<ss15 s w := ss_pos15 (fun i hi => (c.basic hi).1)
  have hu (i) (hi : i∈L) : 0<u15 i (h i) := by
    obtain ⟨hq,hh⟩:=c.val _ (memLocks15.mp hi).1
    exact (ubounds15 hq.two_le hh).1
  have hv (i) (hi : i∈L) : 0≤rise15 one15 s w i := by
    have his := (memLocks15.mp hi).1
    have hpos : 0<ff15 (s.erase i) w := ff_pos15
      (fun _ hj => (c.basic (Finset.mem_of_mem_erase hj)).1)
    have hi' : (0:ℚ) < (i:ℚ)-1 := sub_pos.mpr (by exact_mod_cast (c.val _ his).1.one_lt)
    exact (mul_pos (div_pos (mul_pos zero_lt_one hpos) hi') (c.basic his).1.2.2.1).le
  have ha := totalRise15 hm' hr hL hS hu hv
    (fun i hi => c.alt hr hR hT hi hm hm' hmin he)
  have hg := (c.gain (C:=one15) zero_le_one zero_lt_one).trans
    (c.midLe (C:=one15) zero_le_one zero_lt_one).1
  rw [he] at hg
  simp only [gain15,show one15.s=1 from rfl,one_mul] at hg
  exact (lt_add_of_pos_right 2 ha).trans_le hg
#print axioms totalRise15
#print axioms Cut15.multiple
end OeisA245212
