import A245212R14All
import A245212R15Tangent
import A245212R15Powers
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

theorem ff_pos15 {s : Finset ℕ} {w : ℕ → W15} (ht : ∀ p ∈ s, tight15 (w p)) :
    0<ff15 s w := Finset.prod_pos (fun i hi => zero_lt_one.trans_le (ht i hi).1)

theorem ss_pos15 {s : Finset ℕ} {w : ℕ → W15} (ht : ∀ p ∈ s, tight15 (w p)) :
    0<ss15 s w := Finset.prod_pos (fun i hi => (ht i hi).2.2.1)

theorem ff_ge_ss15 {s : Finset ℕ} {w : ℕ → W15} (ht : ∀ p ∈ s, tight15 (w p)) :
    ss15 s w≤ff15 s w := Finset.prod_le_prod
      (fun i hi => (ht i hi).2.2.1.le) (fun i hi => (ht i hi).2.2.2.trans (ht i hi).1)

theorem ff_erase15 {s : Finset ℕ} {w : ℕ → W15} {p : ℕ} (hp : p∈s) :
    ff15 s w=(w p).f*ff15 (s.erase p) w := (Finset.mul_prod_erase _ (fun i => (w i).f) hp).symm

theorem ss_erase15 {s : Finset ℕ} {w : ℕ → W15} {p : ℕ} (hp : p∈s) :
    ss15 s w=(w p).s*ss15 (s.erase p) w := (Finset.mul_prod_erase _ (fun i => (w i).s) hp).symm

theorem ratio_insert15 {s : Finset ℕ} {w : ℕ → W15} {p : ℕ}
    (hp : p∈s) {r t : ℚ} (hs : 0<(w p).s) (hr : r*(w p).s≤(w p).f) (hr' : 0≤r)
    (hf : 0<ff15 (s.erase p) w) (ht : t*ss15 (s.erase p) w≤ff15 (s.erase p) w) :
    t*r*ss15 s w ≤ ff15 s w := by
  rw [ss_erase15 hp,ff_erase15 hp,show t*r*((w p).s*ss15 (s.erase p) w) =
    (r*(w p).s)*(t*ss15 (s.erase p) w) by ring]
  exact (mul_le_mul_of_nonneg_left ht (mul_nonneg hr' hs.le)).trans (mul_le_mul_of_nonneg_right hr hf.le)

theorem ratio_piece15 {s : Finset ℕ} {w : ℕ → W15} {p : ℕ} {r : ℚ}
    (ht : ∀ i ∈ s, tight15 (w i)) (hp : p∈s) (hr : r*(w p).s≤(w p).f) (hr' : 0≤r) :
    r*ss15 s w ≤ ff15 s w := by
  have h := fun i (hi : i∈s.erase p) => ht i (Finset.mem_of_mem_erase hi)
  simpa only [one_mul] using ratio_insert15 hp (ht p hp).2.2.1 hr hr'
    (ff_pos15 h) (t:=1) (by rw [one_mul];exact ff_ge_ss15 h)

theorem Cut15.double_ratio {s h B T i q} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hi : i∈s) (hq : q∈s) (hne : q≠i) :
    3/2*((h q:ℚ)-1)*ss15 (s.erase i) (app15 B T h) ≤ ff15 (s.erase i) (app15 B T h) := by
  have hq' : q∈s.erase i := Finset.mem_erase.mpr ⟨hne,hq⟩
  let t:=(s.erase i).erase q
  have hcard : 0<t.card := by
    rw [show t=(s.erase i).erase q by rfl,Finset.card_erase_of_mem hq',Finset.card_erase_of_mem hi]
    omega
  obtain ⟨j,hj⟩:=Finset.card_pos.mp hcard
  have hm := fun a (ha:a∈t) => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
  have ht := fun a (ha:a∈t) => (c.basic (hm a ha)).1
  have h2 : (2:ℚ)≤h q := by exact_mod_cast (c.val q hq).2
  exact ratio_insert15 hq' (c.basic hq).1.2.2.1 (c.basic hq).2.1.2 (by linarith)
    (ff_pos15 ht) (ratio_piece15 ht hj (c.basic (hm j hj)).2.1.1 (by norm_num))

theorem Cut15.large_gain {s h B T i q} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hi : i∈s) (hq : q∈s) (hne : q≠i) (hl : 5*i+1≤6*h q) :
    5/4 * ss15 s (app15 B T h) ≤ rise15 one15 s (app15 B T h) i := by
  let w := app15 B T h
  have ht : (0:ℚ) < (i:ℚ)-1 := sub_pos.mpr (by exact_mod_cast (c.val i hi).1.one_lt)
  have hs : 0<ss15 (s.erase i) w := ss_pos15
    (fun a ha => (c.basic (Finset.mem_of_mem_erase ha)).1)
  have hm : (5:ℚ)*i+1≤6*h q := by exact_mod_cast hl
  have he : 5/4*ss15 (s.erase i) w ≤ ff15 (s.erase i) w/(i-1:ℚ) := by
    rw [le_div_iff₀ ht]
    apply le_trans _ (c.double_ratio hr hi hq hne)
    change 5/4*ss15 (s.erase i) w*(i-1:ℚ) ≤ 3/2*((h q:ℚ)-1)*ss15 (s.erase i) w
    nlinarith
  rw [ss_erase15 hi,rise15,show one15.f=1 from rfl,one_mul,mul_left_comm]
  rw [mul_comm (ff15 _ _ / _)]
  exact mul_le_mul_of_nonneg_left he (c.basic hi).1.2.2.1.le
#print axioms ff_pos15
#print axioms ss_pos15
#print axioms ff_ge_ss15
#print axioms ff_erase15
#print axioms ss_erase15
#print axioms ratio_insert15
#print axioms ratio_piece15
#print axioms Cut15.double_ratio
#print axioms Cut15.large_gain
end OeisA245212
