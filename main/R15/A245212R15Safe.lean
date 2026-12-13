import A245212R14All
import A245212R15Large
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

theorem Cut15.positive {s h B T q} {C : W15} (c : Cut15 s h B T) (hc : 0<C.f) (_hd : 0<C.s)
    (hq : q∈locks15 s h B T) (hb : ((q:ℚ)-1)*C.s<C.f) :
    0<gain15 C s (app15 B T h) h q := by
  let w:=app15 B T h
  have hqs := (memLocks15.mp hq).1
  have hq' := (c.val _ hqs).1
  have hu := (ubounds15 hq'.two_le (c.val _ hqs).2).1
  have hdq : (0:ℚ)<q-1 := sub_pos.mpr (by exact_mod_cast hq'.one_lt)
  have he := fun i (hi : i∈s.erase q) => (c.basic (Finset.mem_of_mem_erase hi)).1
  have hs0 := ss_pos15 he
  have hs := ff_ge_ss15 he
  have hlt : C.s * ss15 (s.erase q) w < C.f * ff15 (s.erase q) w / (q-1:ℚ) := by
    rw [lt_div_iff₀ hdq,mul_comm _ ((q:ℚ)-1),←mul_assoc]
    exact (mul_lt_mul_of_pos_right hb hs0).trans_le (mul_le_mul_of_nonneg_left hs hc.le)
  rw [gain15,rise15,ss_erase15 hqs,mul_left_comm C.s,mul_comm ((app15 B T h q).s)]
  exact mul_pos hu (sub_pos.mpr (mul_lt_mul_of_pos_right hlt (c.basic hqs).1.2.2.1))

theorem Cut15.safe {s h B T} {C : W15} (c : Cut15 s h B T) (hc : 0<C.f) (hd : 0<C.s)
    (hb : ∀ q ∈ locks15 s h B T, ((q:ℚ)-1)*C.s<C.f)
    (he : join15 C s (app15 B T h)=2) (ha : join15 C s (full15 h)=2) :
    ∀ i ∈ s, i^(h i)≤B := by
  have hpos := fun i (hi : i∈locks15 s h B T) => c.positive hc hd hi (hb _ hi)
  have hn := Finset.sum_nonneg (fun i hi => (hpos i hi).le)
  have hg := c.gain hc.le hd
  obtain ⟨hle,hlt⟩:=c.midLe hc.le hd
  rw [he] at hg
  rw [ha] at hle hlt
  intro i hi
  rcases (c.sep i hi).2 with hsmall|hbig
  · exact hsmall
  by_cases hfar : B < i
  · linarith only [hg,hn,hlt ⟨i,hi,hfar⟩]
  have hL : i∈locks15 s h B T := memLocks15.mpr ⟨hi,le_of_not_gt hfar,hbig⟩
  have hpositive := Finset.sum_pos hpos ⟨i,hL⟩
  linarith only [hg,hle,hpositive]

theorem Core15.local_ratio {s h p H t} (v : Core15 s h p H t) :
    0<(core15 p H t).f ∧ 0<(core15 p H t).s ∧
    ((H:ℚ)-1)*(core15 p H t).s < (core15 p H t).f := by
  have hp:=v.base
  have hh:=v.large
  have ht:=v.tpos
  have ht1 : (1:ℚ)≤t := by exact_mod_cast ht
  have hH : (3:ℚ)≤H := by exact_mod_cast (by omega : 3≤H)
  have hp' : (3:ℚ)≤p := by exact_mod_cast hp
  obtain ⟨hw,he,_⟩:=satBounds15 (show 2≤p by omega) (show 2≤H by omega)
  have hss : 0<B15 p H := hw.2.2.1
  have hd : 1/((p:ℚ)-1)<1 := (div_lt_iff₀ (by linarith : (0:ℚ)<p-1)).mpr (by linarith)
  refine ⟨zero_lt_one.trans_le hw.1,div_pos hss (by linarith : (0:ℚ)<t),?_⟩
  change ((H:ℚ)-1)*(B15 p H / t)<A15 p H
  rw [he]
  exact (mul_le_mul_of_nonneg_left (div_le_self hss.le ht1) (by linarith : (0:ℚ)≤H-1)).trans_lt
    (mul_lt_mul_of_pos_right (by linarith) hss)

theorem Core15.second {s h p H t B T R} (v : Core15 s h p H t)
    (c : Cut15 s h B T) (hr : step15 s.card≤R) (ht : T=B^R)
    (hpp : sep15 B T p) (hh : sep15 B T H) :
    H≤B ∧ ∀ i ∈ s, i^(h i)≤B := by
  have hH := hh.resolve_right (fun hbig => v.high_false c hr ht hpp hbig)
  have hp:=v.base
  have hh':=v.large
  have ht':=v.tpos
  have htp:=v.tsmall
  have ha := v.admiss hH
  have he := c.freeze ha hr ht (by rw [v.resonance,sub_self,abs_zero];have := c.tpos;positivity)
  obtain ⟨hf,hs,hstrict⟩:=v.local_ratio
  refine ⟨hH,c.safe hf hs ?_ he v.resonance⟩
  intro i hi
  obtain ⟨q,hq,hmax⟩:=Finset.exists_max_image (locks15 s h B T) id ⟨i,hi⟩
  have hqH : q≤H := by
    by_contra! hlarge
    have hpr := (c.val _ (memLocks15.mp hq).1).1
    rcases c.force ha.2.2.2.2.1 hq hmax he with hd|hd|⟨j,hj,hd⟩
    · have := Nat.le_of_dvd (by decide : 0<2) hd;omega
    · change q ∣ H*(p-1)^2*t at hd
      rw [hpr.dvd_mul,hpr.dvd_mul] at hd
      rcases hd with (h|h)|h
      · have := Nat.le_of_dvd (by omega : 0<H) h;omega
      · have := Nat.le_of_dvd (by omega : 0<p-1) (hpr.dvd_of_dvd_pow h);omega
      · have := Nat.le_of_dvd ht' h;omega
    · have hj' := (v.val _ hj).2
      have := Nat.le_of_dvd (by omega : 0<h j) hd
      have := v.small j hj
      omega
  have hiH : (i:ℚ)≤H := by exact_mod_cast le_trans (show i≤q from hmax i hi) hqH
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hiH 1) hs.le).trans_lt hstrict
#print axioms Cut15.positive
#print axioms Cut15.safe
#print axioms Core15.local_ratio
#print axioms Core15.second
end OeisA245212
