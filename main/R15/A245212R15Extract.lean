import A245212R14All
import A245212R15Single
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

theorem Valid15.full {s h} (v : Valid15 s h) : ∀ i ∈ s, tight15 (full15 h i) :=
  fun _ hi => (exactBounds15 (v _ hi).1.two_le (v _ hi).2).1

theorem Cut15.extractCore {s h B T p} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hl : locks15 s h B T = {p}) (he : join15 one15 s (app15 B T h)=2)
    (hh : join15 one15 s (full15 h)=2) :
    ∃ x t, x⊆s ∧ Core15 x h p (h p) t := by
  let y:=s.erase p
  let x:=y.filter (fun i => i≤B)
  let z:=y.filter (fun i => ¬i≤B)
  let t:=∏ i ∈ z, h i
  let w:=app15 B T h
  have hpl : p∈locks15 s h B T := by simp [hl]
  obtain ⟨hp,hL⟩:=memLocks15.mp hpl
  obtain ⟨hp3,hph,hrest,hstrict⟩:=c.singleton_slope hr hl he hh
  have hxy : x⊆y := Finset.filter_subset _ _
  have hys : y⊆s := Finset.erase_subset _ _
  have hxs : x⊆s := hxy.trans hys
  have hx : Valid15 x h := fun _ hi => c.val _ (hxs hi)
  have hx' (i) (hi : i∈x) : w i=full15 h i := by
    obtain ⟨hiy,hiB⟩:=Finset.mem_filter.mp hi
    have hh' : ¬T < i^(h i) := by
      intro ht
      have ht' : i∈locks15 s h B T := memLocks15.mpr ⟨hys hiy,hiB,ht⟩
      rw [hl,Finset.mem_singleton] at ht'
      exact (Finset.mem_erase.mp hiy).1 ht'
    unfold w app15
    rw [if_neg hiB.not_gt,if_neg hh']
  have hz' (i) (hi : i∈z) : w i=far15 (h i) := by
    have hiB := lt_of_not_ge (Finset.mem_filter.mp hi).2
    unfold w app15
    rw [if_pos hiB]
  have ht : 0<t := Finset.prod_pos fun i hi => lt_of_lt_of_le
    (by decide : 0<2) (c.val i (hys (Finset.mem_filter.mp hi).1)).2
  have ht' : (0:ℚ)<t := by exact_mod_cast ht
  have hF : ff15 y w=ff15 x (full15 h) := by
    have hy : ff15 y w=ff15 x w*ff15 z w :=
      (Finset.prod_filter_mul_prod_filter_not y (fun i => i≤B) (fun i => (w i).f)).symm
    have hz : ff15 z w=1 := Finset.prod_eq_one (fun i hi => by rw [hz' i hi];rfl)
    rw [hy,hz,mul_one]
    exact Finset.prod_congr rfl (fun i hi => congrArg W15.f (hx' i hi))
  have hS : ss15 y w=ss15 x (full15 h)/(t:ℚ) := by
    have hy : ss15 y w=ss15 x w*ss15 z w :=
      (Finset.prod_filter_mul_prod_filter_not y (fun i => i≤B) (fun i => (w i).s)).symm
    have hz : ss15 z w=1/(t:ℚ) := by
      calc
        _ = ∏ i ∈ z, 1/(h i:ℚ) :=
          Finset.prod_congr rfl (fun i hi => by rw [hz' i hi];rfl)
        _ = _ := by rw [Finset.prod_div_distrib,Finset.prod_const_one];unfold t;rw [Nat.cast_prod]
    have hs : ss15 x w=ss15 x (full15 h) :=
      Finset.prod_congr rfl (fun i hi => congrArg W15.s (hx' i hi))
    rw [hy,hz,hs,mul_one_div]
  change ff15 y w<((p:ℚ)-1)*ss15 y w at hstrict
  rw [hF,hS,← mul_div_assoc,lt_div_iff₀ ht',mul_comm] at hstrict
  have hts : t<p := by
    by_contra! hge
    have htc : (p:ℚ)≤t := by exact_mod_cast hge
    have hs0 := ss_pos15 hx.full
    have hle := mul_le_mul_of_nonneg_left (ff_ge_ss15 hx.full) ht'.le
    nlinarith only [hle,hstrict,hs0,mul_le_mul_of_nonneg_right htc hs0.le]
  refine ⟨x,t,hxs,hx,(c.val p hp).1,hp3,hph,ht,hts,fun i hi => hrest i (hxy hi),?_,hstrict⟩
  change join15 one15 s w=2 at he
  rw [join15,ff_erase15 hp,ss_erase15 hp,show w p=sat15 p (h p) from c.app hL,hF,hS] at he
  simp only [one15,sat15,one_mul] at he
  simp only [join15,core15]
  rw [←he]
  ring

theorem Core15.admiss {s h p H t B} (c : Core15 s h p H t) (hb : H≤B) :
    admiss15 B (core15 p H t) := by
  have hp:=c.base
  have hh:=c.large
  have ht:=c.tpos
  have hl:=c.tsmall
  obtain ⟨hd,a,b,ha,hb'⟩:=satInt15 (show 2≤p by omega) (show 2≤H by omega)
  have hw:= (satBounds15 (show 2≤p by omega) (show 2≤H by omega)).1
  have hsf : 1≤A15 p H := hw.1
  have hss : 0<B15 p H := hw.2.2.1
  have h1 : (1:ℚ)≤t := by exact_mod_cast ht
  refine ⟨zero_le_one.trans hsf,hw.2.1,(div_pos hss (by positivity : (0:ℚ)<t)).le,
    (div_le_self hss.le h1).trans (hw.2.2.2.trans (by norm_num)),
    ⟨Nat.mul_pos hd ht,a*t,b,?_,?_⟩,?_⟩
  · change A15 p H*(↑((sat15 p H).d*t):ℚ)=↑(a*t)
    rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc,show A15 p H*((sat15 p H).d:ℚ)=a from ha]
  · change B15 p H/t*(↑((sat15 p H).d*t):ℚ)=b
    rw [Nat.cast_mul,←hb']
    simp only [sat15]
    field_simp
  · change H*(p-1)^2*t≤B^4
    rw [show B^4=B*B^2*B by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul hb (Nat.pow_le_pow_left (by omega) _)) (by omega)
#print axioms Valid15.full
#print axioms Cut15.extractCore
#print axioms Core15.admiss
end OeisA245212
