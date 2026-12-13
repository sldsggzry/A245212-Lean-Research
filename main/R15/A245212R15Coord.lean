import A245212R14All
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

/-- A rational Euler pair with an explicit common denominator. -/
structure W15 where
  f : ℚ
  s : ℚ
  d : ℕ

def X15 (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
def B15 (p h : ℕ) : ℚ := X15 p / h
def A15 (p h : ℕ) : ℚ := X15 p - B15 p h / ((p:ℚ)-1)
def u15 (p h : ℕ) : ℚ := 1/(p:ℚ)^h
def sat15 (p h : ℕ) : W15 := ⟨A15 p h, B15 p h, h*(p-1)^2⟩
def far15 (h : ℕ) : W15 := ⟨1,1/(h:ℚ),h⟩
def exact15 (p h : ℕ) : W15 :=
  ⟨A15 p h+B15 p h*u15 p h/((p:ℚ)-1),B15 p h*(1-u15 p h), h*p^(h-1)⟩

def Valid15 (s : Finset ℕ) (h : ℕ → ℕ) := ∀ p ∈ s, Nat.Prime p ∧ 2 ≤ h p

def tight15 (w : W15) : Prop :=
    1≤w.f ∧ w.f≤2 ∧ 0<w.s ∧ w.s≤1

def ratio15 (w : W15) (h : ℕ) : Prop :=
    (3/2:ℚ)*w.s≤w.f ∧ ((h:ℚ)-1)*w.s≤w.f

def num15 (w : W15) : Prop :=
  0<w.d ∧ ∃ a b : ℕ, w.f*w.d=a ∧ w.s*w.d=b

theorem Xbounds15 {p : ℕ} (hp : 2≤p) :
    1≤(p:ℚ)-1 ∧ X15 p = 1+1/((p:ℚ)-1) ∧ 1<X15 p ∧ X15 p≤2 := by
  have h : (2:ℚ)≤p := by exact_mod_cast hp
  have h1 : (0:ℚ)<(p:ℚ)-1 := by linarith
  have he : X15 p = 1+1/((p:ℚ)-1) := by unfold X15;field_simp;ring
  exact ⟨by linarith,he,by rw [he]; have := one_div_pos.mpr h1;linarith,
    (div_le_iff₀ h1).mpr (by linarith)⟩

theorem ubounds15 {p h : ℕ} (hp : 2≤p) (hh : 2≤h) :
    0 < u15 p h ∧ u15 p h<1 ∧ 1/(h:ℚ)<B15 p h*(1-u15 p h) := by
  have hp0 : (1:ℚ)<p := by exact_mod_cast (by omega : 1<p)
  have hh0 : (0:ℚ)<h := by exact_mod_cast (by omega : 0<h)
  have h1 : (0:ℚ)<p-1 := by linarith
  have ht : (p:ℚ)<(p:ℚ)^h := by
    have ht' : p^1 < p^h := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [pow_one] at ht'
    exact_mod_cast ht'
  have hu : 0<(p:ℚ)^h := by linarith
  refine ⟨one_div_pos.mpr hu, (div_lt_iff₀ hu).mpr (by linarith), ?_⟩
  unfold B15 X15 u15
  field_simp
  nlinarith

theorem satBounds15 {p h : ℕ} (hp : 2≤p) (hh : 2≤h) :
    tight15 (sat15 p h) ∧ A15 p h=((h:ℚ)-1/((p:ℚ)-1))*B15 p h ∧
      ((h:ℚ)-1)*B15 p h≤A15 p h := by
  obtain ⟨h1,h2,h3,h4⟩:=Xbounds15 hp
  have hd : (0:ℚ)<p-1 := by linarith
  have hu : 1/((p:ℚ)-1)≤1 := (div_le_iff₀ hd).mpr (by linarith)
  have hh' : (2:ℚ)≤h := by exact_mod_cast hh
  have hh0 : (0:ℚ)<h := by linarith
  have hb : 0<B15 p h := div_pos (by linarith : 0<X15 p) hh0
  have ht : B15 p h≤1 := (div_le_iff₀ hh0).mpr (by linarith)
  have he : A15 p h=((h:ℚ)-1/((p:ℚ)-1))*B15 p h := by
    unfold A15 B15
    field_simp
  refine ⟨⟨?_,?_,hb,ht⟩,he,?_⟩
  · change 1≤A15 p h
    have := div_le_div_of_nonneg_right ht hd.le
    unfold A15
    linarith
  · change A15 p h≤2
    have := div_pos hb hd
    unfold A15
    linarith
  · rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith) hb.le

theorem exactBounds15 {p h : ℕ} (hp : 2≤p) (hh : 2≤h) :
    tight15 (exact15 p h) ∧ ratio15 (exact15 p h) h ∧
      A15 p h<(exact15 p h).f ∧ (exact15 p h).f≤X15 p ∧
      1/(h:ℚ)<(exact15 p h).s ∧ (exact15 p h).s<B15 p h := by
  obtain ⟨h1,_,_,hx⟩:=Xbounds15 hp
  obtain ⟨hu,hu',hs⟩:=ubounds15 hp hh
  obtain ⟨⟨ha,_,hb,hb'⟩,he,hle⟩:=satBounds15 hp hh
  change 1≤A15 p h at ha
  change 0<B15 p h at hb
  change B15 p h≤1 at hb'
  have hd : (0:ℚ)<p-1 := by linarith
  have ht : A15 p h<(exact15 p h).f := lt_add_of_pos_right _ (div_pos (mul_pos hb hu) hd)
  have hx' : (exact15 p h).f≤X15 p := by
    have := div_le_div_of_nonneg_right (mul_le_of_le_one_right hb.le hu'.le) hd.le
    simp only [exact15,A15];linarith
  have hs' : (exact15 p h).s<B15 p h := (mul_lt_of_lt_one_right hb (by linarith : 1-u15 p h < 1))
  have hh' : (2:ℚ)≤h := by exact_mod_cast hh
  have hs1 : 0<(exact15 p h).s := lt_trans (one_div_pos.mpr (by linarith : 0<(h:ℚ))) hs
  have hs2 : ((h:ℚ)-1)*(exact15 p h).s ≤ (exact15 p h).f :=
    (mul_le_mul_of_nonneg_left hs'.le (by linarith)).trans (hle.trans ht.le)
  refine ⟨⟨ha.trans ht.le,hx'.trans hx,hs1,hs'.le.trans hb'⟩,⟨?_,hs2⟩,ht,hx',hs,hs'⟩
  rcases le_or_gt 3 h with h3|h3
  · have : (3:ℚ)≤h := by exact_mod_cast h3
    exact (mul_le_mul_of_nonneg_right (by linarith) hs1.le).trans hs2
  rcases le_or_gt 3 p with hp3|hp3
  · have : (3:ℚ)≤p := by exact_mod_cast hp3
    have hu2 : 1/((p:ℚ)-1)≤1/2 := (div_le_iff₀ hd).mpr (by linarith)
    apply le_trans _ ht.le
    rw [he]
    exact mul_le_mul (by linarith) hs'.le hs1.le (by linarith)
  · rw [show h=2 by omega,show p=2 by omega]
    norm_num [exact15,A15,B15,X15,u15]
#print axioms Xbounds15
#print axioms ubounds15
#print axioms satBounds15
#print axioms exactBounds15
end OeisA245212
