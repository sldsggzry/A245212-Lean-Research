import A245212Denominator18
import A245212R19Signs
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


theorem Signs19.orP {n : ℕ} (h : Signs19 n) (hd : ¬(3:ℤ)∣P n) :
    Ccount19 n=0 := by
  by_contra hn;exact hd ((dvd_pow_self _ hn).trans h.pd)

theorem equation19 {n : ℕ} (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) :
    2*P n=F n+S n := by
  have h:=D_eq hn
  rw [D,ha] at h;linarith

theorem Signs19.twist {n : ℕ} (h : Signs19 n) (he : 2*P n=F n+S n)
    (hs : ¬(3:ℤ)∣S n) (hw : Wcount19 n≠0) :
    ¬(3:ℤ)∣P n ∧ Ccount19 n=0 ∧ Odd (Bcount19 n) := by
  have hf:=(dvd_pow_self _ hw).trans h.fd
  have hp : ¬(3:ℤ)∣P n:=by omega
  refine ⟨hp,h.orP hp,?_⟩
  have hp' := h.p hp
  have hs':=h.s
  rcases Nat.even_or_odd (Bcount19 n) with hb|hb
  · rw [Wcount19,pow_add,hb.neg_one_pow,mul_one] at hp'
    unfold Int.ModEq at *;omega
  · exact hb

theorem Signs19.flat {n : ℕ} (h : Signs19 n) (he : 2*P n=F n+S n)
    (hw : Wcount19 n=0) :
    (Ccount19 n=0 ∧ ¬(3:ℤ)∣P n) ∨ (Odd (Ccount19 n) ∧ (3:ℤ)∣P n) := by
  by_cases ht : (3:ℤ)∣P n
  · have h0 : Acount19 n=0:=by unfold Wcount19 at hw;omega
    have hs:=h.s;rw [h0,pow_zero] at hs
    have hf:=h.f hw
    right;refine ⟨?_,ht⟩
    rcases Nat.even_or_odd (Ccount19 n) with hc|hc
    · rw [hc.neg_one_pow] at hf;unfold Int.ModEq at *;omega
    · exact hc
  · exact Or.inl ⟨h.orP ht,ht⟩

theorem trichotomy19 {n:ℕ} (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) (hs : ¬(3:ℤ)∣S n) :
    (Wcount19 n=0 ∧ Ccount19 n=0 ∧ ¬(3:ℤ)∣P n) ∨
    (Wcount19 n=0 ∧ Odd (Ccount19 n) ∧ (3:ℤ)∣P n) ∨
    (0<Wcount19 n ∧ ¬(3:ℤ)∣P n ∧ Ccount19 n=0 ∧ Odd (Bcount19 n)
      ∧ (3:ℤ)^Wcount19 n∣(2*P n-S n)) := by
  have h:=signs19 hn hs
  have he:=equation19 hn ha
  by_cases hw : Wcount19 n=0
  · rcases h.flat he hw with h0|h0
    · exact Or.inl ⟨hw,h0⟩
    · exact Or.inr (Or.inl ⟨hw,h0⟩)
  obtain ⟨ht,hc,hb⟩:=h.twist he hs hw
  exact Or.inr (Or.inr ⟨by omega,ht,hc,hb,by rw [he,add_sub_cancel_right];exact h.fd⟩)

#print axioms Signs19.orP
#print axioms equation19
#print axioms Signs19.twist
#print axioms Signs19.flat
#print axioms trichotomy19
end OeisA245212
