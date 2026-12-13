import A245212Support15
import A245212R16Weight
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

def smooth16 (U : Finset ℕ) (n : ℕ) := 0<n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q∈U
def Bank16 (U : Finset ℕ) (C : ℚ) := ∀ A : Finset ℕ, (∀ n∈A, smooth16 U n) → (∑ n∈A, W16 n)≤C

theorem Bank16.base : Bank16 ∅ 1 := by
  intro A hA
  have ha : A⊆{1} := by
    intro n hn
    rw [Finset.mem_singleton]
    by_contra h
    obtain ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd h
    exact Finset.notMem_empty _ ((hA n hn).2 _ hp hd)
  apply (Finset.sum_le_sum_of_subset_of_nonneg (f:=W16) ha ?_).trans
  · simp [W16_one]
  · intro n hn _
    rw [Finset.mem_singleton] at hn
    rw [hn,W16_one];norm_num

theorem Bank16.nonneg {U C} (b : Bank16 U C) : 0≤C := by
  simpa using b ∅ (by simp)

theorem Bank16.peel {U C p} (b : Bank16 U C) (hp : Nat.Prime p)
    (hc : 0<atom16 p) (hlt : atom16 p<1) : Bank16 (insert p U) (C/(1-atom16 p)) := by
  classical
  intro A hA
  let T := (Finset.range (A.sup id + 1)).filter (smooth16 (insert p U))
  let V := T.filter (fun i => p ∣ i)
  let I := V.image (fun i => i/p)
  have hsub : A⊆T := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn)),hA n hn⟩
  have hT (n) (hn : n∈T) := (Finset.mem_filter.mp hn).2
  have hV (n) (hn : n∈V) : 0<n/p ∧ p*(n/p)=n := by
    obtain ⟨ht,hd⟩:=Finset.mem_filter.mp hn
    have he := Nat.mul_div_cancel' hd
    have hpos := (hT n ht).1
    exact ⟨Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at he;omega),he⟩
  have hi : I⊆T := by
    intro n hn
    obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨ht,_⟩:=Finset.mem_filter.mp hm
    obtain ⟨hr,hs⟩:=Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Nat.div_le_self m p).trans_lt (Finset.mem_range.mp hr)),(hV m hm).1,?_⟩
    intro q hq hd
    apply hs.2 q hq
    exact hd.trans ⟨p,(hV m hm).2.symm.trans (Nat.mul_comm _ _)⟩
  have hinj : Set.InjOn (fun i : ℕ => i/p) (V : Set ℕ) := by
    intro x hx y hy he
    exact ((hV x hx).2.symm.trans (congrArg (fun v:ℕ => p*v) he)).trans (hV y hy).2
  have hnon := fun n (hn:n∈T) (_:n∉I) => (W16_pos (hT _ hn).1).le
  have hv : (∑ n∈V,W16 n) ≤ atom16 p*(∑ n∈T,W16 n) := by
    calc
      _ = atom16 p*(∑ n∈I,W16 n) := by
        rw [show I = V.image (fun i => i/p) from rfl,Finset.sum_image hinj,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        exact (congrArg W16 (hV n hn).2.symm).trans (W16_prime hp (hV n hn).1)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hi hnon) hc.le
  have hu : (∑ n∈T with ¬p ∣ n,W16 n)≤C := by
    apply b
    intro n hn
    obtain ⟨ht,hd⟩:=Finset.mem_filter.mp hn
    have hu:=hT n ht
    refine ⟨hu.1,fun q hq hdiv => ?_⟩
    exact (Finset.mem_insert.mp (hu.2 q hq hdiv)).resolve_left (by rintro rfl;exact hd hdiv)
  have he := Finset.sum_filter_add_sum_filter_not T (fun i => p ∣ i) W16
  apply (Finset.sum_le_sum_of_subset_of_nonneg (f:=W16) hsub
    (fun n hn _ => (W16_pos (hT n hn).1).le)).trans
  rw [le_div_iff₀ (sub_pos.mpr hlt)]
  unfold V at hv
  linarith only [hv,hu,he]

theorem Bank16.add {U C} {p : ℕ} (b : Bank16 U C) (hp : 3≤p) :
    Bank16 (insert p U) (C*(p:ℚ)/(p-2:ℚ)) := by
  have hh : (3:ℚ)≤p := by exact_mod_cast hp
  have h0 : (0:ℚ)<p := by linarith
  have hd : (0:ℚ)<p-2 := by linarith
  by_cases h : Nat.Prime p
  · have he : atom16 p=2/(p:ℚ) := if_neg (by omega)
    have ht : 0<atom16 p := by rw [he];positivity
    have hh' : atom16 p<1 := by rw [he,div_lt_iff₀ h0];linarith
    have hb := b.peel h ht hh'
    rw [he,show C/(1-2/(p:ℚ))=C*p/(p-2:ℚ) by field_simp] at hb
    exact hb
  · intro A hA
    have hs : ∀ n∈A, smooth16 U n := by
      intro n hn
      obtain ⟨ht,hq⟩:=hA n hn
      exact ⟨ht,fun q hq' hd' => (Finset.mem_insert.mp (hq q hq' hd')).resolve_left
        (fun he => h (he ▸ hq'))⟩
    apply (b A hs).trans
    rw [le_div_iff₀ hd]
    linarith [b.nonneg]
#print axioms Bank16.base
#print axioms Bank16.nonneg
#print axioms Bank16.peel
#print axioms Bank16.add
end OeisA245212
