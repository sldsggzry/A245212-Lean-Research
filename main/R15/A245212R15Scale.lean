import A245212R14All
import A245212R15Safe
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

theorem emptyScale15 (s : Finset ℕ) {R A : ℕ} (hR : 1≤R) (hA : 2≤A) :
    ∃ B, A≤B ∧ B≤A^(R^s.card) ∧ ∀ i ∈ s, sep15 B (B^R) i := by
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    by_cases hg : ∀ i ∈ s, sep15 A (A^R) i
    · have hp : 1≤R^s.card := Nat.pow_pos hR
      exact ⟨A,le_rfl,by simpa using Nat.pow_le_pow_right (n:=A) (by omega) hp,hg⟩
    push Not at hg
    obtain ⟨i,hi,hn⟩:=hg
    have hlt : i≤A^R := le_of_not_gt (fun h => hn (Or.inr h))
    have hge : A≤A^R := by simpa using Nat.pow_le_pow_right (n:=A) (by omega) hR
    obtain ⟨B,hB,hB',hs⟩:=ih (s.erase i) (Finset.erase_ssubset hi) (hA.trans hge)
    refine ⟨B,hge.trans hB,hB'.trans ?_,?_⟩
    · rw [←pow_mul,Finset.card_erase_of_mem hi,mul_comm R,←pow_succ]
      have hsc := Finset.card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
      rw [Nat.sub_add_cancel (by omega)]
    · intro j hj
      by_cases hje : j=i
      · subst j;exact Or.inl (hlt.trans hB)
      · exact hs j (Finset.mem_erase.mpr ⟨hje,hj⟩)

def scaleD15 (r R : ℕ) := R^(2*r+2)
def scaleCap15 (r R : ℕ) := (expCap15 (scaleD15 r R))^(scaleD15 r R)

theorem buildScale15 {s h r R} (v : Valid15 s h) (hr : s.card≤r)
    (hR : step15 r≤R) (p H : ℕ) :
    ∃ A B : ℕ, 2≤A ∧ (A=2 ∨ ∃ q ∈ s, h q=A) ∧ B≤A^(scaleD15 r R) ∧
      Cut15 s h B (B^R) ∧ sep15 B (B^R) p ∧ sep15 B (B^R) H := by
  let u:=insert 2 (s.image h)
  have hu0 : u.Nonempty := ⟨2,Finset.mem_insert_self _ _⟩
  obtain ⟨A,hA,hmax⟩:=Finset.exists_max_image u id hu0
  have h2 : 2≤A := hmax 2 (Finset.mem_insert_self _ _)
  have hmax' (q) (hq : q∈s) : h q≤A := hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem h hq))
  have ha : A=2 ∨ ∃ q ∈ s, h q=A := by
    simpa only [u,Finset.mem_insert,Finset.mem_image] using hA
  let z:=insert p (insert H (s ∪ (s.image (fun i => i^(h i)))))
  have hz : z.card≤2*r+2 := by
    have he := Finset.card_image_le (s:=s) (f:=fun i => i^(h i))
    have hf := Finset.card_union_le s (s.image (fun i => i^(h i)))
    apply (Finset.card_insert_le _ _).trans
    have hg := Finset.card_insert_le H (s ∪ s.image (fun i => i^(h i)))
    omega
  have hRR : 3≤R := by unfold step15 at hR;omega
  obtain ⟨B,hB,hB',hs⟩:=emptyScale15 z (R:=R) (by omega) h2
  have hsub : s ∪ s.image (fun i => i^(h i)) ⊆ z :=
    fun _ hi => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi)
  refine ⟨A,B,h2,ha,hB'.trans ?_,⟨v,h2.trans hB,Nat.pow_le_pow_right (by omega) hRR,
    fun i hi => (hmax' i hi).trans hB,?_⟩, hs p (Finset.mem_insert_self _ _),
    hs H (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
  · exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hz)
  · intro i hi
    exact ⟨hs i (hsub (Finset.mem_union_left _ hi)),
      hs _ (hsub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))⟩

theorem finishScale15 {s h r R A B} (v : Valid15 s h)
    (ha : A=2 ∨ ∃ q ∈ s, h q=A) (hb : B≤A^(scaleD15 r R))
    (hm : ∀ i ∈ s, i^(h i)≤B) :
    B≤scaleCap15 r R := by
  refine hb.trans (Nat.pow_le_pow_left ?_ _)
  rcases ha with rfl|⟨q,hq,rfl⟩
  · have hh : 1 ≤ 2*(scaleD15 r R)+2 := by omega
    simpa only [pow_one,expCap15] using Nat.pow_le_pow_right (n:=2) (by decide) hh
  · exact (expCap_bound15 ((Nat.pow_le_pow_left (v q hq).1.two_le _).trans
      ((hm q hq).trans hb))).le

theorem Core15.bound {s h p H t r} (v : Core15 s h p H t) (hr : s.card≤r) :
    H≤scaleCap15 r (step15 r) := by
  obtain ⟨A,B,_,ha,hb,c,hp,hH⟩:=buildScale15 v.val hr (le_refl (step15 r)) p H
  have hmono : step15 s.card≤step15 r := by unfold step15;omega
  obtain ⟨h1,h2⟩:=v.second c hmono rfl hp hH
  exact h1.trans (finishScale15 v.val ha hb h2)
#print axioms emptyScale15
#print axioms buildScale15
#print axioms finishScale15
#print axioms Core15.bound
end OeisA245212
