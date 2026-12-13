import A245212R14All
import A245212R15Ratio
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

theorem Cut15.tiny {s h B T i} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hi : i∈locks15 s h B T)
    (hm : 2≤(locks15 s h B T).card) (he : join15 one15 s (app15 B T h)=2)
    (hb : rise15 one15 s (app15 B T h) i < 5/4 * ss15 s (app15 B T h)) :
    ∃ q ∈ locks15 s h B T, (q^(h q))^9 ≤ (i^(h i))^8 := by
  let L:=locks15 s h B T
  have his := (memLocks15.mp hi).1
  have him : 2 ≤ i := (c.val i his).1.two_le
  have he' : (L.erase i).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem hi]
    change 0<L.card-1
    change 2≤L.card at hm
    omega
  obtain ⟨q,hq'⟩:=he'
  obtain ⟨hne,hq⟩:=Finset.mem_erase.mp hq'
  obtain ⟨hqs,hql⟩:=memLocks15.mp hq
  have h3 := c.hi hql
  have hsmall (j) (hj : j∈s) (hji : j≠i) : 6*h j < 5*i+1 :=
    lt_of_not_ge (fun hge => hb.not_ge (c.large_gain hr his hj hji hge))
  have hqsm := hsmall q hqs hne
  have hi3 : 3 ≤ i := by omega
  obtain ⟨p,hp,hmax⟩:=Finset.exists_max_image L id ⟨i,hi⟩
  have hpi : i≤p := hmax i hi
  have hpr := (c.val p (memLocks15.mp hp).1).1
  have hforced := c.force (oneAdmiss15 c.b).2.2.2.2.1 hp hmax he
  have hhigh : p≤h i := by
    rcases hforced with h2|h1|⟨j,hj,hj'⟩
    · have := Nat.le_of_dvd (by decide : 0<2) h2
      omega
    · exact (hpr.not_dvd_one h1).elim
    · have hj2 := (c.val j hj).2
      have hj3 := Nat.le_of_dvd (by omega : 0<h j) hj'
      by_cases hji : j=i
      · rwa [hji] at hj3
      · have := hsmall j hj hji
        omega
  have hlow : h q * 9 ≤ i * 8 := by omega
  refine ⟨q,hq,?_⟩
  calc
    _ = q^(h q*9) := (pow_mul ..).symm
    _ ≤ p^(h q*9) := Nat.pow_le_pow_left (hmax q hq) _
    _ ≤ p^(i*8) := Nat.pow_le_pow_right hpr.pos hlow
    _ = (p^i)^8 := pow_mul ..
    _ ≤ (i^p)^8 := Nat.pow_le_pow_left (exchange15 hi3 hpi) _
    _ ≤ (i^(h i))^8 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hhigh) _

theorem smallRatio15 {W Z k : ℕ} (hW : k^8 < W) (hZ : W^9 ≤ Z^8) :
    k*W < Z := by
  by_contra! h
  have h0 : 0<W := by omega
  have hh := hZ.trans (Nat.pow_le_pow_left h 8)
  rw [mul_pow,show W^9=W*W^8 by ring] at hh
  exact hW.not_ge (Nat.le_of_mul_le_mul_right hh (Nat.pow_pos h0))

theorem bigScale15 {B R r : ℕ} (hB : 2≤B) (hR : step15 r≤R) :
    (8*r)^8 ≤ B^R := by
  have hr : r≤2^r := Nat.lt_two_pow_self.le
  have h : 8*r≤2^(3+r) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left 8 hr
  have hgap : (3+r)*8≤R := by unfold step15 at hR;omega
  apply (Nat.pow_le_pow_left h 8).trans
  rw [←pow_mul]
  exact (Nat.pow_le_pow_left hB _).trans (Nat.pow_le_pow_right (by omega) hgap)

theorem Cut15.alt {s h B T R i m} (c : Cut15 s h B T)
    (hr : 3≤s.card) (hR : step15 s.card≤R) (hT : T=B^R)
    (hi : i∈locks15 s h B T) (hm : 2≤(locks15 s h B T).card)
    (hm' : m∈locks15 s h B T)
    (hmin : ∀ q ∈ locks15 s h B T, m^(h m)≤q^(h q))
    (he : join15 one15 s (app15 B T h)=2) :
    5/4 * ss15 s (app15 B T h) ≤ rise15 one15 s (app15 B T h) i ∨
    8*(s.card:ℚ)*u15 i (h i)<u15 m (h m) := by
  by_cases hb : 5/4 * ss15 s (app15 B T h) ≤ rise15 one15 s (app15 B T h) i
  · exact Or.inl hb
  obtain ⟨q,hq,hsm⟩:=c.tiny hr hi hm he (lt_of_not_ge hb)
  have hm0 : T < m^(h m) := (memLocks15.mp hm').2.2
  have ht := smallRatio15 ((bigScale15 c.b hR).trans_lt (hT ▸ hm0 : B^R<m^(h m)))
    ((Nat.pow_le_pow_left (hmin q hq) 9).trans hsm)
  have hi0 : 0 < i := (c.val _ (memLocks15.mp hi).1).1.pos
  have hm1 : 0<m := (c.val _ (memLocks15.mp hm').1).1.pos
  right
  unfold u15
  rw [← mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast ht
#print axioms Cut15.tiny
#print axioms smallRatio15
#print axioms bigScale15
#print axioms Cut15.alt
end OeisA245212
