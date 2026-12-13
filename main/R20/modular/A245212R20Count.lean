import A245212Supply19
import A245212R20Motion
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


theorem Grid20.inside {p q x e b:ℕ} (v:Grid20 p q x) (h:Hit20 p q x e b)
    (h1:¬Wing20 p q e b) (h2:¬Wing20 q p b e) : b<p-1 := by
  by_contra! hb
  have he : q^b≤e:=le_of_not_gt (fun hx=>h1 ⟨hb,hx⟩)
  have hx : b<q^b:=Nat.lt_pow_self v.hq.one_lt
  have hy : e<p^e:=Nat.lt_pow_self v.hp.one_lt
  have hz : q≤q^b:=by simpa using Nat.pow_le_pow_right v.hq.pos h.hb
  exact h2 ⟨by omega,by omega⟩

instance instWing20 (p q e b : ℕ) : Decidable (Wing20 p q e b) := by unfold Wing20;infer_instance

def Slot20 (p q:ℕ) (t:ℕ×ℕ) : ℕ :=
  if Wing20 p q t.1 t.2 then t.1%(q-1)
  else if Wing20 q p t.2 t.1 then q-1+t.2%(p-1)
  else q-1+(p-1)+(t.2-1)

theorem Grid20.slotBound {p q x e b:ℕ} (v:Grid20 p q x) (h:Hit20 p q x e b) :
    Slot20 p q (e,b)<q+2*p-4 := by
  have hp:=v.hp.two_le
  have hq:=v.hq.two_le
  have h0:=h.hb
  have he:=Nat.mod_lt e (show 0<q-1 by omega)
  have hb:=Nat.mod_lt b (show 0<p-1 by omega)
  simp only [Slot20]
  split
  · omega
  · next ha =>
      split
      · omega
      · next hb' =>have:=v.inside h ha hb';omega

theorem Grid20.inject {p q x e b f c:ℕ} (v:Grid20 p q x)
    (h:Hit20 p q x e b) (h':Hit20 p q x f c)
    (hs:Slot20 p q (e,b)=Slot20 p q (f,c)) : (e,b)=(f,c) := by
  have hp:=v.hp.two_le
  have hq:=v.hq.two_le
  have he:=Nat.mod_lt e (show 0<q-1 by omega)
  have hb:=Nat.mod_lt b (show 0<p-1 by omega)
  have hf:=Nat.mod_lt f (show 0<q-1 by omega)
  have hc:=Nat.mod_lt c (show 0<p-1 by omega)
  simp only [Slot20] at hs
  by_cases h1:Wing20 p q e b
  · rw [if_pos h1] at hs
    by_cases h2:Wing20 p q f c
    · rw [if_pos h2] at hs
      exact Prod.ext (v.wing h h' h1 h2 hs).1 (v.wing h h' h1 h2 hs).2
    · rw [if_neg h2] at hs;split at hs <;>omega
  rw [if_neg h1] at hs
  by_cases h2:Wing20 p q f c
  · rw [if_pos h2] at hs;split at hs <;>omega
  rw [if_neg h2] at hs
  by_cases h3:Wing20 q p b e
  · rw [if_pos h3] at hs
    by_cases h4:Wing20 q p c f
    · rw [if_pos h4] at hs
      obtain ⟨a,b'⟩:=v.flip.wing h.flip h'.flip h3 h4 (Nat.add_left_cancel hs)
      exact Prod.ext b' a
    · rw [if_neg h4] at hs;omega
  rw [if_neg h3] at hs
  by_cases h4:Wing20 q p c f
  · rw [if_pos h4] at hs;omega
  rw [if_neg h4] at hs
  have hbc : b=c:=by have:=h.hb;have:=h'.hb;omega
  subst c
  exact Prod.ext (v.flip.sameFirst h.flip h'.flip) rfl

/-- A uniform linear bound on a two-exponent grid. The bound is independent
of the cofactor x, including both its number of primes and their exponents. -/
theorem Grid20.count {p q x:ℕ} (v:Grid20 p q x) (T:Finset (ℕ×ℕ))
    (h:∀ t∈T, Hit20 p q x t.1 t.2) : T.card≤q+2*p-4 := by
  rw [←Finset.card_range (q+2*p-4)]
  apply Finset.card_le_card_of_injOn (Slot20 p q)
  · rintro ⟨e,b⟩ ht
    exact Finset.mem_range.mpr (v.slotBound (h (e,b) ht))
  · rintro ⟨e,b⟩ hb ⟨f,c⟩ hc hs
    exact v.inject (h (e,b) hb) (h (f,c) hc) hs

#print axioms Grid20.inside
#print axioms Grid20.slotBound
#print axioms Grid20.inject
#print axioms Grid20.count
end OeisA245212
