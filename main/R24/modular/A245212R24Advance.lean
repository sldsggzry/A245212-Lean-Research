import A245212Cascade23
import A245212R24Full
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

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


def coeff24 (p H t:ℕ) : ℕ→ℕ
  | 0 => coefC24 p H t
  | 1 => p-1
  | _ => 1

def cost24 : ℕ→ℕ
  | 0 => 1
  | 1 => 4
  | _ => 8

def bank24 (L p H t x:ℕ) (s:Finset ℕ) (i:ℕ) :=
  potential24 L (coeff24 p H t i) x s

theorem Resonance23.coeff24pos (r:Resonance23 p H t n) (i:ℕ) : 0<coeff24 p H t i:=by
  rcases i with _|(_|i)
  · exact r.cpos24
  · exact Nat.sub_pos_of_lt r.pr.one_lt
  · exact Nat.one_pos

theorem Resonance23.stage24 (r:Resonance23 p H t n) {L:ℕ}
    (h:H≤bank24 L p H t x s 1) :
    bank24 L p H t x s 0≤(bank24 L p H t x s 1)^4:=by
  let V:=bank24 L p H t x s 1
  have h1:p-1≤V:=(Nat.sub_le _ _).trans (r.large24.trans h)
  have h2:t≤V:=((show t≤p by have:=r.tp;omega).trans r.large24).trans h
  have h3:=Nat.mul_le_mul (Nat.mul_le_mul h1 h) h2
  have h4:=Nat.mul_le_mul_left V h3
  unfold V bank24 potential24 at *
  simp only [coeff24,coefC24] at *
  linarith only [h4]

theorem State23.advance24 (v:State23 s u e x)
    (r:Resonance23 p H t (num23 s u e x)) (hw:s.Nonempty ∨ u.Nonempty)
    {L:ℕ} (hc:2*(s.card+u.card+2)*(num23 s u e x).divisors.card≤L)
    {i:ℕ} (hi:i≤2) :
    breach24 s u e (bank24 L p H t x s i) ∨
    ∃ j< i, (bank24 L p H t x s j)^(cost24 j)≤(bank24 L p H t x s i)^(cost24 i) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · left
    have hP:=p5_pos v.pos
    refine v.step24 r.final24.1 r.final24.2 hw hc ?_
    rw [r.noLoss24,mul_zero]; positivity
  · by_cases h:H≤bank24 L p H t x s 1
    · right
      exact ⟨0,by decide,by simpa only [cost24,pow_one] using r.stage24 h⟩
    left
    obtain ⟨ha,hb,hg⟩:=r.half24
    refine v.step24 ha hb hw hc (le_trans (mul_le_mul_of_nonneg_right ?_ ha.slack) hg)
    exact_mod_cast (show potential24 L (p-1) x s+1≤H from lt_of_not_ge h)
  by_cases h:p≤bank24 L p H t x s 2
  · right
    have h1:=Nat.mul_le_mul_left (bank24 L p H t x s 2) ((Nat.sub_le p 1).trans h)
    have h2:bank24 L p H t x s 1≤(bank24 L p H t x s 2)^2:=by
      unfold bank24 potential24 at *
      simp only [coeff24] at *
      linarith only [h1]
    refine ⟨1,by decide,?_⟩
    have h3:=Nat.pow_le_pow_left h2 4
    rw [←pow_mul] at h3
    exact h3
  left
  obtain ⟨ha,hb,hg⟩:=r.start24
  refine v.step24 ha hb hw hc ?_
  have h1:(potential24 L 1 x s:ℤ)+1≤p:=by
    exact_mod_cast (show potential24 L 1 x s+1≤p from lt_of_not_ge h)
  exact (mul_le_mul_of_nonneg_right h1 ha.slack).trans (by simpa using hg)

#print axioms Resonance23.coeff24pos
#print axioms Resonance23.stage24
#print axioms State23.advance24
end OeisA245212
