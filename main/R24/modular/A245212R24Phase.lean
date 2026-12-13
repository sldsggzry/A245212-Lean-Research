import A245212Cascade23
import A245212R24Step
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


theorem Resonance23.large24 (v:Resonance23 p H t n) : p≤H :=
  Nat.le_of_dvd v.hpos v.div

theorem Resonance23.upper24 (v:Resonance23 p H t n) :
    (H:ℤ)*delta23 p n ≤ b22 p*P n := by
  have h0:=v.bp
  have ht:0<(t:ℤ):=by have:=v.far;omega
  have h1:(p:ℤ)≤b22 p*t:=by
    have hp:=v.pr.two_le
    have hd:=mul_le_mul_of_nonneg_left (show (2:ℤ)≤t by have:=v.far;omega) h0.le
    unfold b22 at *;linarith
  have h2:=mul_le_mul_of_nonneg_right h1 (mul_nonneg h0.le (s5_pos v.xpos).le)
  have h3:=mul_le_mul_of_nonneg_left (S_le_P n) (show 0≤b22 p*b22 p*t by positivity)
  have h4:delta23 p n=2*b22 p*P n-(p:ℤ)*F n:=by unfold delta23 b22 u23;ring
  have h5:=mul_pos (Int.natCast_pos.mpr v.pr.pos) (mul_pos ht (f5_pos v.xpos))
  apply le_of_mul_le_mul_left _ (mul_pos h0 ht)
  rw [h4]
  linarith only [h2,h3,h5,v.gap]

theorem Resonance23.approx24 (v:Resonance23 p H t n) :
    (p:ℤ)*u23 n≤3*P n := by
  have h0:b22 p≤(H:ℤ):=by unfold b22;have:=v.large24;omega
  have h1:=v.upper24.trans (mul_le_mul_of_nonneg_right h0 (p5_pos v.xpos).le)
  have h2:=le_of_mul_le_mul_left h1 (Int.natCast_pos.mpr v.hpos)
  unfold delta23 b22 u23 at *
  linarith only [h2]

theorem Resonance23.start24 (v:Resonance23 p H t n) :
    Fit24 n 1 0 1 ∧ Strict24 n 1 0 1 ∧
    (p:ℤ)*slack24 n 1 0 1≤4*(1:ℤ)*P n := by
  have h1:=v.U.1
  have h2:=v.approx24
  refine ⟨⟨by decide,by decide,by decide,?_⟩,by simp [Strict24],?_⟩
  · simpa [slack24,u23] using h1.le
  · unfold u23 at h2
    simp only [slack24,Nat.cast_one,Nat.cast_zero];linarith only [h2,p5_pos v.xpos]

theorem Resonance23.half24 (v:Resonance23 p H t n) :
    Fit24 n p 0 (p-1) ∧ Strict24 n p 0 (p-1) ∧
    (H:ℤ)*slack24 n p 0 (p-1)≤4*(↑(p-1):ℤ)*P n := by
  have h0:slack24 n p 0 (p-1)=delta23 p n:=by
    rw [slack24,Nat.cast_sub v.pr.one_le];unfold delta23 b22 u23
    push_cast;ring
  refine ⟨⟨v.pr.pos,Nat.zero_le _,Nat.sub_pos_of_lt v.pr.one_lt,by rw [h0];exact v.U.2.le⟩,
    (fun _ _ _=>by rw [zero_mul];exact v.pr.pos),?_⟩
  rw [h0,Nat.cast_sub v.pr.one_le,Nat.cast_one]
  apply v.upper24.trans
  have h:=v.bp
  unfold b22 at h ⊢
  linarith only [mul_pos h (p5_pos v.xpos)]

def coefA24 (p H t:ℕ) := p*t*((p-1)*H-1)
def coefB24 (p:ℕ) := p*(p-1)
def coefC24 (p H t:ℕ) := (p-1)^2*H*t

theorem Resonance23.cpos24 (v:Resonance23 p H t n) : 0<coefC24 p H t := by
  have h:=Nat.sub_pos_of_lt v.pr.one_lt
  have hu:=v.hpos
  have ht:0<t:=by have:=v.far;omega
  unfold coefC24;positivity

theorem Resonance23.scale24 (v:Resonance23 p H t n) : coefB24 p ≤ coefC24 p H t := by
  have hp:=Nat.sub_pos_of_lt v.pr.one_lt
  have ht:0<t:=by have:=v.far;omega
  have h1:=Nat.mul_le_mul_right (p-1) v.large24
  have h2:=Nat.le_mul_of_pos_right (H*(p-1)) (Nat.mul_pos hp ht)
  unfold coefB24 coefC24
  linarith only [h1,h2]

theorem Resonance23.noLoss24 (v:Resonance23 p H t n) :
    slack24 n (coefA24 p H t) (coefB24 p) (coefC24 p H t)=0 := by
  have hp:=Nat.sub_pos_of_lt v.pr.one_lt
  have h1:1≤(p-1)*H:=Nat.mul_pos hp v.hpos
  unfold slack24 coefA24 coefB24 coefC24
  push_cast [Nat.cast_sub h1,Nat.cast_sub v.pr.one_le]
  have h:=v.eq
  unfold b22 at h
  linarith only [h]

#print axioms Resonance23.large24
#print axioms Resonance23.upper24
#print axioms Resonance23.approx24
#print axioms Resonance23.start24
#print axioms Resonance23.half24
#print axioms Resonance23.cpos24
#print axioms Resonance23.scale24
#print axioms Resonance23.noLoss24
end OeisA245212
