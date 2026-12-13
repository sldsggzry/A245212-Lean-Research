import A245212Quartet26
import A245212R28Check
import A245212R28Support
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


theorem cast_div28 {m d:ℕ} {x:ℤ} (hd:0<d) (hx:0<x) (hm:(m:ℤ)=d*x) :
    (↑(m/d):ℤ)=x := by
  have h0:(x.toNat:ℤ)=x:=Int.toNat_of_nonneg hx.le
  have hu:m=d*x.toNat:=by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul,h0,hm]
  rw [hu,Nat.mul_div_cancel_left _ hd,h0]

variable {p l r i j k:ℕ}

theorem cf28 (hp:p.Prime) (i:ℕ) : (fn28 p i:ℤ)=F (p^i) := by
  unfold fn28
  have hu:=Nat.sub_pos_of_lt hp.one_lt
  have hw:1≤(p-1)*(i+1):=Nat.mul_pos hu (Nat.succ_pos i)
  apply cast_div28 (by positivity) (f5_pos (Nat.pow_pos hp.pos))
  push_cast [Nat.cast_sub hw,Nat.cast_sub hp.one_le]
  exact (F_exact21 hp i).symm

theorem cs28 (hp:p.Prime) (i:ℕ) : (sn28 p i:ℤ)=S (p^i) := by
  unfold sn28
  have hw:1≤p^(i+1):=Nat.pow_pos hp.pos
  apply cast_div28 (Nat.sub_pos_of_lt hp.one_lt) (s5_pos (Nat.pow_pos hp.pos))
  push_cast [Nat.cast_sub hw,Nat.cast_sub hp.one_le]
  exact (S_geom hp i).symm

theorem cp28 (hp:p.Prime) (i:ℕ) : (pn28 p i:ℤ)=P (p^i) := by
  rw [P_pp hp,pn28]
  push_cast;rfl

theorem castb28 (hp:p.Prime) : (↑(p-1):ℤ)=b22 p := by
  rw [Nat.cast_sub hp.one_le,Nat.cast_one,b22]

theorem Trio28.critical (v:Trio28 p l r i j k) : 2*mass28 p l r<p*l*r := by
  apply Int.ofNat_lt.mp
  simp only [mass28,Nat.cast_mul,castb28 v.hp,castb28 v.hl,castb28 v.hr]
  simpa [mul_assoc] using v.surplus

theorem read28 (x:ℕ) (hx:Code28 x) : ∃ i:ℕ, i<5 ∧ x=codeAt28 i := by
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩

#print axioms cast_div28
#print axioms cf28
#print axioms cs28
#print axioms cp28
#print axioms castb28
#print axioms Trio28.critical
#print axioms read28
end OeisA245212
