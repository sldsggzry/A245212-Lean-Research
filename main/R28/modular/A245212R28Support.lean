import A245212Quartet26
import A245212R28Approx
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


variable {p l r i j k:ℕ}

theorem diff28 {d:ℕ} (hd:d.Prime) : 0<b22 d := by unfold b22;have:=hd.two_le;omega

theorem pp_limit28 {d:ℕ} (hd:d.Prime) (e:ℕ) :
    b22 d*S (d^e)≤d*(d:ℤ)^e := by
  rw [b22,S_geom hd,pow_succ];linarith

theorem Trio28.surplus (v:Trio28 p l r i j k) :
    2*b22 p*(b22 l*b22 r)<(p:ℤ)*l*r := by
  have h1:=mul_pos (diff28 v.hl) (s5_pos (Nat.pow_pos v.hl.pos (n:=j)))
  have h2:=mul_pos (diff28 v.hr) (s5_pos (Nat.pow_pos v.hr.pos (n:=k)))
  have h3:=mul_le_mul (pp_limit28 v.hl j) (pp_limit28 v.hr k) h2.le
    (h1.le.trans (pp_limit28 v.hl j))
  have h4:=mul_le_mul (pp_limit28 v.hp i) h3 (mul_pos h1 h2).le (by positivity)
  have h5:=mul_lt_mul_of_pos_left v.band.1
    (mul_pos (diff28 v.hp) (mul_pos (diff28 v.hl) (diff28 v.hr)))
  apply lt_of_mul_lt_mul_right _ (show 0≤(p:ℤ)^i*((l:ℤ)^j*(r:ℤ)^k) by positivity)
  linarith only [h4,h5]

theorem short28 {p l r:ℕ} (hp:p.Prime) (hl:l.Prime) (hr:r.Prime)
    (ol:Odd l) (orr:Odd r) (hne:l≠r)
    (hs:2*b22 p*(b22 l*b22 r)<(p:ℤ)*l*r) : p<17 := by
  have hl0:=hl.two_le;have hr0:=hr.two_le
  have hol:=Nat.odd_iff.mp ol
  have hor:=Nat.odd_iff.mp orr
  by_contra! hh
  have h1:16*(p:ℤ)≤17*b22 p:=by unfold b22;omega
  have h2:8*(l:ℤ)*r≤15*b22 l*b22 r:=by
    have h3:2*(l:ℤ)≤3*b22 l:=by unfold b22;omega
    have h4:2*(r:ℤ)≤3*b22 r:=by unfold b22;omega
    by_cases h5:5≤l
    · have h6:4*(l:ℤ)≤5*b22 l:=by unfold b22;omega
      linarith only [mul_le_mul h6 h4 (by positivity) (by have:=diff28 hl;positivity)]
    · have h6:4*(r:ℤ)≤5*b22 r:=by unfold b22;omega
      linarith only [mul_le_mul h3 h6 (by positivity) (by have:=diff28 hl;positivity)]
  have h3:=mul_le_mul h1 h2 (by positivity) (by have:=diff28 hp;positivity)
  linarith only [h3,hs,mul_pos (diff28 hp) (mul_pos (diff28 hl) (diff28 hr))]

def Code28 (x:ℕ) : Prop := x=3 ∨ x=5 ∨ x=7 ∨ x=11 ∨ x=13

theorem code28 {x:ℕ} (hx:x.Prime) (ho:Odd x) (hs:x<17) : Code28 x := by
  have hn:x≠9:=by intro hh;subst x;exact absurd hx (by decide)
  have hm:x≠15:=by intro hh;subst x;exact absurd hx (by decide)
  have hh:=hx.two_le;rw [Nat.odd_iff] at ho
  unfold Code28;omega

theorem Trio28.codes (v:Trio28 p l r i j k) : Code28 p ∧ Code28 l ∧ Code28 r := by
  have h:=v.surplus
  exact ⟨code28 v.hp v.op (short28 v.hp v.hl v.hr v.ol v.orr v.lr h),
    code28 v.hl v.ol (short28 v.hl v.hp v.hr v.op v.orr v.pr (by linarith only [h])),
    code28 v.hr v.orr (short28 v.hr v.hp v.hl v.op v.ol v.pl (by linarith only [h]))⟩

#print axioms diff28
#print axioms pp_limit28
#print axioms Trio28.surplus
#print axioms short28
#print axioms code28
#print axioms Trio28.codes
end OeisA245212
