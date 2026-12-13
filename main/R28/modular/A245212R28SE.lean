import A245212Quartet26
import A245212R28Formulas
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

theorem Trio28.rem (v:Trio28 p l r i j k) (d:ℕ) (hd:d≤k) :
    rem28 p l r i j d=true := by
  have hpl:=((Nat.coprime_primes v.hp v.hl).mpr v.pl).pow i j
  have hc:r.Coprime (p^i*l^j):=
    (((Nat.coprime_primes v.hr v.hp).mpr v.pr.symm).pow_right i).mul_right
      (((Nat.coprime_primes v.hr v.hl).mpr v.lr.symm).pow_right j)
  have sp:Split17 (p^i*(l^j*r^k)) r k (p^i*l^j):=
    ⟨v.hr,Nat.mul_pos (Nat.pow_pos v.hp.pos) (Nat.pow_pos v.hl.pos),hc,by ring⟩
  have hu:=(pow_dvd_pow (r:ℤ) hd).trans (obstruction20 sp
    (v.i0.trans_le (v.ij.trans v.jk)) v.eq)
  rw [F_mul hpl,S_mul hpl] at hu
  apply Nat.beq_eq.mpr
  change fn28 p i*fn28 l j ≡ (r-1)*sn28 p i*sn28 l j [MOD r^d]
  symm
  rw [Nat.modEq_iff_dvd,Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    cf28 v.hp,cf28 v.hl,cs28 v.hp,cs28 v.hl,castb28 v.hr,b22,mul_assoc]
  exact hu

theorem Trio28.diag (v:Trio28 p l r i j j) : same28 p l r i j=true := by
  apply Nat.beq_eq.mpr
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_add,Nat.cast_mul,cf28 v.hp,cf28 v.hl,cf28 v.hr,cs28 v.hp,cs28 v.hl,
    cs28 v.hr,cp28 v.hp,cp28 v.hl,cp28 v.hr,Nat.cast_ofNat]
  exact v.full

theorem Trio28.leaf (v:Trio28 p l r i j k) (hc:leaf28 p l r i j=true) : False := by
  rcases eq_or_lt_of_le v.jk with hh|hh
  · subst k
    rw [leaf28,v.rem j le_rfl,v.diag] at hc
    simp at hc
  · rw [leaf28,v.rem (j+1) hh] at hc
    contradiction

#print axioms Trio28.rem
#print axioms Trio28.diag
#print axioms Trio28.leaf
end OeisA245212
