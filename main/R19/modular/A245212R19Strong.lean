import A245212Denominator18
import A245212R19Tri
import A245212R19Residual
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


theorem residue19 {n:ℕ} (hn : 0<n) (h3 : ¬3∣n) (hs : ¬(3:ℤ)∣S n) :
    (n:ℤ) ≡ 1 [ZMOD 3] := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p e hp he =>
    rw [Nat.cast_pow]
    rcases unit19 (fun h=>h3 (h.trans (dvd_pow_self p he.ne'))) with hu|hu
    · simpa using hu.pow e
    · exact (minus19 hp hu hs).2.2
  | coprime x y hx hy hc ix iy =>
    rw [S_mul hc] at hs
    have hx':=ix (by omega) (fun hd=>h3 (dvd_mul_of_dvd_left hd _))
      (fun hd=>hs (dvd_mul_of_dvd_left hd _))
    have hy':=iy (by omega) (fun hd=>h3 (dvd_mul_of_dvd_right hd _))
      (fun hd=>hs (dvd_mul_of_dvd_right hd _))
    simpa using hx'.mul hy'

theorem Six19.countA {m:ℕ} (h : Six19 m) : 2≤Acount19 m ∧ Even (Acount19 m) := by
  have h0:=h.toHit18.pos
  have hm:=residue19 h0 h.no3 h.no3S
  have hs:=(signs19 h0 h.no3S).s
  have hx:=h.sm
  have he : Even (Acount19 m) := by
    rcases Nat.even_or_odd (Acount19 m) with hi|hi
    · exact hi
    · rw [hi.neg_one_pow] at hs
      unfold Int.ModEq at *;omega
  refine ⟨?_,he⟩
  obtain ⟨x,rfl,ht⟩:=h.tail
  have hh : Acount19 (7*x)=Acount19 7+Acount19 x:=SupportSum19.mul _ (by decide) ht.poss ht.cop
  have ht' : Acount19 (7^1)=1:=by rw [Acount19,SupportSum19.pp _ ep7 (by decide:0<1)];decide
  rw [pow_one] at ht'
  rw [hh,ht'] at he ⊢
  obtain ⟨u,hu⟩:=he;omega

theorem Six19.countB {m:ℕ} (h : Six19 m) : Odd (Bcount19 m) ∧ Ccount19 m=0 := by
  have h0:=h.toHit18.pos
  have hm:=residue19 h0 h.no3 h.no3S
  have hh:=h.three27
  have ht : (m.divisors.card:ℤ) ≡ -1 [ZMOD 3]:=by unfold Int.ModEq;omega
  have hp : P m ≡ -1 [ZMOD 3]:=by simpa [P] using hm.mul ht
  have hs:=signs19 h0 h.no3S
  have hd : ¬(3:ℤ)∣P m:=by unfold Int.ModEq at hp;omega
  refine ⟨?_,hs.orP hd⟩
  have hu:=hs.p hd
  rcases Nat.even_or_odd (Bcount19 m) with hb|hb
  · rw [Wcount19,pow_add,h.countA.2.neg_one_pow,hb.neg_one_pow] at hu
    unfold Int.ModEq at *;omega
  · exact hb

theorem Six19.variable {m:ℕ} (h : Six19 m) :
    3≤Wcount19 m ∧ Odd (Wcount19 m) ∧ (3:ℤ)^Wcount19 m∣28*(m.divisors.card:ℤ)-5 := by
  have hf:=(signs19 h.toHit18.pos h.no3S).fd
  have hg:=dvd_mul_of_dvd_right hf 769
  rw [h.formula,show (896*(m.divisors.card:ℤ)-160)*m=(28*(m.divisors.card:ℤ)-5)*((32*m:ℕ):ℤ)
    by push_cast;ring] at hg
  have hc : Nat.Coprime (3^Wcount19 m) (32*m):=
    ((show Nat.Coprime 3 32 by decide).mul_right (ep3.coprime_iff_not_dvd.mpr h.no3)).pow_left _
  rw [←Nat.cast_ofNat (n:=3) (R:=ℤ),←Nat.cast_pow] at hg
  refine ⟨?_,h.countA.2.add_odd h.countB.1,?_⟩
  · have:=h.countA.1
    obtain ⟨u,hu⟩:=h.countB.1
    unfold Wcount19;omega
  · simpa using stripN19 hc hg

#print axioms residue19
#print axioms Six19.countA
#print axioms Six19.countB
#print axioms Six19.variable
end OeisA245212
