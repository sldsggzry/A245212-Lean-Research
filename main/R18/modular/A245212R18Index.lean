import A245212Integer17
import A245212R18Ray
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

/-- Relatively prime dyadic coefficients after removing their full gcd. -/
def A18 (k : ℕ) := M18 k/U18 k
def B18 (k : ℕ) := E18 k/U18 k

theorem A18.cop (k : ℕ) : (A18 k).Coprime (B18 k) :=
  Nat.coprime_div_gcd_div_gcd (U18.pos k)

theorem A18.mul (k : ℕ) : U18 k*A18 k = M18 k :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem B18.mul (k : ℕ) : U18 k*B18 k = E18 k :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

/-- m = cD; the two off-diagonal entries use a single index j
coprime to D. No numerical restriction on the number of primes. -/
structure Index18 (k m c D j : ℕ) : Prop where
  hit : Hit18 k m
  cp : 0<c
  dp : 0<D
  jp : 0<j
  decomp : m=c*D
  cop : D.Coprime j
  first : P m-S m=(c:ℤ)*((B18 k:ℤ)*j)
  second : H m=(c:ℤ)*((A18 k:ℤ)*j)

theorem Hit18.index {k m : ℕ} (h : Hit18 k m) :
    ∃ c D j : ℕ, Index18 k m c D j := by
  obtain ⟨a,ha,hx,hy⟩:=h.cancel (one_dvd m) (by simp) (by simp)
  let c:=m.gcd a
  let d:=m/c
  let j:=a/c
  have hc : 0<c:=Nat.gcd_pos_of_pos_left _ h.pos
  have hd : m=c*d:=(Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hj : a=c*j:=(Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have h0:=h.pos
  refine ⟨c,d,j,h,hc,Nat.pos_of_ne_zero (by intro h';rw [h',mul_zero] at hd;omega),
    Nat.pos_of_ne_zero (by intro h';rw [h',mul_zero] at hj;omega),hd,
    Nat.coprime_div_gcd_div_gcd hc,?_,?_⟩
  · rw [hx,hj,Nat.cast_mul,B18,Nat.cast_one,one_mul];ring
  · rw [hy,hj,Nat.cast_mul,A18,Nat.cast_one,one_mul];ring

theorem Index18.P {k m c d j : ℕ} (v : Index18 k m c d j) {x : ℕ} (hx : x∣d) :
    ((c:ℤ)*x)∣OeisA245212.P m := by
  have h : c*x ∣ m := by rw [v.decomp]; exact Nat.mul_dvd_mul_left c hx
  exact dvd_mul_of_dvd_left (by exact_mod_cast h : (c:ℤ)*x∣(m:ℤ)) _

theorem Index18.clear {k m c d j : ℕ} (v : Index18 k m c d j)
    {x r : ℕ} (hx : x∣d) :
    ((c:ℤ)*x∣(c:ℤ)*((r:ℤ)*j) ↔ x∣r) := by
  have hc : (c:ℤ)≠0:=by exact_mod_cast v.cp.ne'
  rw [mul_dvd_mul_iff_left hc]
  have he : ((x:ℤ)∣(r:ℤ)*j) ↔ x∣r*j := by exact_mod_cast Iff.rfl
  rw [he]
  exact ⟨(v.cop.of_dvd_left hx).dvd_of_dvd_mul_right,fun h=>dvd_mul_of_dvd_left h _⟩

theorem Index18.supplyS {k m c d j : ℕ} (v : Index18 k m c d j)
    {x : ℕ} (hx : x∣d) : ((c:ℤ)*x∣S m ↔ x∣B18 k) := by
  rw [←v.clear (r:=B18 k) hx,←v.first]
  exact ⟨fun hs=>dvd_sub (v.P hx) hs,fun hh=>by simpa using dvd_sub (v.P hx) hh⟩

theorem Index18.supplyF {k m c d j : ℕ} (v : Index18 k m c d j)
    {x : ℕ} (hx : x∣d) : ((c:ℤ)*x∣F m ↔ x∣A18 k) := by
  rw [←v.clear (r:=A18 k) hx,←v.second,H]
  exact ⟨fun hf=>dvd_sub hf (v.P hx),fun hh=>by simpa using dvd_add hh (v.P hx)⟩

theorem Index18.factorS {k m c d j : ℕ} (v : Index18 k m c d j) :
    S m=(c:ℤ)*((d:ℤ)*m.divisors.card-(B18 k:ℤ)*j) := by
  have hf:=v.first
  unfold OeisA245212.P at hf
  have hd : (m:ℤ)=(c:ℤ)*d:=by exact_mod_cast v.decomp
  rw [hd] at hf
  linarith only [hf]

theorem Index18.supplyFull {k m c d j : ℕ} (v : Index18 k m c d j)
    {x : ℕ} (hx : x∣d) :
    ((c:ℤ)*x∣(A18 k:ℤ)*S m ↔ x∣A18 k*B18 k) := by
  have hh:=v.P hx
  have hp:=dvd_mul_of_dvd_right hh (A18 k:ℤ)
  rw [←v.clear (r:=A18 k*B18 k) hx,Nat.cast_mul]
  have he : (c:ℤ)*((A18 k:ℤ)*B18 k*j) = (A18 k:ℤ)*OeisA245212.P m-(A18 k:ℤ)*S m := by
    rw [←mul_sub,v.first];ring
  rw [he]
  exact ⟨fun hs=>dvd_sub hp hs,fun ht=>by simpa using dvd_sub hp ht⟩

theorem Index18.cS {k m c d j : ℕ} (v : Index18 k m c d j) : (c:ℤ)∣S m := by
  simpa using (v.supplyS (one_dvd _)).mpr (one_dvd _)

theorem Index18.cF {k m c d j : ℕ} (v : Index18 k m c d j) : (c:ℤ)∣F m := by
  simpa using (v.supplyF (one_dvd _)).mpr (one_dvd _)

theorem Index18.cm {k m c d j : ℕ} (v : Index18 k m c d j) : c∣m := ⟨d,v.decomp⟩

theorem Index18.defectS {k m c d j : ℕ} (v : Index18 k m c d j) : ¬d∣B18 k := by
  intro hx
  have ht:=(v.supplyS (dvd_refl _)).mpr hx
  rw [←Nat.cast_mul,←v.decomp] at ht
  exact v.hit.missS (by exact_mod_cast ht)

theorem Index18.nontrivial {k m c d j : ℕ} (v : Index18 k m c d j) : 1<d := by
  have h0:=v.dp
  exact lt_of_le_of_ne (show 1≤d by omega) (by intro h;exact v.defectS (h ▸ one_dvd _))

theorem Index18.bound {k m c d j : ℕ} (v : Index18 k m c d j) :
    B18 k+1+d ≤ d*m.divisors.card := by
  have ht:=v.hit.radius v.cm v.cS v.cF
  apply Nat.le_of_mul_le_mul_left _ v.cp
  rw [Nat.mul_add,←Nat.mul_assoc c d,←v.decomp]
  exact ht
#print axioms A18.cop
#print axioms A18.mul
#print axioms B18.mul
#print axioms Hit18.index
#print axioms Index18.P
#print axioms Index18.clear
#print axioms Index18.supplyS
#print axioms Index18.supplyF
#print axioms Index18.factorS
#print axioms Index18.supplyFull
#print axioms Index18.cS
#print axioms Index18.cF
#print axioms Index18.cm
#print axioms Index18.defectS
#print axioms Index18.nontrivial
#print axioms Index18.bound
end OeisA245212
