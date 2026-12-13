import A245212Integer17
import A245212R18Primes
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

theorem Index18.dm {k m c d j : ℕ} (v : Index18 k m c d j) : d∣m :=
  v.decomp ▸ dvd_mul_left _ _

theorem Index18.strip {k m c d j : ℕ} (v : Index18 k m c d j) {x r : ℕ} (hx : x∣m) :
    ((x:ℤ)∣(c:ℤ)*((r:ℤ)*j) ↔ x∣c*r) := by
  have he : ((x:ℤ)∣(c:ℤ)*((r:ℤ)*j)) ↔ x∣c*(r*j) := by exact_mod_cast Iff.rfl
  rw [he,mul_comm r j,←mul_assoc]
  constructor
  · intro hu
    have hm : x∣c*d*r := dvd_mul_of_dvd_left (v.decomp ▸ hx) _
    rw [Nat.mul_right_comm] at hm hu
    have hh:=Nat.dvd_gcd hm hu
    rw [Nat.gcd_mul_left,v.cop.gcd_eq_one,Nat.mul_one] at hh
    exact hh
  · intro hu;rw [Nat.mul_right_comm];exact dvd_mul_of_dvd_left hu _

theorem Index18.mS {k m c d j : ℕ} (v : Index18 k m c d j) {x : ℕ} (hx : x∣m) :
    ((x:ℤ)∣S m ↔ x∣c*B18 k) := by
  have hp : (x:ℤ)∣OeisA245212.P m:=dvd_mul_of_dvd_left (by exact_mod_cast hx : (x:ℤ)∣(m:ℤ)) _
  rw [←v.strip (r:=B18 k) hx,←v.first]
  exact ⟨fun hs=>dvd_sub hp hs,fun hh=>by simpa using dvd_sub hp hh⟩

theorem Index18.mF {k m c d j : ℕ} (v : Index18 k m c d j) {x : ℕ} (hx : x∣m) :
    ((x:ℤ)∣F m ↔ x∣c*A18 k) := by
  have hp : (x:ℤ)∣OeisA245212.P m:=dvd_mul_of_dvd_left (by exact_mod_cast hx : (x:ℤ)∣(m:ℤ)) _
  rw [←v.strip (r:=A18 k) hx,←v.second,H]
  exact ⟨fun hf=>dvd_sub hf hp,fun hh=>by simpa using dvd_add hh hp⟩

theorem Index18.content {k m c d j : ℕ} (v : Index18 k m c d j) {x : ℕ} (hx : x∣m) :
    ((x:ℤ)∣S m ∧ (x:ℤ)∣F m ↔ x∣c) := by
  rw [v.mS hx,v.mF hx]
  constructor
  · rintro ⟨hs,hf⟩
    have hd:=Nat.dvd_gcd hf hs
    rw [Nat.gcd_mul_left,(A18.cop k).gcd_eq_one,Nat.mul_one] at hd
    exact hd
  · intro h;exact ⟨dvd_mul_of_dvd_left h _,dvd_mul_of_dvd_left h _⟩

theorem Hit18.remove {k m : ℕ} (h : Hit18 k m) {x t : ℕ} (hx : x∣m)
    (h3 : 3∣t ∨ k≠5) (hu : x∣U18 k*t) : x∣t := by
  by_cases hc : x.Coprime (U18 k)
  · exact hc.dvd_of_dvd_mul_left hu
  obtain ⟨p,hp,hx',hu'⟩:=Nat.Prime.not_coprime_iff_dvd.mp hc
  obtain ⟨rfl,rfl⟩:=h.exception hp (hx'.trans hx) hu'
  change x∣3*t at hu
  obtain ⟨b,hb⟩:=hx'
  rw [hb] at hu hx ⊢
  have hh : ¬3∣b:=by
    intro hd
    have h9 : 3^2∣m:=(show 3^2 ∣ 3*b by rw [pow_two];exact Nat.mul_dvd_mul_left _ hd).trans hx
    exact h.exceptionOnce h9
  have hc' := ep3.coprime_iff_not_dvd.mpr hh
  exact hc'.mul_dvd_of_dvd_of_dvd (h3.resolve_right (by simp))
    ((Nat.mul_dvd_mul_iff_left (by decide : 0<3)).mp hu)

theorem Index18.fullS {k m c d j : ℕ} (v : Index18 k m c d j) {x : ℕ} (hx : x∣m) :
    ((x:ℤ)∣S (2^k*m) ↔ x∣c*(A18 k*B18 k)) := by
  have hc:=(Nat.coprime_two_left.mpr v.hit.odd).pow_left k
  have hp : (x:ℤ)∣OeisA245212.P m:=dvd_mul_of_dvd_left (by exact_mod_cast hx : (x:ℤ)∣(m:ℤ)) _
  have hh:=dvd_mul_of_dvd_right hp (M18 k:ℤ)
  have hi : (x:ℤ)∣(M18 k:ℤ)*S m ↔ x∣U18 k*(c*(A18 k*B18 k)):=by
    rw [mul_left_comm (U18 k) c,←mul_assoc (U18 k),A18.mul,←v.strip hx]
    have hr : (c:ℤ)*(((M18 k*B18 k:ℕ):ℤ)*j)=
        (M18 k:ℤ)*OeisA245212.P m-(M18 k:ℤ)*S m := by
      rw [←mul_sub,v.first,Nat.cast_mul];ring
    rw [hr]
    exact ⟨fun hs=>dvd_sub hh hs,fun ht=>by simpa using dvd_sub hh ht⟩
  rw [S_mul hc,S_two,←M18.raw,hi]
  constructor
  · intro hd
    apply v.hit.remove hx _ hd
    by_cases hk : k=5
    · subst k;exact Or.inl (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 3∣A18 5) _) _)
    · exact Or.inr hk
  · intro hd;exact dvd_mul_of_dvd_right hd _

theorem Index18.cover {k m c d j : ℕ} (v : Index18 k m c d j) :
    (m∣σ 1 (2^k*m) ↔ d∣A18 k*B18 k) := by
  have hh:=v.fullS (dvd_refl _)
  rw [show m∣c*(A18 k*B18 k) ↔ d∣A18 k*B18 k by
    rw [v.decomp,Nat.mul_dvd_mul_iff_left v.cp]] at hh
  exact_mod_cast hh

theorem Index18.coverF {k m c d j : ℕ} (v : Index18 k m c d j) :
    ((m:ℤ)∣F m ↔ d∣A18 k) := by
  rw [v.mF (dvd_refl _)]
  rw [v.decomp,Nat.mul_dvd_mul_iff_left v.cp]
#print axioms Index18.dm
#print axioms Index18.strip
#print axioms Index18.mS
#print axioms Index18.mF
#print axioms Index18.content
#print axioms Hit18.remove
#print axioms Index18.fullS
#print axioms Index18.cover
#print axioms Index18.coverF
end OeisA245212
