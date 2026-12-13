import A245212Supply19
import A245212R20Strip
import A245212R20Digit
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


theorem Hit18.digitIff20 {k m p:ℕ} (h:Hit18 k m) (hp:p.Prime) (hd:p∣m) :
    (p:ℤ)∣C20 k p ↔ p∣k+1 := by
  constructor
  · intro hu
    rcases h.digitOne20 hp hd hu with ht|ht <;> simp [ht]
  · intro ht
    have hu : (p:ℤ)∣(k:ℤ)+1:=by exact_mod_cast ht
    rw [raw20]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_sub hu (dvd_refl _)) _) (dvd_refl _)

theorem Hit18.nodouble20 {k m p e x:ℕ} (h:Hit18 k m) (v:Split17 m p e x) (he:2≤e) :
    ¬(p:ℤ)^2∣C20 k p := by
  intro hu
  obtain ⟨rfl,rfl⟩:=h.digitTwo20 v.pr (v.left.pd (by omega)) hu
  have hh:=(h.fiveNine20 v (by omega)).1
  omega

theorem Hit18.loss20 {k m p e x d:ℕ} (h:Hit18 k m) (v:Split17 m p e x) (he:0<e)
    (hd:d≤e) (hc:¬p∣k+1) :
    (p:ℤ)^d∣(E18 k:ℤ)*L x ↔ (p:ℤ)^d∣S x := by
  have hu:=mt (h.digitIff20 v.pr (v.left.pd he)).mp hc
  rw [transfer20 h v he hd,mul_comm (C20 k p)]
  exact ⟨cancel_unit20 v.pr hu,fun hv=>dvd_mul_of_dvd_left hv _⟩

theorem Hit18.resonant20 {k m p e x d:ℕ} (h:Hit18 k m) (v:Split17 m p e x)
    (hd:d+1≤e) (hc:p∣k+1) :
    (p:ℤ)^(d+1)∣(E18 k:ℤ)*L x ↔ (p:ℤ)^d∣S x := by
  have he : 0<e:=by omega
  obtain ⟨u,hu⟩:=(h.digitIff20 v.pr (v.left.pd he)).mpr hc
  rw [transfer20 h v he hd,hu,pow_succ,mul_comm ((p:ℤ)^d),mul_assoc,mul_dvd_mul_iff_left
    (show (p:ℤ)≠0 by exact_mod_cast v.pr.ne_zero),mul_comm u]
  rcases Nat.eq_zero_or_pos d with rfl|hd'
  · simp
  have hv : ¬(p:ℤ)∣u:=by
    intro hv
    apply h.nodouble20 v (by omega)
    rw [hu,pow_two]
    exact mul_dvd_mul (dvd_refl _) hv
  exact ⟨cancel_unit20 v.pr hv,fun hs=>dvd_mul_of_dvd_left hs _⟩

#print axioms Hit18.digitIff20
#print axioms Hit18.nodouble20
#print axioms Hit18.loss20
#print axioms Hit18.resonant20
end OeisA245212
