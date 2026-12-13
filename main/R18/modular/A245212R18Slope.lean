import A245212Integer17
import A245212R18Pair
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

def lift18 (x : ℚ) := 1+16/15*(x-1)

theorem lift18.pos {x : ℚ} (hx : 1≤x) : 0<lift18 x := by unfold lift18;linarith

theorem lift18.mul {x y : ℚ} (hx : 1≤x) (hy : 1≤y) :
    lift18 (x*y) ≤ lift18 x*lift18 y := by
  unfold lift18
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem localSlope18 {p e : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 5≤p) (he : 4≤e) :
    lift18 (i17 (p^e)) ≤ r17 4 2 (p^e) := by
  by_cases hs : p=5 ∧ e=4
  · obtain ⟨rfl,rfl⟩:=hs
    rw [lift18,r17,i17_pp,f17_pp ep5,ep5_4.1,ep5_4.2];norm_num
  have hl' : (5:ℚ)≤p:=by exact_mod_cast hl
  have he' : (4:ℚ)≤e:=by exact_mod_cast he
  rw [Nat.odd_iff] at ho
  have hx : (30/7:ℚ)*p≤(e+1:ℚ)*(p-1:ℚ):=by
    rcases (show 7≤p ∨ 5≤e by omega) with h|h
    · have : (7:ℚ)≤p:=by exact_mod_cast h
      nlinarith
    · have : (5:ℚ)≤e:=by exact_mod_cast h
      nlinarith
  have hf:=affine17 hp (by norm_num) hx
  have hi:=i17_one (Nat.pow_pos hp.pos (n:=e))
  obtain ⟨t,ht,h⟩:=exists_nonneg_add_of_le hi
  rw [r17,le_div_iff₀ (pow_pos (i17_pos (Nat.pow_pos hp.pos)) _)]
  refine le_trans ?_ (pow_le_pow_left₀ ?_ hf 4)
  · rw [←h,lift18]
    apply sub_nonneg.mp
    ring_nf;positivity
  · rw [←h];linarith

/-- The quartic estimate retains a strictly positive linear correction even
for products with arbitrarily many prime-power factors. -/
theorem slope18 {m : ℕ} (ho : Odd m) (hp : ¬3∣m)
    (hs : ¬(2:ℤ)∣S m) (hf : ¬(2:ℤ)∣F m) :
    lift18 (i17 m) ≤ r17 4 2 m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at ho
  | one => norm_num [r17_one,lift18,i17,S]
  | prime_pow p e hp' he =>
    have hd:=dvd_pow_self p he.ne'
    have hop:=ho.of_dvd_nat hd
    have h3 : p≠3:=by rintro rfl;exact hp hd
    have h2:=hp'.two_le
    have hpo:=Nat.odd_iff.mp hop
    exact localSlope18 hp' hop (by omega) (regular_one17 hp' hop he hs hf)
  | coprime x y hx hy hc ix iy =>
    have a:=ix (ho.of_dvd_nat (dvd_mul_right _ _))
      (fun h=>hp (dvd_mul_of_dvd_left h _))
      (fun h=>hs (by rw [S_mul hc];exact dvd_mul_of_dvd_left h _))
      (fun h=>hf (by rw [F_mul hc];exact dvd_mul_of_dvd_left h _))
    have b:=iy (ho.of_dvd_nat (dvd_mul_left _ _))
      (fun h=>hp (dvd_mul_of_dvd_right h _))
      (fun h=>hs (by rw [S_mul hc];exact dvd_mul_of_dvd_right h _))
      (fun h=>hf (by rw [F_mul hc];exact dvd_mul_of_dvd_right h _))
    have hx' : 0<x:=by omega
    have hy' : 0<y:=by omega
    rw [i17_mul hc,r17_mul hc]
    exact (lift18.mul (i17_one hx') (i17_one hy')).trans
      (mul_le_mul a b (lift18.pos (i17_one hy')).le (r17_pos 4 2 hx').le)

theorem Hit18.ratio {k m : ℕ} (h : Hit18 k m) {u : ℕ} (hu : 0<u) (v : ℕ) :
    r17 u v m < (2/f17 (2^k))^u/(i17 m)^v := by
  have hh:=h.fm
  rw [mul_comm] at hh
  have hl:=(lt_div_iff₀ (f17_pos (Nat.pow_pos Nat.prime_two.pos (n:=k)))).mpr hh
  rw [r17]
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hl (f17_pos h.pos).le hu.ne') (pow_pos (i17_pos h.pos) _)
#print axioms lift18.pos
#print axioms lift18.mul
#print axioms localSlope18
#print axioms slope18
#print axioms Hit18.ratio
end OeisA245212
