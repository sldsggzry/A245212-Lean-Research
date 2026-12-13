import A245212R10All
import A245212R11Shape

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- A common divisor smaller than both remaining primes must already
divide the leading coefficient; this works for composite divisors too. -/
theorem small_common11 {A v w t r d : ℕ}
    (p : Pair10 A (3*v+w) (4*v+w) (2*v+w) (v+w) t r)
    (hd : 0<d) (ht : d<t) (hv : d ∣ v) (hw : d ∣ w) : d ∣ A := by
  have hb : d ∣ 3*v+w := dvd_add (dvd_mul_of_dvd_right hv 3) hw
  have hc : d ∣ 4*v+w := dvd_add (dvd_mul_of_dvd_right hv 4) hw
  have he : d ∣ A*t^2*r := by
    rw [p.symm]
    exact dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left hc _)
  have ct := (p.ht.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd ht)).symm
  have cr := (p.hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (ht.trans p.tr))).symm
  exact (ct.pow_right 2).dvd_of_dvd_mul_right (cr.dvd_of_dvd_mul_right he)

theorem unblock11 {a b c m : ℕ}
    (h : ∀ d : ℕ, 0<d → d≤m → d ∣ b → d ∣ c → d ∣ a) :
    blocked11 a b c m=false := by
  unfold blocked11
  by_cases hp : 0<Nat.gcd b c
  · by_cases hm : Nat.gcd b c≤m
    · have he := Nat.mod_eq_zero_of_dvd (h _ hp hm (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
      simp [he]
    · simp [hm]
  · simp [hp]

theorem two_unblocked11 {h x y z w : ℕ} (p : Constraints11 h x y z w) :
    blocked11 (A11 h x y) (v11 h x y) (w11 h x y) y=false := by
  apply unblock11
  intro d hd hle hv hw
  exact small_common11 p.pair hd (hle.trans_lt p.yz) hv hw

theorem one_unblocked11 {h x y z w : ℕ} (p : Constraints11 h x y z w) :
    blocked11 (G11 h x) (V11 h x) (W11 h x) (lowY11 h x)=false := by
  apply unblock11
  intro d hd hle hv hw
  have hy := hle.trans_lt p.yl
  have hv' : d ∣ v11 h x y := dvd_mul_of_dvd_left hv _
  have hw' : d ∣ w11 h x y := dvd_mul_of_dvd_left hw _
  have ha := small_common11 p.pair hd (hy.trans p.yz) hv' hw'
  have hb := dvd_add ha (dvd_add (dvd_mul_of_dvd_right hv' 6) hw')
  have hp := p.pair.ha
  unfold A11 at hb hp
  rw [Nat.sub_add_cancel (Nat.lt_of_sub_pos hp).le] at hb
  exact (p.yp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hy)).symm.dvd_of_dvd_mul_right hb

/-- A representative entire prefix eliminated before generating any
of its many possible third-prime positions. -/
theorem example11 :
    blocked11 (G11 60 41) (V11 60 41) (W11 60 41) (lowY11 60 41)=true := by decide +kernel
#print axioms small_common11
#print axioms unblock11
#print axioms two_unblocked11
#print axioms one_unblocked11
#print axioms example11
end OeisA245212
