import A245212Integer17
import A245212R18Five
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

theorem Hit18.twoFactors {k m : ℕ} (h : Hit18 k m) : 2≤m.primeFactors.card := by
  by_contra! hh
  obtain ⟨p,e,hp,hm⟩:=one_block6 h.big (by omega)
  have ho:=h.odd.of_dvd_nat (show p∣m by rw [hm];exact dvd_pow_self _ (Nat.succ_ne_zero _))
  have heq:=h.eq
  rw [hm] at heq
  exact exclude_one_odd_prime k hp ho (Nat.succ_pos _) heq

theorem Hit18.layer {k m : ℕ} (h : Hit18 k m) :
    H m < ((m.divisors.card:ℤ)-(2:ℤ)^(m.primeFactors.card-1))*(S m-m) := by
  have ht:=support_cut6 h.big h.twoFactors
  dsimp only at ht
  rw [D_eq h.pos,P] at ht
  unfold H P
  linarith only [ht]

theorem Hit18.layer2 {k m : ℕ} (h : Hit18 k m) :
    H m < ((m.divisors.card:ℤ)-2)*(S m-m) := by
  have hm:=strict_i17 h.big
  rw [i17,one_lt_div (by have:=h.pos;positivity)] at hm
  have hs : (m:ℤ)<S m:=by exact_mod_cast hm
  have h2 : (2:ℤ)≤(2:ℤ)^(m.primeFactors.card-1):=by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2)
      (show 1≤m.primeFactors.card-1 by have:=h.twoFactors;omega)
  exact h.layer.trans_le (mul_le_mul_of_nonneg_right (by linarith only [h2]) (sub_nonneg.mpr hs.le))

theorem Hit18.lower {k m : ℕ} (h : Hit18 k m) :
    (M18 k:ℤ)*m<(E18 k:ℤ)*(S m-m) := by
  have hm:=strict_i17 h.big
  rw [i17,one_lt_div (by have:=h.pos;positivity)] at hm
  have hs : (m:ℤ)<S m:=by exact_mod_cast hm
  have he : M18 k≤E18 k:=by
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · decide
    rw [E18.split]
    exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_add_right _ _)
  have hub:=mul_le_mul_of_nonneg_right (show (M18 k:ℤ)≤E18 k by exact_mod_cast he) (sub_nonneg.mpr hs.le)
  have ht:=mul_lt_mul_of_pos_left h.layer2 (show (0:ℤ)<E18 k by exact_mod_cast E18.pos _)
  have heq:=h.line
  unfold P at heq
  have hτ:=tau_floor6 h.pos
  have hw : 2^2≤m.divisors.card:=(Nat.pow_le_pow_right (by decide : 0<2) h.twoFactors).trans hτ
  apply lt_of_mul_lt_mul_right _ (by omega : (0:ℤ)≤(m.divisors.card:ℤ)-1)
  linarith only [ht,heq,hub]

/-- For the denominator s of S(m)/m in lowest terms (or any denominator
dividing m), the numerator exceeds s by at least three. -/
theorem Hit18.minNumerator {k m s a : ℕ} (h : Hit18 k m) (hs : s∣m)
    (hr : (s:ℤ)*S m=(a:ℤ)*m) : s+3≤a := by
  have h0:=h.pos
  have hs0:=Nat.pos_of_dvd_of_pos hs h0
  have h1 : i17 m=(a:ℚ)/s:=by
    rw [i17,div_eq_div_iff (by positivity) (by positivity),mul_comm]
    exact_mod_cast hr
  have ha:=strict_i17 h.big
  rw [h1,one_lt_div (by positivity)] at ha
  have ha' : s<a:=by exact_mod_cast ha
  have hs1 : s≠1:=by
    intro hh;rw [hh,Nat.cast_one,one_mul,mul_comm] at hr
    exact h.missS ⟨a,by exact_mod_cast hr⟩
  obtain ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd hs1
  have hh:=(h.strict hp (hd.trans hs)).trans_eq h1
  rw [i17_pp,pponeS17 hp] at hh
  have hp0:=hp.pos
  norm_num at hh
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hh
  have h2 : (1+p)*s<a*p:=by exact_mod_cast hh
  have h3:=Nat.le_of_dvd hs0 hd
  have ha2 : s+1<a:=by nlinarith
  by_contra! ht
  have ha3 : a=s+2:=by omega
  have hm:=Nat.odd_iff.mp h.odd
  have ho:=Nat.odd_iff.mp (h.odd.of_dvd_nat hs)
  have hh : ¬(2:ℤ)∣S m:=by
    intro he
    have hu := dvd_mul_of_dvd_right he (s:ℤ)
    rw [hr] at hu
    have hx:=Nat.prime_two.dvd_mul.mp (by exact_mod_cast hu : 2∣a*m)
    omega
  obtain ⟨u,v,_⟩:=four_global18 h.odd hh (h.twin hh)
  have hx:=dvd_sub (dvd_mul_of_dvd_left u (s:ℤ)) (dvd_mul_of_dvd_left v (a:ℤ))
  rw [show (S m-1)*(s:ℤ)-((m:ℤ)-1)*a=(a:ℤ)-s by linarith only [hr]] at hx
  omega

theorem Hit18.denominator {k m s a : ℕ} (h : Hit18 k m) (hs : s∣m)
    (hr : (s:ℤ)*S m=(a:ℤ)*m) : 3*k≤2*s+1 := by
  have hn:=h.minNumerator hs hr
  have hh:=mul_lt_mul_of_pos_left h.tight
    (show (0:ℤ)<s by exact_mod_cast Nat.pos_of_dvd_of_pos hs h.pos)
  have ht:=congrArg (fun x:ℤ=>(k:ℤ)^2*x) hr
  have hl : (k:ℤ)^2*a<((k:ℤ)+1)^2*s:=by
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg m)
    linarith only [hh,ht]
  have ha : (s:ℤ)+3≤a:=by exact_mod_cast hn
  have hz : 3*(k:ℤ)^2<(2*(k:ℤ)+1)*s:=by
    linarith only [hl,mul_le_mul_of_nonneg_left ha (sq_nonneg (k:ℤ))]
  by_contra! he
  have hb : 2*(s:ℤ)+2≤3*k:=by omega
  linarith only [hz,mul_le_mul_of_nonneg_left hb (show (0:ℤ)≤2*(k:ℤ)+1 by positivity),
    Int.natCast_nonneg k]
#print axioms Hit18.twoFactors
#print axioms Hit18.layer
#print axioms Hit18.layer2
#print axioms Hit18.lower
#print axioms Hit18.minNumerator
#print axioms Hit18.denominator
end OeisA245212
