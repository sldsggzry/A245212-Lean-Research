import A245212Integer17
import A245212R18Index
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

theorem Index18.strictS {k m c d j : ℕ} (v : Index18 k m c d j) :
    B18 k*j+d < d*m.divisors.card := by
  have hh:=strict_i17 v.hit.big
  rw [i17,one_lt_div (by have := v.hit.pos;positivity)] at hh
  have hm : (m:ℤ)<S m:=by exact_mod_cast hh
  rw [v.factorS,show (m:ℤ)=(c:ℤ)*d by exact_mod_cast v.decomp] at hm
  have hc : (0:ℤ)<c:=by exact_mod_cast v.cp
  have ht:=(lt_of_mul_lt_mul_left hm hc.le)
  exact_mod_cast (by linarith only [ht] : (B18 k:ℤ)*j+d<d*(m.divisors.card:ℤ))

theorem odd_legacy18 {m : ℕ} (hm : Odd m) :
    (2:ℤ)∣P m-S m := by
  unfold P
  rw [S,ArithmeticFunction.sigma_one_apply,Nat.cast_sum]
  have hx : (m:ℤ)*m.divisors.card=∑ _i∈m.divisors,(m:ℤ) := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [hx,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro u h
  have ho:=hm.of_dvd_nat (Nat.dvd_of_mem_divisors h)
  rw [Nat.odd_iff] at ho hm
  omega

theorem odd_coeff18 (k : ℕ) : ¬(2:ℤ)∣(B18 k:ℤ) := by
  rintro hd
  have hh : (2:ℤ)∣(E18 k:ℤ) := by
    rw [←B18.mul,Nat.cast_mul];exact dvd_mul_of_dvd_right hd _
  rw [E18.raw,pow_succ] at hh
  ring_nf at hh;omega

theorem Index18.even {k m c d j : ℕ} (v : Index18 k m c d j) : 2∣j := by
  have hh:=odd_legacy18 v.hit.odd
  rw [v.first,←Nat.cast_mul,←Nat.cast_mul] at hh
  have he : 2∣c*(B18 k*j):=by exact_mod_cast hh
  have hc := Nat.odd_iff.mp (v.hit.odd.of_dvd_nat v.cm)
  have hb : ¬2∣B18 k := fun h=>odd_coeff18 k (by exact_mod_cast h)
  exact (Nat.prime_two.dvd_mul.mp ((Nat.prime_two.dvd_mul.mp he).resolve_left (by omega))).resolve_left hb

theorem Index18.doubleGap {k m c d j : ℕ} (v : Index18 k m c d j) :
    2*B18 k+d < d*m.divisors.card := by
  have h:=Nat.le_of_dvd v.jp v.even
  rw [Nat.mul_comm]
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) v.strictS

theorem Hit18.weight {k m : ℕ} (h : Hit18 k m) :
    (k:ℤ)*H m<P m-S m := by
  have hh:=h.line
  rw [E18.split,Nat.cast_add,Nat.cast_mul] at hh
  have ht : 0<((k+1:ℕ):ℤ)*H m:=mul_pos (by positivity) (H_pos h.big)
  apply lt_of_mul_lt_mul_left _ (show (0:ℤ)≤M18 k by positivity)
  linarith only [ht,hh]

theorem Hit18.tight {k m : ℕ} (h : Hit18 k m) :
    (k:ℤ)^2*S m<((k:ℤ)+1)^2*m := by
  have hs:=s5_pos h.pos
  have hh:=h.weight
  unfold H at hh
  have hf : (k:ℤ)*F m<((k:ℤ)+1)*P m:=by linarith only [hs,hh]
  have hx : ((k:ℤ)*F m)^2<(((k:ℤ)+1)*P m)^2:=
    pow_lt_pow_left₀ hf (mul_nonneg (by positivity) (f5_pos h.pos).le) (by decide)
  rw [mul_pow,mul_pow] at hx
  apply lt_of_mul_lt_mul_right _ (show (0:ℤ)≤(P m)^2 by positivity)
  have hz:=mul_le_mul_of_nonneg_left (abundancy_square5 h.pos) (sq_nonneg (k:ℤ))
  have hy:=mul_lt_mul_of_pos_left hx (show (0:ℤ)<m by exact_mod_cast h.pos)
  linarith only [hz,hy]

/-- Integrality of the odd weighted quotient forces exponentially many divisors. -/
theorem Hit18.mass {k m : ℕ} (h : Hit18 k m) (hf : (m:ℤ)∣F m) :
    ((k:ℤ)^2-2*k-1)*M18 k < (k:ℤ)*(k+1)*((m.divisors.card:ℤ)-2) := by
  have hm : (0:ℤ)<m:=by exact_mod_cast h.pos
  have hs:=strict_i17 h.big
  rw [i17,one_lt_div (by have:=h.pos;positivity)] at hs
  have hs' : (m:ℤ)<S m:=by exact_mod_cast hs
  have hp : (m:ℤ)∣P m:=dvd_mul_right _ _
  have hd : (m:ℤ)∣P m-(k:ℤ)*H m:=dvd_sub hp (dvd_mul_of_dvd_right (dvd_sub hf hp) _)
  have he : 2*(m:ℤ)≤P m-(k:ℤ)*H m := by
    obtain ⟨u,hu⟩:=hd
    have h0:=h.weight
    have hu1 : (m:ℤ)*1<(m:ℤ)*u := by linarith only [h0,hs',hu]
    have hu2 : 2≤u:=by have:=lt_of_mul_lt_mul_left hu1 hm.le;omega
    rw [hu,mul_comm 2];exact mul_le_mul_of_nonneg_left hu2 hm.le
  have hl:=h.line
  rw [E18.split,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hl
  have hh : (M18 k:ℤ)*(2*m-S m) ≤ ((k:ℤ)+1)*H m := by
    linarith only [hl,mul_le_mul_of_nonneg_left he (Int.natCast_nonneg (M18 k))]
  have ht:=h.tight
  have h1:=mul_le_mul_of_nonneg_left hh (sq_nonneg (k:ℤ))
  have h2:=mul_lt_mul_of_pos_left ht (show (0:ℤ)<M18 k by exact_mod_cast M18.pos k)
  have h3:=mul_le_mul_of_nonneg_left he (show (0:ℤ)≤(k:ℤ)*(k+1) by positivity)
  unfold P at h3
  apply lt_of_mul_lt_mul_right _ hm.le
  linarith only [h1,h2,h3]

theorem Hit18.heavy {k m : ℕ} (h : Hit18 k m) (hk : 6≤k) (hf : (m:ℤ)∣F m) :
    2^k+2 ≤ m.divisors.card := by
  have h1:=h.mass hf
  have h2 : (k:ℤ)*(k+1)≤2*((k:ℤ)^2-2*k-1):=by
    nlinarith [sq_nonneg ((k:ℤ)-6)]
  have hp : (0:ℤ)<(k:ℤ)*(k+1):=by positivity
  have h3:=mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg (M18 k))
  have h4 : (M18 k:ℤ)<2*((m.divisors.card:ℤ)-2):=by
    apply lt_of_mul_lt_mul_left _ hp.le;linarith only [h1,h3]
  rw [M18.raw,pow_succ] at h4
  have h5 : (2:ℤ)^k+2 ≤ (m.divisors.card:ℤ):=by omega
  exact_mod_cast h5
#print axioms Index18.strictS
#print axioms odd_legacy18
#print axioms odd_coeff18
#print axioms Index18.even
#print axioms Index18.doubleGap
#print axioms Hit18.weight
#print axioms Hit18.tight
#print axioms Hit18.mass
#print axioms Hit18.heavy
end OeisA245212
