import A245212Denominator18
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

/-- A price attached to each of the exceptional primes is payable at
most once. This handles unboundedly many prime factors outside the list. -/
def Coupons19 (T : Finset ℕ) (w : ℕ→ℚ) (n : ℕ) :=
  ∏ p∈T,if p∣n then w p else 1

structure Prices19 (T : Finset ℕ) (w : ℕ→ℚ) (s f t : ℚ) : Prop where
  special : ∀ p∈T, Nat.Prime p ∧ 0<w p ∧ w p≤1
  s0 : 0<s
  f0 : 0<f
  t0 : 0<t
  s1 : s≤1
  f1 : f≤1
  t1 : t≤1

theorem Prices19.pos {T w s f t} (h : Prices19 T w s f t) (n : ℕ) : 0<Coupons19 T w n := by
  apply Finset.prod_pos
  intro p hp
  split_ifs
  · exact (h.special p hp).2.1
  · exact zero_lt_one

theorem Prices19.one {T w s f t} (h : Prices19 T w s f t) : Coupons19 T w 1=1 := by
  apply Finset.prod_eq_one;intro p hp
  exact if_neg (fun hu=>(h.special p hp).1.ne_one (Nat.eq_one_of_dvd_one hu))

theorem Prices19.floor {T w s f t} (h : Prices19 T w s f t) (n : ℕ) :
    ∏ p∈T,w p ≤ Coupons19 T w n := by
  apply Finset.prod_le_prod
  · intro p hp;exact (h.special p hp).2.1.le
  · intro p hp;split_ifs
    · exact le_rfl
    · exact (h.special p hp).2.2

theorem Prices19.pp {T w s f t} (h : Prices19 T w s f t)
    {p e : ℕ} (hp : p.Prime) (he : 0<e) :
    Coupons19 T w (p^e)=(if p∈T then w p else 1) := by
  have hx (q : ℕ) (hq : q∈T) (hne : q≠p) : ¬q∣p^e:=by
    intro hd
    have hh:=(h.special q hq).1
    exact hne ((Nat.dvd_prime hp).mp (hh.dvd_of_dvd_pow hd) |>.resolve_left hh.ne_one)
  unfold Coupons19
  split_ifs with hu
  · rw [Finset.prod_eq_single_of_mem p hu (fun q hq hn=>if_neg (hx q hq hn)),if_pos (dvd_pow_self _ he.ne')]
  · apply Finset.prod_eq_one; intro q hq
    exact if_neg (hx q hq (fun he=>hu (he ▸ hq)))

theorem Prices19.mul {T w s f t} (h : Prices19 T w s f t)
    {x y : ℕ} (hc : x.Coprime y) :
    Coupons19 T w (x*y)=Coupons19 T w x * Coupons19 T w y := by
  rw [Coupons19,Coupons19,Coupons19,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl;intro p hp
  have hp':=(h.special p hp).1
  simp only [hp'.dvd_mul]
  by_cases h1 : p∣x
  · have h2:=hp'.coprime_iff_not_dvd.mp (hc.of_dvd_left h1)
    simp [h1,h2]
  · simp [h1]

def Wallet19 (u v : ℕ) (T : Finset ℕ) (w : ℕ→ℚ) (s f t : ℚ) (n : ℕ) : Prop :=
  ∃ i j l : ℕ, (2:ℤ)^i∣S n ∧ (2:ℤ)^j∣F n ∧ 5^l∣n.divisors.card ∧
    Coupons19 T w n * (s^i*f^j*t^l) ≤ r17 u v n

def Local19 (u v : ℕ) (T : Finset ℕ) (w : ℕ→ℚ) (s f t : ℚ) (p e : ℕ) : Prop :=
  ∃ i j l : ℕ, (2:ℤ)^i∣S (p^e) ∧ (2:ℤ)^j∣F (p^e) ∧ 5^l∣e+1 ∧
    (if p∈T then w p else 1) * (s^i*f^j*t^l) ≤ r17 u v (p^e)

theorem Prices19.combine {u v T w s f t} (h : Prices19 T w s f t)
    {n : ℕ} (hn : 0<n)
    (localc : ∀ p e, Nat.Prime p → 0<e → Part17 n (p^e) → Local19 u v T w s f t p e) :
    Wallet19 u v T w s f t n := by
  have hs:=h.s0
  have hf:=h.f0
  have ht:=h.t0
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0,0,0,by simp,by simp,by simp,by simp [h.one,r17_one]⟩
  | prime_pow p e hp he =>
    obtain ⟨i,j,l,ha,hb,hc,hd⟩:=localc p e hp he (Part17.refl _)
    exact ⟨i,j,l,ha,hb,(by rw [Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range];exact hc),
      by rw [h.pp hp he];exact hd⟩
  | coprime x y hx hy hc ix iy =>
    have hx0 : 0<x:=by omega
    have hy0 : 0<y:=by omega
    have hpx : Part17 (x*y) x:=⟨_,hc,rfl⟩
    have hpy : Part17 (x*y) y:=⟨_,hc.symm,Nat.mul_comm _ _⟩
    obtain ⟨i,j,l,h1,h2,h3,h4⟩:=ix hx0 (fun p e hp he hh=>localc p e hp he (hpx.trans hh))
    obtain ⟨a,b,c,h5,h6,h7,h8⟩:=iy hy0 (fun p e hp he hh=>localc p e hp he (hpy.trans hh))
    refine ⟨i+a,j+b,l+c,?_,?_,?_,?_⟩
    · rw [pow_add,S_mul hc];exact mul_dvd_mul h1 h5
    · rw [pow_add,F_mul hc];exact mul_dvd_mul h2 h6
    · rw [pow_add,hc.card_divisors_mul];exact mul_dvd_mul h3 h7
    · rw [h.mul hc,pow_add,pow_add,pow_add,r17_mul hc]
      have hq:=h.pos y
      have hr:=mul_le_mul h4 h8 (by positivity) (r17_pos u v hx0).le
      apply le_trans _ hr;exact le_of_eq (by ring)

theorem Prices19.finish {u v T w s f t} (h : Prices19 T w s f t)
    {n I J L : ℕ} (hs : ¬(2:ℤ)^(I+1)∣S n) (hf : ¬(2:ℤ)^(J+1)∣F n)
    (ht : ¬5^(L+1)∣n.divisors.card) (hc : Wallet19 u v T w s f t n) :
    (∏ p∈T,w p) * (s^I*f^J*t^L) ≤ r17 u v n := by
  obtain ⟨i,j,l,h1,h2,h3,h4⟩:=hc
  have hi : i≤I:=le_of_not_gt (fun h=>hs ((pow_dvd_pow _ h).trans h1))
  have hj : j≤J:=le_of_not_gt (fun h=>hf ((pow_dvd_pow _ h).trans h2))
  have hl : l≤L:=le_of_not_gt (fun h=>ht ((pow_dvd_pow _ h).trans h3))
  have s0:=h.s0
  have f0:=h.f0
  have t0:=h.t0
  exact (mul_le_mul (h.floor n) (mul_le_mul
    (mul_le_mul (pow_le_pow_of_le_one s0.le h.s1 hi) (pow_le_pow_of_le_one f0.le h.f1 hj)
      (by positivity) (by positivity)) (pow_le_pow_of_le_one t0.le h.t1 hl)
    (by positivity) (by positivity)) (by positivity) (h.pos n).le).trans h4

theorem Prices19.no5 {u v T w s f} (h : Prices19 T w s f 1)
    {n I J : ℕ} (hn : 0<n) (hs : ¬(2:ℤ)^(I+1)∣S n) (hf : ¬(2:ℤ)^(J+1)∣F n)
    (hc : Wallet19 u v T w s f 1 n) :
    (∏ p∈T,w p) * (s^I*f^J) ≤ r17 u v n := by
  have hτ : 0<n.divisors.card:=Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩
  have ht : ¬5^(n.divisors.card+1)∣n.divisors.card:=by
    intro hd
    have hh:=Nat.le_of_dvd hτ hd
    have hi : n.divisors.card<2^n.divisors.card:=Nat.lt_two_pow_self
    have hu:=(Nat.pow_le_pow_left (by decide : 2≤5) n.divisors.card).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    omega
  simpa using h.finish hs hf ht hc

theorem Prices19.face {T w s f t} (h : Prices19 T w s f t) (p : ℕ) :
    (if p∈T then w p else 1)≤1 := by
  split_ifs with hp
  · exact (h.special p hp).2.2
  · exact le_rfl

theorem Prices19.basic {u v T w s f t p e} (h : Prices19 T w s f t)
    (hh : 1≤r17 u v (p^e)) : Local19 u v T w s f t p e := by
  exact ⟨0,0,0,by simp,by simp,by simp,by simpa using (h.face p).trans hh⟩
#print axioms Prices19.pos
#print axioms Prices19.one
#print axioms Prices19.floor
#print axioms Prices19.pp
#print axioms Prices19.mul
#print axioms Prices19.combine
#print axioms Prices19.finish
#print axioms Prices19.no5
#print axioms Prices19.face
#print axioms Prices19.basic
end OeisA245212
