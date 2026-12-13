import A245212Clocks20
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

theorem bern21 (q n : ℕ) (hn : n≤q+1) :
    (q+1-n)*(q+1)^n ≤ (q+1)*q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ q,←mul_assoc,←mul_assoc]
    have hh : (q+1-(n+1))*(q+1) ≤ (q+1-n)*q := by
      have h : q+1-n = (q+1-(n+1))+1 := by omega
      rw [h]
      nlinarith [show q+1-(n+1)≤q by omega]
    calc
      _ = ((q+1-(n+1))*(q+1))*(q+1)^n := by ring
      _ ≤ ((q+1-n)*q)*(q+1)^n := Nat.mul_le_mul_right _ hh
      _ = (q+1-n)*(q+1)^n*q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (ih (by omega))

theorem doubling21 (q n : ℕ) (hn : 2*n≤q+1) :
    (q+1)^n ≤ 2*q^n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
  have h := bern21 q n (by omega)
  nlinarith [Nat.mul_le_mul_right ((q+1)^n) (by omega : q+1≤2*(q+1-n))]

theorem exchange_step21 {p q : ℕ} (hp : 3≤p) (hq : p≤q) :
    (q+1)^p ≤ q^p*p := by
  rcases eq_or_lt_of_le hp with h|h
  · subst p
    obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hq
    rw [hv]
    nlinarith [Nat.zero_le (v^2),Nat.zero_le (v^3)]
  · have ha := doubling21 q (p/2) (by omega)
    have hb := doubling21 q (p-p/2) (by omega)
    calc
      _ = (q+1)^(p/2)*(q+1)^(p-p/2) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
      _ ≤ (2*q^(p/2))*(2*q^(p-p/2)) := Nat.mul_le_mul ha hb
      _ = (q^(p/2)*q^(p-p/2))*4 := by ring
      _ = q^p*4 := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
      _ ≤ _ := Nat.mul_le_mul_left _ h

theorem exchange21 {p q : ℕ} (hp : 3≤p) (hq : p≤q) :
    q^p ≤ p^q := by
  induction q, hq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hq ih =>
    rw [pow_succ p]
    exact (exchange_step21 hp hq).trans (Nat.mul_le_mul_right _ ih)


theorem power_growth21 (h:ℕ) : (h+3)^4≤256*2^h := by
  by_cases hs:h≤3
  · rcases (show h=0 ∨ h=1 ∨ h=2 ∨ h=3 by omega) with rfl|rfl|rfl|rfl <;> decide
  have hs':4≤h:=by omega
  clear hs
  induction h,hs' using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    have hh' : (h+1+3)^4 ≤ 2*(h+3)^4 := by
      obtain ⟨a,ha⟩:=Nat.exists_eq_add_of_le hh
      rw [ha]
      nlinarith [Nat.zero_le (a^2),Nat.zero_le (a^3),Nat.zero_le (a^4)]
    rw [pow_succ 2]
    exact hh'.trans (by linarith only [ih])

theorem high_shift21 {p q j l:ℕ} (hp:2≤p) (hpq:p<q) (hl:2≤l) (hd:q∣j)
    (hj:0<j) (hc:l≤p-1) : 2*q^l ≤ p^j := by
  have hq:=Nat.le_of_dvd hj hd
  have h0 : 2*q^l≤q^(l+1):=by rw [pow_succ,Nat.mul_comm];exact Nat.mul_le_mul_left _ (by omega)
  exact h0.trans ((Nat.pow_le_pow_right (by omega) (by omega:l+1≤p)).trans
    ((exchange21 (by omega) hpq.le).trans (Nat.pow_le_pow_right (by omega) hq)))

theorem low_shift21 {p q j l:ℕ} (hp:2≤p) (hpq:p<q) (hl:2≤l) (hd:q∣l)
    (hc:j≤q-1) : 2*p^j ≤ q^l := by
  have hq:=Nat.le_of_dvd (show 0<l by omega) hd
  have h0 : 2*p^j≤p^(j+1):=by rw [pow_succ,Nat.mul_comm];exact Nat.mul_le_mul_left _ hp
  exact h0.trans ((Nat.pow_le_pow_left hpq.le _).trans (Nat.pow_le_pow_right (by omega) (by omega)))

#print axioms bern21
#print axioms doubling21
#print axioms exchange_step21
#print axioms exchange21
#print axioms power_growth21
#print axioms high_shift21
#print axioms low_shift21
end OeisA245212
