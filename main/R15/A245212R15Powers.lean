import A245212R14All
import A245212R15Coord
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

theorem bern15 (q n : ℕ) (hn : n≤q+1) :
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

theorem doubling15 (q n : ℕ) (hn : 2*n≤q+1) :
    (q+1)^n ≤ 2*q^n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
  have h := bern15 q n (by omega)
  nlinarith [Nat.mul_le_mul_right ((q+1)^n) (by omega : q+1≤2*(q+1-n))]

theorem exchange_step15 {p q : ℕ} (hp : 3≤p) (hq : p≤q) :
    (q+1)^p ≤ q^p*p := by
  rcases eq_or_lt_of_le hp with h|h
  · subst p
    obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hq
    rw [hv]
    nlinarith [Nat.zero_le (v^2),Nat.zero_le (v^3)]
  · have ha := doubling15 q (p/2) (by omega)
    have hb := doubling15 q (p-p/2) (by omega)
    calc
      _ = (q+1)^(p/2)*(q+1)^(p-p/2) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
      _ ≤ (2*q^(p/2))*(2*q^(p-p/2)) := Nat.mul_le_mul ha hb
      _ = (q^(p/2)*q^(p-p/2))*4 := by ring
      _ = q^p*4 := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
      _ ≤ _ := Nat.mul_le_mul_left _ h

theorem exchange15 {p q : ℕ} (hp : 3≤p) (hq : p≤q) :
    q^p ≤ p^q := by
  induction q, hq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hq ih =>
    rw [pow_succ p]
    exact (exchange_step15 hp hq).trans (Nat.mul_le_mul_right _ ih)

def expCap15 (d : ℕ) := 2^(2*d+2)

theorem expCap_bound15 {d n : ℕ} (h : 2^n≤n^d) : n < expCap15 d := by
  have hd : d+1≤2^d := Nat.lt_two_pow_self
  have hbig : 2*d*d+2*d<expCap15 d := by
    unfold expCap15
    rw [pow_add,mul_comm 2 d,pow_mul]
    nlinarith [Nat.mul_le_mul hd hd]
  have aux (m : ℕ) (hm : expCap15 d ≤ m) : m^d < 2^m := by
    induction m,hm using Nat.le_induction with
    | base =>
      change (2^(2*d+2))^d < 2^expCap15 d
      rw [←pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by nlinarith)
    | succ m hm ih =>
      have hstep := doubling15 m d (by nlinarith)
      rw [pow_succ 2]
      exact hstep.trans_lt (by omega)
  exact lt_of_not_ge (fun hh => (aux n hh).not_ge h)
#print axioms bern15
#print axioms doubling15
#print axioms exchange_step15
#print axioms exchange15
#print axioms expCap_bound15
end OeisA245212
