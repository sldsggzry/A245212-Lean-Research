import A245212Round7
import A245212R17Block
import A245212R17Affine
import A245212R17Loss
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

def Charge17 (u v : ℕ) (A B : ℚ) (n : ℕ) : Prop :=
  ∃ i j : ℕ, (2:ℤ)^i∣S n ∧ (2:ℤ)^j∣F n ∧ A^i * B^j ≤ r17 u v n

theorem charge_zero17 {u v n : ℕ} {A B : ℚ} (h : 1≤r17 u v n) : Charge17 u v A B n :=
  ⟨0,0,by simp,by simp,by simpa using h⟩

theorem charge_s17 {u v n i : ℕ} {A B : ℚ}
    (hd : (2:ℤ)^i∣S n) (h : A^i≤r17 u v n) : Charge17 u v A B n :=
  ⟨i,0,hd,by simp,by simpa using h⟩

theorem charge_f17 {u v n : ℕ} {A B : ℚ}
    (hd : (2:ℤ)∣F n) (h : B≤r17 u v n) : Charge17 u v A B n :=
  ⟨0,1,by simp,by simpa using hd,by simpa using h⟩

theorem combine_charge17 {u v n : ℕ} {A B : ℚ} (ha : 0<A) (hb : 0<B)
    (hn : 0<n) (localc : ∀ p e : ℕ, p.Prime → 0<e → Part17 n (p^e) → Charge17 u v A B (p^e)) :
    Charge17 u v A B n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact charge_zero17 (r17_one u v).ge
  | prime_pow p e hp he => exact localc p e hp he (Part17.refl _)
  | coprime x y hx hy hc ix iy =>
    have hx0 : 0<x := by omega
    have hy0 : 0<y := by omega
    have hpx : Part17 (x*y) x := ⟨_,hc,rfl⟩
    have hpy : Part17 (x*y) y := ⟨_,hc.symm,Nat.mul_comm _ _⟩
    obtain ⟨i,j,h1,h2,h3⟩:=ix hx0 (fun p e hp he hh => localc p e hp he (hpx.trans hh))
    obtain ⟨k,l,h4,h5,h6⟩:=iy hy0 (fun p e hp he hh => localc p e hp he (hpy.trans hh))
    refine ⟨i+k,j+l,?_,?_,?_⟩
    · rw [pow_add,S_mul hc];exact mul_dvd_mul h1 h4
    · rw [pow_add,F_mul hc];exact mul_dvd_mul h2 h5
    · rw [pow_add,pow_add,r17_mul hc]
      linarith only [mul_le_mul h3 h6 (by positivity) (r17_pos u v hx0).le]

theorem budget17 {u v n r s : ℕ} {A B : ℚ} (ha : 0<A) (ha1 : A≤1) (hb : 0<B) (hb1 : B≤1)
    (hs : ¬(2:ℤ)^(r+1) ∣ S n) (hf : ¬(2:ℤ)^(s+1) ∣ F n)
    (hc : Charge17 u v A B n) : A^r*B^s ≤ r17 u v n := by
  obtain ⟨i,j,h1,h2,h3⟩:=hc
  have hi : i≤r:=le_of_not_gt (fun h => hs ((pow_dvd_pow (2:ℤ) h).trans h1))
  have hj : j≤s:=le_of_not_gt (fun h => hf ((pow_dvd_pow (2:ℤ) h).trans h2))
  exact (mul_le_mul (pow_le_pow_of_le_one ha.le ha1 hi) (pow_le_pow_of_le_one hb.le hb1 hj)
    (by positivity) (by positivity)).trans h3

theorem odds17 {p : ℕ} (hp : p.Prime) (h : 3≤p) : Odd p :=
  hp.odd_of_ne_two (by omega)

def Large17 (t L : ℕ) : Prop := ∀ p : ℕ, p.Prime → p∣t → L≤p

def First17 (t : ℕ) (A : ℚ) : Prop :=
    ∀ p : ℕ, p.Prime → Part17 t (p^1) → A≤d17 (p^1) ∨
      ((4:ℤ)∣S (p^1) ∧ A^2≤d17 (p^1))

def AnyTwo17 (t : ℕ) := ∃ p : ℕ, p.Prime ∧ Part17 t (p^2)

theorem tail_budget17 {t : ℕ} {A B : ℚ} (ht : 0<t) (ha : 0<A) (hb : 0<B)
    (hL : Large17 t 11) (h1 : First17 t A)
    (h2 : B≤962/1000 ∨ ¬AnyTwo17 t) (h3 : A^2≤9/10 ∨ ¬(4:ℤ) ∣ S t) :
    Charge17 4 3 A B t := by
  apply combine_charge17 ha hb ht
  intro p e hp he hx
  have hl:=hL p hp (hx.pd he)
  have ho:=odds17 hp (by omega)
  rcases (show e=1 ∨ e=2 ∨ e=3 ∨ 4≤e by omega) with rfl|rfl|rfl|hh
  · rcases h1 p hp hx with h|⟨hs,h⟩
    · exact charge_s17 (i:=1) (by simpa using evenS17 hp ho 0) (by simpa using h)
    · exact charge_s17 (i:=2) (by simpa using hs) h
  · have h := h2.resolve_right (fun h => h ⟨p,hp,hx⟩)
    exact charge_f17 (evenF17 hp ho 0) (h.trans (loss_two11 hp hl))
  · have hm : (4:ℤ)∣S (p^3) := fourS17 hp ho 0
    have h := h3.resolve_right (fun h => h (hm.trans hx.sd))
    exact charge_s17 (i:=2) (by simpa using hm) (h.trans (quartic_rough17 hp hl 3))
  · exact charge_zero17 (quartic17 hp (by omega) hh (Or.inl (by omega)))

theorem normal17 {t : ℕ} (hL : Large17 t 11) : First17 t (931/1000) := by
  intro p hp hx
  have hl:=hL p hp (hx.pd (by omega))
  have ho:=Nat.odd_iff.mp (odds17 hp (by omega))
  by_cases h : 13≤p
  · exact Or.inl (loss_one13 hp h)
  exact Or.inr ⟨by rw [pponeS17 hp];omega,(by norm_num : (931/1000:ℚ)^2≤92/100).trans (loss_one11 hp hl)⟩

theorem boost17 {t : ℕ} (hL : Large17 t 11) (h13 : ¬(9:ℤ)∣F t) :
    First17 t (9459/10000) := by
  intro p hp hx
  have hl:=hL p hp (hx.pd (by omega))
  have ho:=Nat.odd_iff.mp (odds17 hp (by omega))
  by_cases h : 17≤p
  · exact Or.inl (loss_one17 hp h)
  have hp13 : p≠13 := by
    intro he
    apply h13
    exact dvd_trans (by rw [pponeF17 hp,he];norm_num) hx.fd
  exact Or.inr ⟨by rw [pponeS17 hp];omega,
    (by norm_num : (9459/10000:ℚ)^2≤92/100).trans (loss_one11 hp hl)⟩
#print axioms charge_zero17
#print axioms charge_s17
#print axioms charge_f17
#print axioms combine_charge17
#print axioms budget17
#print axioms odds17
#print axioms tail_budget17
#print axioms normal17
#print axioms boost17
end OeisA245212
