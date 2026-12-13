import A245212Denominator18
import A245212R19Dual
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

def SupportSum19 (g : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ p ∈ m.primeFactors, g p (m.factorization p)

theorem SupportSum19.mul (g : ℕ → ℕ → ℕ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    SupportSum19 g (x*y) = SupportSum19 g x + SupportSum19 g y := by
  unfold SupportSum19
  rw [Nat.primeFactors_mul hx.ne' hy.ne', Finset.sum_union hc.disjoint_primeFactors]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ y from fun hd =>
          Finset.disjoint_left.mp hc.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hy.ne'⟩)), add_zero]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ x from fun hd =>
          Finset.disjoint_left.mp hc.symm.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,hx.ne'⟩)), zero_add]

theorem SupportSum19.pp (g : ℕ → ℕ → ℕ) {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    SupportSum19 g (p^e) = g p e := by
  simp only [SupportSum19, Nat.primeFactors_prime_pow he.ne' hp,
    hp.factorization_pow, Finset.sum_singleton, Finsupp.single_eq_same]

def Acount19 (n:ℕ) : ℕ := SupportSum19 (fun p e=>if p%3=1 ∧ e%3=1 then 1 else 0) n
def Bcount19 (n:ℕ) : ℕ := SupportSum19 (fun p e=>if p%3=2 ∧ e%3=1 then 1 else 0) n
def Ccount19 (n:ℕ) : ℕ := SupportSum19 (fun p e=>if p%3=2 ∧ e%3=2 then 1 else 0) n
def Wcount19 (n:ℕ) : ℕ := Acount19 n+Bcount19 n

structure Signs19 (n : ℕ) : Prop where
  fd : (3:ℤ)^Wcount19 n∣F n
  pd : (3:ℤ)^Ccount19 n∣P n
  s : S n ≡ (-1:ℤ)^Acount19 n [ZMOD 3]
  f : Wcount19 n=0 → F n ≡ (-1:ℤ)^Ccount19 n [ZMOD 3]
  p : ¬(3:ℤ)∣P n → P n ≡ (-1:ℤ)^Wcount19 n [ZMOD 3]

theorem Wcount19.mul {x y : ℕ} (hx : 0<x) (hy : 0<y) (hc : x.Coprime y) :
    Wcount19 (x*y) = Wcount19 x + Wcount19 y := by
  unfold Wcount19 Acount19 Bcount19
  rw [SupportSum19.mul _ hx hy hc,SupportSum19.mul _ hx hy hc]
  omega

theorem Signs19.mul {x y : ℕ} (hx : 0<x) (hy : 0<y) (hc : x.Coprime y)
    (a : Signs19 x) (b : Signs19 y) : Signs19 (x*y) := by
  have ha : Acount19 (x*y)=Acount19 x+Acount19 y:=SupportSum19.mul _ hx hy hc
  have hc' : Ccount19 (x*y)=Ccount19 x+Ccount19 y:=SupportSum19.mul _ hx hy hc
  have hw:=Wcount19.mul hx hy hc
  constructor
  · rw [hw,pow_add,F_mul hc];exact mul_dvd_mul a.fd b.fd
  · rw [hc',pow_add,P_mul hc];exact mul_dvd_mul a.pd b.pd
  · rw [ha,pow_add,S_mul hc];exact a.s.mul b.s
  · intro hn;rw [hc',pow_add,F_mul hc];exact (a.f (by omega)).mul (b.f (by omega))
  · rw [hw,pow_add,P_mul hc]
    intro ht
    exact (a.p (fun hd=>ht (dvd_mul_of_dvd_left hd _))).mul (b.p (fun hd=>ht (dvd_mul_of_dvd_right hd _)))

theorem signs_three19 {e : ℕ} (he : 0<e) : Signs19 (3^e) := by
  have h0 : (3:ℤ)∣(3:ℤ)^e:=dvd_pow_self _ he.ne'
  have hh:=S_geom ep3 e
  rw [pow_succ] at hh
  have hl:=L_pp ep3 e
  unfold L at hl
  have hp : (3:ℤ)∣P (3^e):=by rw [P_pp ep3];exact dvd_mul_of_dvd_left h0 _
  have hs : S (3^e) ≡ 1 [ZMOD 3]:=by unfold Int.ModEq;norm_num at hh ⊢;omega
  have hf : F (3^e) ≡ 1 [ZMOD 3]:=by unfold Int.ModEq at *;norm_num at hl ⊢;omega
  constructor <;> simp [Wcount19,Acount19,Bcount19,Ccount19,SupportSum19.pp _ ep3 he,hp,hs,hf]

#print axioms SupportSum19.mul
#print axioms SupportSum19.pp
#print axioms Wcount19.mul
#print axioms Signs19.mul
#print axioms signs_three19
end OeisA245212
