import A245212Round7
import A245212R17Block
import A245212R17Rate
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

theorem odd_order17 {d h : ℕ} (hd : d=3 ∨ d=5) {x : ZMod d} (hh : Odd h)
    (hx : x^h=1) : x=1 := by
  have h4 : ∀ y : ZMod d, y=0 ∨ y^4=1 := by rcases hd with rfl|rfl <;> decide
  have h01 : (0 : ZMod d)≠1 := by rcases hd with rfl|rfl <;> decide
  obtain ⟨t,rfl⟩:=hh
  rcases h4 x with he|he
  · rw [he,zero_pow (by omega)] at hx;exact (h01 hx).elim
  have h2 : x^2=1 := by
    have hh:=congrArg (fun v:ZMod d => v^2) hx
    rw [←pow_mul,show (2*t+1)*2=4*t+2 by omega,pow_add,pow_mul,he,one_pow,one_mul,one_pow] at hh
    exact hh
  rwa [pow_succ,pow_mul,h2,one_pow,one_mul] at hx

theorem residue17 {p e d : ℕ} (hp : p.Prime) (hd : d=3 ∨ d=5) (he : Even e)
    (hs : (d:ℤ)∣S (p^e)) : (p:ℤ) ≡ 1 [ZMOD (d:ℤ)] := by
  have h0 : ((S (p^e):ℤ):ZMod d)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hs
  have hg:=congrArg (fun v:ℤ => (v:ZMod d)) (S_geom hp e)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_one,Int.cast_natCast,h0,mul_zero] at hg
  have h1 := odd_order17 hd (he.add_one) (sub_eq_zero.mp hg.symm)
  rw [Int.modEq_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [h1]

theorem linear17 {p d : ℕ} (hp : p.Prime) (hr : (p:ℤ) ≡ 1 [ZMOD (d:ℤ)]) (e : ℕ) :
    S (p^e) ≡ ((e:ℤ)+1) [ZMOD (d:ℤ)] ∧
    2*F (p^e) ≡ ((e:ℤ)+1)*((e:ℤ)+2) [ZMOD (d:ℤ)] := by
  induction e with
  | zero => rw [(SF_zero17 p).1,(SF_zero17 p).2];norm_num
  | succ e ih =>
    have ht : (p:ℤ)^(e+1) ≡ 1 [ZMOD (d:ℤ)] := by simpa using hr.pow (e+1)
    constructor
    · rw [S_step hp];push_cast
      exact ih.1.add ht
    · rw [F_step hp,P_pp hp,mul_add];push_cast
      have hh:=ih.2.add ((Int.ModEq.refl (n:=(d:ℤ)) 2).mul
        (ht.mul (Int.ModEq.refl ((e:ℤ)+1+1))))
      convert hh using 1
      ring

theorem firstPower17 {p e d : ℕ} (hp : p.Prime) (hd : d=3 ∨ d=5) (he : Even e)
    (hs : (d:ℤ)∣S (p^e)) : d∣e+1 ∧ (d:ℤ)∣F (p^e) := by
  have h := linear17 hp (residue17 hp hd he hs) e
  have h1:=h.1.dvd_iff.mp hs
  have h2:=h.2.dvd_iff.mpr (dvd_mul_of_dvd_left h1 _)
  rcases hd with rfl|rfl <;> constructor <;> omega

theorem lift17 {p : ℕ} {a : ℤ} (ha : (p:ℤ)=1+3*a) (e : ℕ) :
    (p:ℤ)^e ≡ 1+3*a*e [ZMOD 9] := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    apply (ih.mul (Int.ModEq.refl (p:ℤ))).trans
    rw [ha,Int.modEq_iff_dvd]
    exact ⟨-a*a*e,by push_cast;ring⟩

theorem quadratic17 {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : (p:ℤ)=1+3*a) (e : ℕ) :
    2*S (p^e) ≡ ((e:ℤ)+1)*(2+3*a*e) [ZMOD 9] ∧
    2*F (p^e) ≡ ((e:ℤ)+1)*((e:ℤ)+2)*(1+2*a*e) [ZMOD 9] := by
  induction e with
  | zero => rw [(SF_zero17 p).1,(SF_zero17 p).2];norm_num
  | succ e ih =>
    have ht:=lift17 ha (e+1)
    constructor
    · rw [S_step hp,mul_add]
      apply (ih.1.add ((Int.ModEq.refl 2).mul ht)).trans
      rw [Int.modEq_iff_dvd];exact ⟨0,by push_cast;ring⟩
    · rw [F_step hp,P_pp hp,mul_add]
      apply (ih.2.add ((Int.ModEq.refl 2).mul (ht.mul (Int.ModEq.refl (((e+1:ℕ):ℤ)+1))))).trans
      rw [Int.modEq_iff_dvd];exact ⟨0,by push_cast;ring⟩

theorem secondPower17 {p e : ℕ} (hp : p.Prime) (he : Even e)
    (hs : (9:ℤ)∣S (p^e)) : (9:ℤ)∣F (p^e) := by
  have h3 : ((3:ℕ):ℤ)∣S (p^e) := by omega
  have h := (firstPower17 hp (Or.inl rfl) he h3).1
  have ht:=residue17 hp (Or.inl rfl) he h3
  obtain ⟨a,ha⟩:=ht.symm.dvd
  have hh:=quadratic17 hp (a:=a) (by push_cast at ha;omega) e
  have hs9:=hh.1.dvd_iff.mp (show (9:ℤ)∣2*S (p^e) by omega)
  have hx : (9:ℤ)∣((e:ℤ)+1)*(3*a*e) := by
    obtain ⟨x,hx⟩:=h
    have heq : (e:ℤ)+1=3*x := by exact_mod_cast hx
    exact ⟨x*a*e,by rw [heq];ring⟩
  rw [mul_add] at hs9
  have he9 : (9:ℤ)∣((e:ℤ)+1) := by omega
  have hf:=hh.2.dvd_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left he9 _) _)
  omega
#print axioms odd_order17
#print axioms residue17
#print axioms linear17
#print axioms firstPower17
#print axioms lift17
#print axioms quadratic17
#print axioms secondPower17
end OeisA245212
