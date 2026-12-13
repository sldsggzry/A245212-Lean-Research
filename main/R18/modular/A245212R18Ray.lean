import A245212Integer17
import A245212R18Base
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

/-- Local factors of the dyadic part. -/
def M18 (k : ℕ) := 2^(k+1)-1
def E18 (k : ℕ) := k*2^(k+1)+1
def U18 (k : ℕ) := Nat.gcd (M18 k) (E18 k)

theorem M18.pos (k : ℕ) : 0<M18 k := by
  have : (1:ℕ)<2^(k+1) := one_lt_pow₀ (by decide) (by omega)
  unfold M18;omega

theorem E18.pos (k : ℕ) : 0<E18 k := Nat.succ_pos _

theorem M18.raw (k : ℕ) : (M18 k:ℤ)=2^(k+1)-1 := by
  rw [M18,Nat.cast_sub (Nat.one_le_pow (k+1) 2 (by decide) : (1:ℕ)≤2^(k+1))]
  push_cast;rfl

theorem E18.raw (k : ℕ) : (E18 k:ℤ)=(k:ℤ)*2^(k+1)+1 := by
  unfold E18; push_cast;rfl

theorem E18.split (k : ℕ) : E18 k=k*M18 k+(k+1) := by
  apply Int.ofNat_inj.mp
  rw [E18.raw,Nat.cast_add,Nat.cast_mul,M18.raw];push_cast;ring

theorem U18.eq (k : ℕ) : U18 k=Nat.gcd (M18 k) (k+1) := by
  rw [U18,E18.split,Nat.add_comm (k*M18 k)]
  exact Nat.gcd_add_mul_right_right _ _ _

theorem U18.pos (k : ℕ) : 0<U18 k := Nat.gcd_pos_of_pos_left _ (M18.pos k)

theorem Hit18.line {k m : ℕ} (h : Hit18 k m) :
    (M18 k:ℤ)*(P m-S m)=(E18 k:ℤ)*H m := by
  have hh : D (2^k*m)=0:=sub_eq_zero.mpr h.eq
  rw [ray k h.odd] at hh
  rw [M18.raw,E18.raw]
  unfold L H at *
  linarith only [hh]

theorem primitive18 {a b : ℕ} (ha : 0<a) {x y : ℤ} (hy : 0<y)
    (h : (a:ℤ)*x=(b:ℤ)*y) :
    ∃ j : ℕ, 0<j ∧ x=((b/Nat.gcd a b:ℕ):ℤ)*j ∧ y=((a/Nat.gcd a b:ℕ):ℤ)*j := by
  let g:=Nat.gcd a b
  let p:=a/g
  let q:=b/g
  have hg : 0<g:=Nat.gcd_pos_of_pos_left _ ha
  have hp : 0<p:=Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) hg
  have hp' : 0<(p:ℤ):=by exact_mod_cast hp
  have h1 : g*p=a:=Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h2 : g*q=b:=Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hc : p.Coprime q:=Nat.coprime_div_gcd_div_gcd hg
  have h3 : (p:ℤ)*x=(q:ℤ)*y := by
    apply mul_left_cancel₀ (by positivity : (g:ℤ)≠0)
    rw [←mul_assoc,←Nat.cast_mul,h1,←mul_assoc,←Nat.cast_mul,h2,h]
  have hy' : (y.toNat:ℤ)=y:=Int.toNat_of_nonneg hy.le
  have hd : p∣q*y.toNat := by
    have hh : (p:ℤ)∣(q:ℤ)*(y.toNat:ℤ) := by
      rw [hy',←h3];exact dvd_mul_right _ _
    exact_mod_cast hh
  obtain ⟨j,hj⟩:=hc.dvd_of_dvd_mul_left hd
  have hyj : y=(p:ℤ)*j:=by rw [←hy',hj,Nat.cast_mul]
  refine ⟨j, Nat.pos_of_ne_zero (by intro h0;rw [h0] at hyj;norm_num at hyj;omega),?_,hyj⟩
  apply mul_left_cancel₀ hp'.ne'
  change (p:ℤ)*x=p*((q:ℤ)*j)
  rw [h3,hyj];ring

theorem Hit18.cancel {k m c : ℕ} (h : Hit18 k m)
    (hm : c∣m) (hs : (c:ℤ)∣S m) (hf : (c:ℤ)∣F m) :
    ∃ j : ℕ, 0<j ∧
      P m-S m=(c:ℤ)*(((E18 k/U18 k:ℕ):ℤ)*j) ∧
      H m=(c:ℤ)*(((M18 k/U18 k:ℕ):ℤ)*j) := by
  have hc : 0<c:=Nat.pos_of_dvd_of_pos hm h.pos
  have hc' : 0<(c:ℤ):=by exact_mod_cast hc
  have hp : (c:ℤ)∣P m:=dvd_mul_of_dvd_left (by exact_mod_cast hm : (c:ℤ)∣(m:ℤ)) _
  obtain ⟨x,hx⟩:=dvd_sub hp hs
  obtain ⟨y,hy⟩:=show (c:ℤ)∣H m from dvd_sub hf hp
  have hy' : 0<y:=pos_of_mul_pos_right (by rw [←hy];exact H_pos h.big : 0<(c:ℤ)*y) hc'.le
  have ht:=h.line
  rw [hx,hy,mul_left_comm,mul_left_comm (E18 k:ℤ)] at ht
  obtain ⟨j,hj,h1,h2⟩:=primitive18 (M18.pos _) hy' (mul_left_cancel₀ hc'.ne' ht)
  exact ⟨j,hj,by rw [hx,h1];rfl,by rw [hy,h2];rfl⟩

theorem Hit18.radius {k m c : ℕ} (h : Hit18 k m)
    (hm : c∣m) (hs : (c:ℤ)∣S m) (hf : (c:ℤ)∣F m) :
    c*(E18 k/U18 k+1)+m ≤ m*m.divisors.card := by
  obtain ⟨j,hj,hx,_⟩:=h.cancel hm hs hf
  have hh:=strict_i17 h.big
  rw [i17,one_lt_div (by have := h.pos;positivity)] at hh
  have hh' : (m:ℤ)<S m:=by exact_mod_cast hh
  have hd : (c:ℤ)∣S m-(m:ℤ):=dvd_sub hs (by exact_mod_cast hm)
  have h1:=Int.le_of_dvd (sub_pos.mpr hh') hd
  have h2 : c*(E18 k/U18 k)≤c*(E18 k/U18 k*j):=by
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hj)
  have h3 : (c:ℤ)*((E18 k/U18 k:ℕ):ℤ)≤P m-S m:=by rw [hx];exact_mod_cast h2
  unfold P at h3
  apply Int.ofNat_le.mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  linarith only [h1,h3]
#print axioms M18.pos
#print axioms E18.pos
#print axioms M18.raw
#print axioms E18.raw
#print axioms E18.split
#print axioms U18.eq
#print axioms U18.pos
#print axioms Hit18.line
#print axioms primitive18
#print axioms Hit18.cancel
#print axioms Hit18.radius
end OeisA245212
