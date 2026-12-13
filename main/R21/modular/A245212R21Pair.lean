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


structure Pair21 (p q x e b:ℕ) extends Hit20 p q x e b where
  hp:p.Prime
  hq:q.Prime
  lt:p<q
  pos:0<x
  cop:(p*q).Coprime x

theorem Pair21.q3 {p q x e b:ℕ} (v:Pair21 p q x e b) : 3≤q := by
  have:=v.hp.two_le;have:=v.lt;omega

theorem Pair21.pq {p q x e b:ℕ} (v:Pair21 p q x e b) : p.Coprime q :=
  (Nat.coprime_primes v.hp v.hq).mpr v.lt.ne

theorem Pair21.px {p q x e b:ℕ} (v:Pair21 p q x e b) : p.Coprime x :=
  v.cop.of_dvd_left (dvd_mul_right _ _)

theorem Pair21.qx {p q x e b:ℕ} (v:Pair21 p q x e b) : q.Coprime x :=
  v.cop.of_dvd_left (dvd_mul_left _ _)

theorem Pair21.big {p q x e b:ℕ} (v:Pair21 p q x e b) : 1<x := by
  by_contra! hx
  have h1:x=1:=by have:=v.pos;omega
  subst x
  have ha:=v.eq
  rw [Nat.mul_one] at ha
  have hqo:=odds17 v.hq v.q3
  by_cases h:p=2
  · subst p;exact exclude_one_odd_prime e v.hq hqo v.hb ha
  · obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero v.he.ne'
    obtain ⟨c,rfl⟩:=Nat.exists_eq_succ_of_ne_zero v.hb.ne'
    exact (odd_two_prime_strict v.hp v.hq (v.hp.odd_of_ne_two h) hqo v.lt a c).ne' ha

theorem ratio21 {x:ℕ} (hx:1<x) : 3*S x≤2*F x := by
  obtain ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd hx.ne'
  obtain ⟨e,y,v⟩:=split17 (by omega:x>0) hp
  have he:=v.powpos hd
  have hi : 3*S (p^e)≤2*F (p^e):=by
    by_cases h:e=1
    · subst e;rw [pponeS17 hp,pponeF17 hp];have:=hp.two_le;omega
    have hs:=s5_pos (Nat.pow_pos hp.pos (n:=e))
    have hu:=(mul_le_mul_of_nonneg_right (show (2:ℤ)≤e by omega) hs.le).trans_lt
      (fp5_exponent20 hp e)
    linarith
  rw [v.s,v.f,←mul_assoc,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right hi (s5_pos v.pos).le).trans
    (mul_le_mul_of_nonneg_left (fs5 v.pos) (mul_nonneg (by norm_num) (f5_pos (Nat.pow_pos hp.pos)).le))

theorem F_exact21 {p:ℕ} (hp:p.Prime) (e:ℕ) :
    ((p:ℤ)-1)^2*F (p^e)=(p:ℤ)^(e+1)*(((p:ℤ)-1)*((e:ℤ)+1)-1)+1 := by
  have h:=coefficient20 hp 1 0 e
  rw [W20] at h;linarith only [h]

def T21 (p e:ℕ):ℤ:=((p:ℤ)-1)*((e:ℤ)+1)
def R21 (p q:ℕ):ℤ:=((p:ℤ)-1)*((q:ℤ)-1)
def K21 (p q x:ℕ):ℤ:=(p:ℤ)*q*F x
def N21 (p q x:ℕ):ℤ:=(p:ℤ)*q*R21 p q*S x
def Z21 (p q x e b:ℕ):ℤ:=
  K21 p q x*(T21 p e-1)*(T21 q b-1)+N21 p q x-
    2*(R21 p q)^2*P x*((e:ℤ)+1)*((b:ℤ)+1)

theorem T21.low {p:ℕ} (hp:p.Prime) {e:ℕ} (he:0<e) : 2*((p:ℤ)-1)≤T21 p e := by
  rw [T21,mul_comm]
  exact mul_le_mul_of_nonneg_left (by omega) (by have:=hp.two_le;omega)

#print axioms Pair21.q3
#print axioms Pair21.pq
#print axioms Pair21.px
#print axioms Pair21.qx
#print axioms Pair21.big
#print axioms ratio21
#print axioms F_exact21
#print axioms T21.low
end OeisA245212
