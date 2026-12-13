import A245212Box21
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


def rad22 (s:Finset ℕ) := ∏ p∈s,p
def size22 (s:Finset ℕ) (e:ℕ→ℕ) := ∏ p∈s,p^e p
def tau22 (s:Finset ℕ) (e:ℕ→ℕ) := ∏ p∈s,(e p+1)
def tot22 (s:Finset ℕ) := ∏ p∈s,(p-1)
def b22 (p:ℕ) : ℤ := (p:ℤ)-1
def u22 (e:ℕ→ℕ) (p:ℕ) := b22 p*((e p:ℤ)+1)-1
def y22 (e:ℕ→ℕ) (p:ℕ) := (p:ℤ)^(e p+1)
def w22 (e:ℕ→ℕ) (p:ℕ) := u22 e p*y22 e p
def k22 (s:Finset ℕ) (x:ℕ) := (rad22 s:ℤ)*F x
def c22 (s:Finset ℕ) (x:ℕ) := (rad22 s:ℤ)*S x*∏ p∈s,b22 p
def d22 (s:Finset ℕ) (e:ℕ→ℕ) (x:ℕ) := 2*P x*(tot22 s:ℤ)^2*tau22 s e
def z22 (s:Finset ℕ) (e:ℕ→ℕ) (x:ℕ) :=
  k22 s x*∏ p∈s,u22 e p + c22 s x - d22 s e x

structure Block22 (s:Finset ℕ) (e:ℕ→ℕ) (x:ℕ) where
  hp:∀ p∈s, Nat.Prime p
  he:∀ p∈s, 0<e p
  hx:0<x
  cop:∀ p∈s, Nat.Coprime p x

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}

theorem Block22.pr (v:Block22 s e x) : 0<rad22 s :=
  prod_pos fun i hi=>(v.hp i hi).pos

theorem Block22.pn (v:Block22 s e x) : 0<size22 s e :=
  prod_pos fun i hi=>Nat.pow_pos (v.hp i hi).pos

theorem Block22.pb (v:Block22 s e x) (i:ℕ) (hi:i∈s) : 0<b22 i := by
  unfold b22
  have:=(v.hp i hi).two_le;omega

theorem Block22.pu (v:Block22 s e x) (i:ℕ) (hi:i∈s) :
    b22 i * (e i:ℤ)≤u22 e i := by
  unfold u22
  linarith only [v.pb i hi]

theorem Block22.bu (v:Block22 s e x) (i:ℕ) (hi:i∈s) : b22 i≤u22 e i :=
  (le_mul_of_one_le_right (v.pb i hi).le (by have:=v.he i hi;omega)).trans (v.pu i hi)

theorem Block22.py (v:Block22 s e x) (i:ℕ) (hi:i∈s) : 0<y22 e i :=
  pow_pos (Int.natCast_pos.mpr (v.hp i hi).pos) _

theorem Block22.pw (v:Block22 s e x) (i:ℕ) (hi:i∈s) : y22 e i≤w22 e i :=
  le_mul_of_one_le_left (v.py i hi).le (by have:=v.pb i hi;have:=v.bu i hi;omega)

theorem Block22.pk (v:Block22 s e x) : 0<k22 s x :=
  mul_pos (Int.natCast_pos.mpr v.pr) (f5_pos v.hx)

theorem Block22.pc (v:Block22 s e x) : 0<c22 s x :=
  mul_pos (mul_pos (Int.natCast_pos.mpr v.pr) (s5_pos v.hx)) (prod_pos v.pb)

theorem Block22.rest (v:Block22 s e x) (_hp:p∈s) : Block22 (s.erase p) e x :=
  ⟨fun i hi=>v.hp i (mem_of_mem_erase hi),fun i hi=>v.he i (mem_of_mem_erase hi),
    v.hx,fun i hi=>v.cop i (mem_of_mem_erase hi)⟩

theorem Block22.split (v:Block22 s e x) (hp:p∈s) : Block22 (s.erase p) e (p^e p*x) := by
  refine ⟨(v.rest hp).hp,(v.rest hp).he,Nat.mul_pos (Nat.pow_pos (v.hp p hp).pos) v.hx,?_⟩
  intro i hi
  exact (((Nat.coprime_primes ((v.rest hp).hp i hi) (v.hp p hp)).mpr
    (mem_erase.mp hi).1).pow_right _).mul_right ((v.rest hp).cop i hi)

theorem cut22 (hp:p∈s) (e:ℕ→ℕ) (x:ℕ) : size22 s e*x=size22 (s.erase p) e*(p^e p*x) := by
  rw [←mul_assoc]; unfold size22; rw [prod_erase_mul _ _ hp]

theorem Block22.tot (v:Block22 s e x) : (tot22 s:ℤ) = ∏ i∈s,b22 i := by
  rw [tot22,Nat.cast_prod]
  exact prod_congr rfl fun i hi=>Nat.cast_sub (v.hp i hi).one_le |>.trans (by simp [b22])

#print axioms Block22.pr
#print axioms Block22.pn
#print axioms Block22.pb
#print axioms Block22.pu
#print axioms Block22.bu
#print axioms Block22.py
#print axioms Block22.pw
#print axioms Block22.pk
#print axioms Block22.pc
#print axioms Block22.rest
#print axioms Block22.split
#print axioms cut22
#print axioms Block22.tot
end OeisA245212
