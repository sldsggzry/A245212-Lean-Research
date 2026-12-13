import A245212Box21
import A245212R22Weight
import A245212R22Ladder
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

variable {s:Finset ℕ} {e:ℕ→ℕ} {x p:ℕ}


theorem Block22.mass (v:Block22 s e x) :
    2*s.card*x*(size22 s e*x).divisors.card*(tot22 s)^2 ≤
      (rad22 s)^3*(x*x.divisors.card)*tau22 s e := by
  rw [v.tau]
  have h0:=Nat.mul_le_mul ((first22 s.card).trans v.rad)
    (Nat.pow_le_pow_left (tot_le22 s) 2)
  linarith only [Nat.mul_le_mul_right (x*x.divisors.card*tau22 s e) h0]

/-- A polynomial height bound on any sub-support, without the unknown
exponents or the divisor function of the full solution on the right. -/
theorem block_height22 (v:Block22 s e x)
    (ha:a (size22 s e*x)=(σ 1 (size22 s e*x):ℤ))
    (hn:¬∃ t:ℕ,size22 s e*x=2^t) (hs:s.Nonempty) :
    size22 s e*x^2 ≤ ((rad22 s)^(s.card+4)*(x*x.divisors.card))^(2^(s.card+1)) := by
  have h0:=Nat.mul_pos v.pn v.hx
  have hc:=card_pos.mpr hs
  have hd:0<(size22 s e*x).divisors.card:=
    card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,h0.ne'⟩⟩
  have h1:=v.ladder ha hn (C:=2*s.card*(size22 s e*x).divisors.card) (by positivity) le_rfl
  rw [show 2*s.card*(size22 s e*x).divisors.card*x =
      2*s.card*x*(size22 s e*x).divisors.card by ring] at h1
  have h2:=Nat.pow_le_pow_left (h1.trans (Nat.pow_le_pow_left v.mass (2^s.card))) 2
  rw [←pow_mul,←pow_succ 2 s.card] at h2
  have h3:=Nat.mul_le_mul_left (((rad22 s)^3*(x*x.divisors.card))^(2^(s.card+1))) v.absorb
  apply Nat.le_of_mul_le_mul_right _ v.pn
  calc
    _ = (size22 s e*x)^2:=by ring
    _ ≤ _:=h2
    _ ≤ _:=by
      rw [mul_pow ((rad22 s)^3*(x*x.divisors.card)) (tau22 s e)]
      exact h3.trans_eq (by rw [←mul_assoc,←mul_pow,show s.card+4=3+(s.card+1) by omega,
        pow_add (rad22 s) 3];ring)

def radical22 (n:ℕ) := rad22 n.primeFactors
def degree22 (r:ℕ) := (r+4)*2^(r+1)

/-- Height bound depending only on the radical and the number of distinct primes. -/
theorem radical_height22 {n:ℕ} (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ t:ℕ,n=2^t) :
    n≤(radical22 n)^(degree22 n.primeFactors.card) := by
  have hs:1<n:=by
    by_contra! h1;apply hn;exact ⟨0,by rw [pow_zero];omega⟩
  have he:size22 n.primeFactors n.factorization=n:=(Nat.prod_primeFactors_pow_factorization h.ne').symm
  have ht:=block_height22 (full22 n) (by rw [he,mul_one];exact ha)
    (by rw [he,mul_one];exact hn) (Nat.nonempty_primeFactors.mpr hs)
  rw [he] at ht
  simpa [radical22,degree22,pow_mul] using ht

#print axioms Block22.mass
#print axioms block_height22
#print axioms radical_height22
end OeisA245212
