import A245212Cascade23
import A245212R24Special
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

variable {s u:Finset ℕ} {e:ℕ→ℕ} {x p t A B C H n:ℕ}


def light24 (r:ℕ) := 2*r*(index23 r)^(2*r)

theorem light_tau24 (h:0<n) (hn:n≤cap23 n.primeFactors.card) :
    n.divisors.card≤light24 n.primeFactors.card := by
  let r:=n.primeFactors.card
  let K:=index23 r
  have hk:0<K:=by unfold K index23;positivity
  have hw:=(full22 n).weight hk
  have hu:size22 n.primeFactors n.factorization=n:=
    (Nat.prod_primeFactors_pow_factorization h.ne').symm
  rw [←(full22 n).tc,hu] at hw
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  refine hw.trans ((Nat.mul_le_mul_left ((K^r)^K) hn).trans_eq ?_)
  change (K^r)^K * (2*r*K^r)^K=(2*r*K^(2*r))^K
  rw [←mul_pow,show 2*r=r+r by omega,pow_add]
  ring

theorem light_square24 {r:ℕ} (hr:3≤r) : (light24 r)^2≤cap23 r := by
  let K:=index23 r
  have h0:0<K:=by unfold K index23;positivity
  have h1:4≤K:=(show 4≤2*6^1 by decide).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega:1≤r)))
  have h2:light24 r≤(2*r*K^r)^2:=by
    unfold light24
    rw [show index23 r=K by rfl,mul_pow,←pow_mul,Nat.mul_comm r 2]
    exact Nat.mul_le_mul_right _ ((show 2*r=(2*r)^1 by simp).trans_le
      (Nat.pow_le_pow_right (by omega) (by decide)))
  have h3:=Nat.pow_le_pow_left h2 2
  rw [←pow_mul] at h3
  exact h3.trans (Nat.pow_le_pow_right (by positivity) h1)

theorem tau_square24 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k) :
    n.divisors.card^2≤cap23 n.primeFactors.card := by
  rcases dichotomy23 h ha hn with hl|⟨_,q,v,_⟩
  · exact (Nat.pow_le_pow_left (light_tau24 h hl) 2).trans (light_square24 (three_blocks6 h hn ha))
  · exact v.square24

/-- No excluded arithmetic branch. -/
theorem tau24 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k) :
    n.divisors.card ≤ 2^(24^n.primeFactors.card) := by
  have hu:=(tau_square24 h ha hn).trans (cap_bound23 (three_blocks6 h hn ha))
  rw [Nat.mul_comm 2, pow_mul] at hu
  exact (Nat.pow_le_pow_iff_left (by decide:2≠0)).mp hu

theorem exponents24 (h:0<n) (ha:a n=(σ 1 n:ℤ)) (hn:¬∃ k:ℕ,n=2^k)
    (p:ℕ) (hp:p∈n.primeFactors) : n.factorization p+1≤2^(24^n.primeFactors.card) := by
  have hd:=dvd_prod_of_mem (fun j=>n.factorization j+1) hp
  rw [←Nat.card_divisors h.ne'] at hd
  have ht:0<n.divisors.card:=card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,h.ne'⟩⟩
  exact (Nat.le_of_dvd ht hd).trans (tau24 h ha hn)

#print axioms light_tau24
#print axioms light_square24
#print axioms tau_square24
#print axioms tau24
#print axioms exponents24
end OeisA245212
