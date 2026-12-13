import A245212R10All
import A245212R11Complete

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-- For all k and all odd primes in strict increasing order, no solution
has the exponent ordering 2,1,2,1. -/
theorem all_2121_11 {k x y z w : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (ow : Odd w)
    (hxy : x<y) (hyz : y<z) (hzw : z<w) :
    a (2^k*(x^2*y*z^2*w)) ≠ (σ 1 (2^k*(x^2*y*z^2*w)) : ℤ) :=
  covered11 full_span11 hx hy hz hw ox oy oz ow hxy hyz hzw

/-- In the six-factor case, the larger of the two squared prime bases
must exceed both primes of exponent one. -/
theorem six_orders11 (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (h6 : Omega m=6) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      Odd p ∧ Odd q ∧ Odd r ∧ Odd s ∧
      p≠q ∧ r≠s ∧ p≠r ∧ p≠s ∧ q≠r ∧ q≠s ∧
      r%4 = 1 ∧ s%4 = 1 ∧ max r s < max p q ∧ m=p^2*q^2*r*s := by
  obtain ⟨p,q,r,s,hp,hq,hr,hs,op,oq,orr,os,hpq,hrs,hpr,hps,hqr,hqs,ur,us,hi,he⟩ :=
    six_orders10 k hm hm1 ha h6
  refine ⟨p,q,r,s,hp,hq,hr,hs,op,oq,orr,os,hpq,hrs,hpr,hps,hqr,hqs,ur,us,?_,he⟩
  rcases hi with h|⟨h1,h2,h3⟩
  · exact h
  rw [he] at ha
  exfalso
  rcases lt_or_gt_of_ne hpq with h|h <;> rcases lt_or_gt_of_ne hrs with g|g
  · exact all_2121_11 (k:=k) hp hr hq hs op orr oq os (by omega) (by omega) (by omega)
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using ha)
  · exact all_2121_11 (k:=k) hp hs hq hr op os oq orr (by omega) (by omega) (by omega)
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using ha)
  · exact all_2121_11 (k:=k) hq hr hp hs oq orr op os (by omega) (by omega) (by omega)
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using ha)
  · exact all_2121_11 (k:=k) hq hs hp hr oq os op orr (by omega) (by omega) (by omega)
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using ha)

/-- Hence the greatest prime divisor of m occurs at least twice if
the odd part of a nontrivial solution has six prime factors counted
with multiplicity. No restriction on the size of the prime divisors. -/
theorem six_largest_squared11 (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (h6 : Omega m=6) :
    ∃ P : ℕ, P.Prime ∧ Odd P ∧ P^2 ∣ m ∧ (∀ d : ℕ, d.Prime → d ∣ m → d≤P) := by
  obtain ⟨p,q,r,s,hp,hq,hr,hs,op,oq,_,_,_,_,_,_,_,_,_,_,hi,he⟩ :=
    six_orders11 k hm hm1 ha h6
  exact largest_in_shape11 hp hq hr hs op oq hi he
#print axioms all_2121_11
#print axioms six_orders11
#print axioms six_largest_squared11
end OeisA245212
