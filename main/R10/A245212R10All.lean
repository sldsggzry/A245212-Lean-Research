import A245212R9All
import A245212R10Complete

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-- For every k, with no bound on the primes, rule out 1,2,2,1.
The original definition of a is used directly. -/
theorem all_1221_10 {k x y z w : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (ow : Odd w)
    (hxy : x<y) (hyz : y<z) (hzw : z<w) :
    a (2^k*(x*y^2*z^2*w)) ≠ (σ 1 (2^k*(x*y^2*z^2*w)) : ℤ) := by
  by_cases hk : k<12 ∨ 617≤k
  · simpa only [mul_assoc,mul_left_comm,mul_comm] using
      ordered2211_ends5 hk hy hz hx hw oy oz ox ow hyz (hxy.trans (hyz.trans hzw))
        hxy.ne.symm (hyz.trans hzw).ne (hxy.trans hyz).ne.symm hzw.ne
  intro ha
  have p := constraints_of_eq10 (by omega) hx hy hz hw ox oy oz ow hxy hyz hzw ha
  rcases lt_or_ge (k+1) 83 with h|h
  · have ht := lowComplete10 (k+1) (by omega) h
    rw [(layer_fails10 p).1] at ht
    contradiction
  · have ht := highComplete10 (k+1) h (by omega)
    rw [(layer_fails10 p).2] at ht
    contradiction

/-- If the odd part has exactly six prime factors with multiplicity, either
its largest prime is squared or the exponents in increasing order are
2,1,2,1. This is still only a necessary condition for equality. -/
theorem six_orders10 (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (h6 : Omega m=6) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      Odd p ∧ Odd q ∧ Odd r ∧ Odd s ∧
      p≠q ∧ r≠s ∧ p≠r ∧ p≠s ∧ q≠r ∧ q≠s ∧
      r%4 = 1 ∧ s%4 = 1 ∧
      (max r s < max p q ∨ (min p q < min r s ∧ min r s < max p q ∧ max p q < max r s)) ∧
      m=p^2*q^2*r*s := by
  obtain ⟨p,q,r,s,hp,hq,hr,hs,op,oq,orr,os,hpq,hrs,hpr,hps,hqr,hqs,ur,us,hi,he⟩ :=
    six_interlace9 k hm hm1 ha h6
  rw [he] at ha
  refine ⟨p,q,r,s,hp,hq,hr,hs,op,oq,orr,os,hpq,hrs,hpr,hps,hqr,hqs,ur,us,?_,he⟩
  by_cases hmx : max r s < max p q
  · exact Or.inl hmx
  right
  refine ⟨?_,hi,by omega⟩
  by_contra! hn
  rcases lt_or_gt_of_ne hpq with h|h <;> rcases lt_or_gt_of_ne hrs with g|g
  · exact all_1221_10 (k:=k) hr hp hq hs orr op oq os (by omega) h (by omega)
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using ha)
  · exact all_1221_10 (k:=k) hs hp hq hr os op oq orr (by omega) h (by omega)
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using ha)
  · exact all_1221_10 (k:=k) hr hq hp hs orr oq op os (by omega) h (by omega)
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using ha)
  · exact all_1221_10 (k:=k) hs hq hp hr os oq op orr (by omega) h (by omega)
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using ha)
#print axioms all_1221_10
#print axioms six_orders10
end OeisA245212
