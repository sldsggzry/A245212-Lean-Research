import A245212R10All
import A245212R11Gates

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- Either certified coverage strategy suffices for an entire layer. -/
def any11 (h : ℕ) : Bool := layer11 h || highLayer11 h

theorem ordinary11 {l u : ℕ} (hc : Span9 layer11 l u) : Span9 any11 l u := by
  intro h hlo hhi
  simp only [any11,hc h hlo hhi,Bool.true_or]

theorem upper11 {l u : ℕ} (hc : Span9 highLayer11 l u) : Span9 any11 l u := by
  intro h hlo hhi
  simp only [any11,hc h hlo hhi,Bool.or_true]

theorem covered11 (hc : Span9 any11 13 618) {k x y z w : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (ow : Odd w)
    (hxy : x<y) (hyz : y<z) (hzw : z<w) :
    a (2^k*(x^2*y*z^2*w)) ≠ (σ 1 (2^k*(x^2*y*z^2*w)) : ℤ) := by
  by_cases hk : k<12 ∨ 617≤k
  · simpa only [mul_assoc,mul_left_comm,mul_comm] using
      ordered2211_ends5 hk hx hz hy hw ox oz oy ow (hxy.trans hyz) (hyz.trans hzw)
        hxy.ne (hxy.trans (hyz.trans hzw)).ne hyz.ne.symm hzw.ne
  intro ha
  have p := constraints_of_eq11 (by omega) hx hy hz hw ox oy oz ow hxy hyz hzw ha
  have ht := hc (k+1) (by omega) (by omega)
  rw [any11,(layer_fails11 p).1,(layer_fails11 p).2] at ht
  contradiction

theorem largest_in_shape11 {m p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (op : Odd p) (oq : Odd q) (hi : max r s < max p q) (he : m=p^2*q^2*r*s) :
    ∃ P : ℕ, P.Prime ∧ Odd P ∧ P^2 ∣ m ∧ (∀ d : ℕ, d.Prime → d ∣ m → d≤P) := by
  have hm : (max p q).Prime ∧ Odd (max p q) ∧ (max p q)^2 ∣ p^2*q^2 := by
    rcases le_total p q with h|h
    · rw [max_eq_right h]
      exact ⟨hq,oq,dvd_mul_left _ _⟩
    · rw [max_eq_left h]
      exact ⟨hp,op,dvd_mul_right _ _⟩
  rw [he]
  refine ⟨max p q,hm.1,hm.2.1,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm.2.2 _) _,?_⟩
  intro d hd h
  rw [hd.dvd_mul,hd.dvd_mul,hd.dvd_mul] at h
  rcases h with ((h|h)|h)|h
  · exact (Nat.le_of_dvd hp.pos (hd.dvd_of_dvd_pow h)).trans (le_max_left _ _)
  · exact (Nat.le_of_dvd hq.pos (hd.dvd_of_dvd_pow h)).trans (le_max_right _ _)
  · exact (Nat.le_of_dvd hr.pos h).trans ((le_max_left r s).trans hi.le)
  · exact (Nat.le_of_dvd hs.pos h).trans ((le_max_right r s).trans hi.le)
#print axioms ordinary11
#print axioms upper11
#print axioms covered11
#print axioms largest_in_shape11
end OeisA245212
