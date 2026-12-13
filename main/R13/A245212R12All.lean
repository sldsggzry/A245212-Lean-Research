import A245212R11All
import A245212R12Complete

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- All dyadic exponents and no restriction on the size of the odd
prime bases except their order. -/
theorem all_1212_12 {k x y z w : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (ow : Odd w)
    (hxy : x<y) (hyz : y<z) (hzw : z<w) :
    a (2^k*(x*y^2*z*w^2)) ≠ (σ 1 (2^k*(x*y^2*z*w^2)) : ℤ) := by
  by_cases hk : k<12 ∨ 617≤k
  · simpa only [mul_assoc,mul_left_comm,mul_comm] using
      ordered2211_ends5 hk hy hw hx hz oy ow ox oz (hyz.trans hzw) (hxy.trans hyz)
        hxy.ne.symm hyz.ne (hxy.trans (hyz.trans hzw)).ne.symm hzw.ne.symm
  intro ha
  have p := constraints_of_eq12 (by omega) hx hy hz hw ox oy oz ow hxy hyz hzw ha
  rcases lt_or_ge (k+1) 143 with h|h
  · have ht := lowComplete12 (k+1) (by omega) h
    rw [(layer_fails12 p).1] at ht
    contradiction
  · have ht := highComplete12 (k+1) h (by omega)
    rw [(layer_fails12 p).2] at ht
    contradiction

def SixExit12 (m : ℕ) : Prop :=
  ∃ x y z w : ℕ, x.Prime ∧ y.Prime ∧ z.Prime ∧ w.Prime ∧
    Odd x ∧ Odd y ∧ Odd z ∧ Odd w ∧ x<y ∧ y<z ∧ z<w ∧
    y%4=1 ∧ ((z%4=1 ∧ m=x^2*y*z*w^2) ∨ (x%4=1 ∧ m=x*y*z^2*w^2))

theorem sorted_exit12 (k : ℕ) {m p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (op : Odd p) (oq : Odd q) (orr : Odd r) (os : Odd s)
    (hpq : p<q) (hrs : r<s) (hsq : s<q) (hpr : p≠r) (hps : p≠s)
    (ur : r%4=1) (us : s%4=1) (he : m=p^2*q^2*r*s)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) : SixExit12 m := by
  by_cases h : p<r
  · exact ⟨p,r,s,q,hp,hr,hs,hq,op,orr,os,oq,h,hrs,hsq,ur,
      Or.inl ⟨us,by rw [he];ring⟩⟩
  by_cases h' : s<p
  · exact ⟨r,s,p,q,hr,hs,hp,hq,orr,os,op,oq,hrs,h',hpq,us,
      Or.inr ⟨ur,by rw [he];ring⟩⟩
  exfalso
  rw [he] at ha
  exact all_1212_12 (k:=k) hr hp hs hq orr op os oq (by omega) (by omega) hsq
    (by simpa only [mul_assoc,mul_left_comm,mul_comm] using ha)

/-- The exponents in increasing order must be 2112 or 1122.
This is a necessary condition, not an existence claim. -/
theorem six_two_orders12 (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (h6 : Omega m=6) : SixExit12 m := by
  obtain ⟨p,q,r,s,hp,hq,hr,hs,op,oq,orr,os,hpq,hrs,hpr,hps,hqr,hqs,ur,us,hi,he⟩ :=
    six_orders11 k hm hm1 ha h6
  rcases lt_or_gt_of_ne hpq with h|h <;> rcases lt_or_gt_of_ne hrs with g|g
  · exact sorted_exit12 k hp hq hr hs op oq orr os h g (by omega) hpr hps ur us he ha
  · exact sorted_exit12 k hp hq hs hr op oq os orr h g (by omega) hps hpr us ur
      (by rw [he];ring) ha
  · exact sorted_exit12 k hq hp hr hs oq op orr os h g (by omega) hqr hqs ur us
      (by rw [he];ring) ha
  · exact sorted_exit12 k hq hp hs hr oq op os orr h g (by omega) hqs hqr us ur
      (by rw [he];ring) ha

/-- A prime of exponent one in a product with coprime residual part. -/
theorem once12 {y b : ℕ} (hy : y.Prime) (hn : ¬y ∣ b) :
    y ∣ y*b ∧ ¬y^2 ∣ y*b := by
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [sq]
  intro h
  exact hn ((Nat.mul_dvd_mul_iff_left hy.pos).mp h)

/-- In particular, the second smallest distinct prime dividing m has
exponent exactly one and is 1 modulo 4, and the greatest is squared. -/
theorem six_second_linear12 (k : ℕ) {m : ℕ} (hm : Odd m) (hm1 : 1<m)
    (ha : a (2^k*m) = (σ 1 (2^k*m) : ℤ)) (h6 : Omega m=6) :
    ∃ x y z w : ℕ, x.Prime ∧ y.Prime ∧ z.Prime ∧ w.Prime ∧
      x<y ∧ y<z ∧ z<w ∧ y%4=1 ∧ y ∣ m ∧ ¬y^2 ∣ m ∧ w^2 ∣ m ∧
      (m=x^2*y*z*w^2 ∨ m=x*y*z^2*w^2) := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,_,_,_,_,hxy,hyz,hzw,ur,ho⟩ :=
    six_two_orders12 k hm hm1 ha h6
  have nyx := Nat.not_dvd_of_pos_of_lt hx.pos hxy
  have nyz : ¬y ∣ z := by
    intro h;exact hyz.ne ((Nat.dvd_prime hz).mp h |>.resolve_left hy.ne_one)
  have nyw : ¬y ∣ w := by
    intro h;exact (hyz.trans hzw).ne ((Nat.dvd_prime hw).mp h |>.resolve_left hy.ne_one)
  have nx : ¬y ∣ x^2 := fun h => nyx (hy.dvd_of_dvd_pow h)
  have nz : ¬y ∣ z^2 := fun h => nyz (hy.dvd_of_dvd_pow h)
  have nw : ¬y ∣ w^2 := fun h => nyw (hy.dvd_of_dvd_pow h)
  refine ⟨x,y,z,w,hx,hy,hz,hw,hxy,hyz,hzw,ur,?_⟩
  rcases ho with ⟨_,he⟩|⟨_,he⟩
  · have t := once12 (b:=x^2*z*w^2) hy (by rw [hy.dvd_mul,hy.dvd_mul];tauto)
    rw [show y*(x^2*z*w^2)=m by rw [he];ring] at t
    exact ⟨t.1,t.2,by rw [he];exact dvd_mul_left _ _,Or.inl he⟩
  · have t := once12 (b:=x*z^2*w^2) hy (by rw [hy.dvd_mul,hy.dvd_mul];tauto)
    rw [show y*(x*z^2*w^2)=m by rw [he];ring] at t
    exact ⟨t.1,t.2,by rw [he];exact dvd_mul_left _ _,Or.inr he⟩
#print axioms all_1212_12
#print axioms sorted_exit12
#print axioms six_two_orders12
#print axioms once12
#print axioms six_second_linear12
end OeisA245212
