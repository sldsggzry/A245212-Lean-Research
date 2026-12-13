import A245212R11All
import A245212R12Verify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- Exact recovery of an integral quadratic root in the narrow range.
The constant term is positive and smaller than the linear coefficient.
No primality assumptions are needed for this identity. -/
theorem integer_root12 {M L C t : ℕ} (ht : 0<t) (hc : 0<C) (hl : C<L)
    (he : M*t*t=L*t+C) : L/M+1=t := by
  have hu : L<M*t := (Nat.mul_lt_mul_right ht).mp (by omega)
  have hm : 0<M := by by_contra! h; rw [show M=0 by omega,zero_mul] at hu;omega
  cases t with
  | zero => omega
  | succ a =>
    have hb : a*M≤L := by
      by_contra! h
      have hw := Nat.mul_lt_mul_of_pos_right h ht
      linarith only [he,hw,hu,hl]
    have h1 := (Nat.le_div_iff_mul_le hm).mpr hb
    have h2 := (Nat.div_lt_iff_lt_mul hm).mpr (show L<(a+1)*M by rw [mul_comm];exact hu)
    omega

/-- Once the denominator becomes positive, the candidate for the last
prime is nonincreasing in the penultimate prime. -/
theorem root_antitone12 {A B i j : ℕ} (h : i≤j) (hp : B<A*i) (D E : ℕ) :
    root12 A B D E j≤root12 A B D E i := by
  have hi : 0<A*i-B := Nat.sub_pos_of_lt hp
  have hj := hp.trans_le (Nat.mul_le_mul_left A h)
  have h1 := Nat.sub_add_cancel hp.le
  have h2 := Nat.sub_add_cancel hj.le
  have he : (D*j+E)*(A*i-B)≤(D*i+E)*(A*j-B) := by
    linarith only [congrArg (fun k : ℕ => (D*j+E)*k) h1,
      congrArg (fun k : ℕ => (D*i+E)*k) h2,Nat.mul_le_mul_left (D*B+A*E) h]
  apply Nat.add_le_add_right
  apply (Nat.le_div_iff_mul_le hi).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt hj)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans he

structure Pair12 (A B D E F r t : ℕ) : Prop where
  ha : 0<A
  hr : r.Prime
  ht : t.Prime
  rr : r%4=1
  rt : r<t
  hp : B<A*r
  eq : (A*r-B)*t*t=(D*r+E)*t+(E*r+F)
  root : root12 A B D E r=t
  symm : A*t^2*r=B*pos10 t r+D*mix10 t r

theorem pair_of_polynomial12 {A v w r t : ℕ} (ha : 0<A) (hv : 0<v)
    (hr : r.Prime) (ht : t.Prime) (h4 : r%4=1) (hrt : r<t)
    (he : A*t^2*r=(3*v+w)*t^2+(4*v+w)*t*r+(2*v+w)*(t+r)+(v+w)) :
    Pair12 A (3*v+w) (4*v+w) (2*v+w) (v+w) r t := by
  have hr3 : 3≤r := by have := hr.two_le;omega
  have hbot : 3*v+w < A*r := by
    by_contra! h
    linarith only [he,Nat.mul_le_mul_right (t^2) h,
      Nat.zero_le ((4*v+w)*t*r),Nat.zero_le ((2*v+w)*(t+r)),hv,Nat.zero_le w]
  have heq : (A*r-(3*v+w))*t*t=((4*v+w)*r+(2*v+w))*t+((2*v+w)*r+(v+w)) := by
    have h1 := Nat.sub_add_cancel hbot.le
    linarith only [he,congrArg (fun j:ℕ => j*t*t) h1]
  refine ⟨ha,hr,ht,h4,hrt,hbot,heq,?_,mixed_transform10 (by omega) hr3 he⟩
  exact integer_root12 ht.pos (by omega) (by
    linarith only [hv,Nat.zero_le (v*r)]) heq

theorem direct_fails12 {A B D E F r t : ℕ} (p : Pair12 A B D E F r t) :
    direct12 A B D E F (r/4)=false := by
  have hi := p.rr
  unfold direct12
  simp only [show 4*(r/4)+1=r by omega,p.root,p.eq,candidate9_prime p.hr,
    candidate9_prime p.ht,p.rt.not_ge]
  simp

theorem panel_fails12 {A B D E F r t i n : ℕ} (p : Pair12 A B D E F r t)
    (hl : i≤r/4) (hu : r/4 < i+n)
    (hg : B<A*(4*i+1)) (m : ℕ) :
    panel12 A B D E (m*B%A) (m*D%A) i n=false := by
  let l:=4*i+1
  let u:=4*(i+n)+1
  let T:=root12 A B D E l
  let t0:=max l (root12 A B D E u)
  have ho := p.rr
  have hl0 : 0<l:=Nat.succ_pos _
  have hlr : l≤r:=by unfold l;omega
  have hru : r≤u:=by unfold u;omega
  have hlt := hlr.trans_lt p.rt
  have hT : t≤T := by rw [←p.root];exact root_antitone12 hlr hg D E
  have ht : t0≤t := max_le hlt.le (by rw [←p.root];exact root_antitone12 hru p.hp D E)
  have hh:=mix10_mono (le_trans hl0 (le_max_left _ _)) hl0 ht hlr
  have hh':=mix10_mono p.ht.pos p.hr.pos hT hru
  have hd := dual10_fails (Nat.mod_lt (m*B) p.ha) (Nat.mod_lt (m*D) p.ha)
    hh.1 hh'.1 hh.2 hh'.2 (duo_multiple10 m p.symm)
  change (T≤l || dual10 A (m*B%A) (m*D%A) (pos10 t0 l) (mix10 t0 l)
    (pos10 T u) (mix10 T u))=false
  rw [hd,Bool.or_false,decide_eq_false_iff_not]
  exact (hlt.trans_le hT).not_ge

theorem walk_fails12 {A B D E F r t i n : ℕ} (p : Pair12 A B D E F r t)
    (hl : i≤r/4) (hu : r/4 < i+n)
    (hg : B<A*(4*i+1)) (m k : ℕ) :
    walk12 A B D E F (m*B%A) (m*D%A) k i n=false := by
  induction k generalizing i n with
  | zero =>
    apply Bool.eq_false_iff.mpr
    intro h
    have hh := span_checked9 (direct12 A B D E F) i n h _ hl hu
    rw [direct_fails12 p] at hh
    contradiction
  | succ k ih =>
    rw [walk12]
    split
    · apply Bool.eq_false_iff.mpr
      intro h
      have hh := span_checked9 (direct12 A B D E F) i n h _ hl hu
      rw [direct_fails12 p] at hh
      contradiction
    rw [panel_fails12 p hl hu hg m,Bool.false_or]
    by_cases ht : r/4 < i+n/2
    · rw [ih hl ht hg,Bool.false_and]
    · have hg' : B<A*(4*(i+n/2)+1) := hg.trans_le (Nat.mul_le_mul_left A (by omega))
      rw [ih (i:=i+n/2) (n:=n-n/2) (by omega) (by omega) hg',Bool.and_false]
#print axioms integer_root12
#print axioms root_antitone12
#print axioms pair_of_polynomial12
#print axioms direct_fails12
#print axioms panel_fails12
#print axioms walk_fails12
end OeisA245212
