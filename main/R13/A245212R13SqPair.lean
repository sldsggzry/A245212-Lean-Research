import A245212R12All
import A245212R13SqVerify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

theorem sqAntitone13 {l u A B C : ℕ} (h : l≤u) (hl : 0<l)
    (ha : 0<bot10 A B C l) (D E : ℕ) :
    rootSq13 A B C D E u ≤ rootSq13 A B C D E l := by
  have hn : top10 B D E u*l^2 ≤ top10 B D E l*u^2 := by
    unfold top10
    linarith only [prefix_growth10 h D E]
  let v:=top10 B D E u / bot10 A B C u
  apply Nat.add_le_add_right
  apply (Nat.le_div_iff_mul_le ha).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (hl.trans_le h) (n:=2))
  calc
    v*bot10 A B C l*u^2 ≤ v*bot10 A B C u*l^2 := by
      rw [mul_assoc,mul_assoc]
      exact Nat.mul_le_mul_left _ (bot_scale10 h A B C)
    _ ≤ top10 B D E u*l^2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ _ := hn

theorem sqMono13 {i j r t : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hr : i≤r) (ht : j≤t) :
    cubic13 i j ≤ cubic13 r t ∧ quad13 i j ≤ quad13 r t := by
  have hh := (mix10_mono hj hi ht hr).2
  unfold cubic13 quad13
  constructor
  · exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) ht)
      (Nat.add_le_add hr ht)) hh
  · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.pow_le_pow_left hr 2)
        (Nat.pow_le_pow_left ht 2))) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) ht))
      (Nat.mul_le_mul_left _ (Nat.add_le_add hr ht))) _

structure PairSq13 (A B C D E F r t : ℕ) : Prop where
  ha : 0<A
  hr : r.Prime
  ht : t.Prime
  rr : Odd r
  rt : r<t
  hp : 0<bot10 A B C r
  eq : bot10 A B C r*t*t=top10 B D E r*t+top10 C E F r
  root : rootSq13 A B C D E r=t
  poly : A*r^2*t^2=(B*r+C)*t^2+top10 B D E r*t+top10 C E F r
  symm : A*t^2*(3*r^2)=B*cubic13 r t+C*quad13 r t

theorem pair_of_sq13 {A v w r t : ℕ} (ha : 0<A) (hv : 0<v)
    (hr : r.Prime) (ht : t.Prime) (ho : Odd r) (hrt : r<t)
    (he : A*r^2*t^2=((6*v+w)*r+(3*v+w))*t^2+
       top10 (6*v+w) (4*v+w) (2*v+w) r*t+top10 (3*v+w) (2*v+w) (v+w) r) :
    PairSq13 A (6*v+w) (3*v+w) (4*v+w) (2*v+w) (v+w) r t := by
  have hr3 : 3≤r := by have := hr.two_le; rw [Nat.odd_iff] at ho;omega
  have hc : 0<top10 (3*v+w) (2*v+w) (v+w) r := by unfold top10;omega
  have hl : top10 (3*v+w) (2*v+w) (v+w) r<top10 (6*v+w) (4*v+w) (2*v+w) r := by
    unfold top10
    linarith only [hv,Nat.zero_le (v*r),Nat.zero_le (v*r^2)]
  have hb : (6*v+w)*r+(3*v+w)<A*r^2 := by
    by_contra! h
    have := Nat.mul_le_mul_right (t^2) h
    omega
  have hp : 0<bot10 A (6*v+w) (3*v+w) r := Nat.sub_pos_of_lt hb
  have eq : bot10 A (6*v+w) (3*v+w) r*t*t=
      top10 (6*v+w) (4*v+w) (2*v+w) r*t+top10 (3*v+w) (2*v+w) (v+w) r := by
    unfold bot10
    rw [mul_assoc,←sq,Nat.sub_mul,he,add_assoc,Nat.add_sub_cancel_left]
  refine ⟨ha,hr,ht,ho,hrt,hp,eq,integer_root12 ht.pos hc hl eq,he,?_⟩
  have hm : t+r+2≤t*r := by nlinarith
  have hm' : mix10 t r+(t+r+2)=t*r := Nat.sub_add_cancel hm
  unfold cubic13 quad13
  unfold top10 at he
  linarith only [he,congrArg (fun j:ℕ => (6*v+w)*j) hm']

theorem direct_failsSq13 {A B C D E F r t : ℕ} (p : PairSq13 A B C D E F r t) :
    directSq13 A B C D E F (r/2)=false := by
  unfold directSq13
  simp only [odd_index10 p.rr,p.root,p.eq,candidate9_prime p.hr,
    candidate9_prime p.ht,p.rt.not_ge]
  simp

theorem panel_failsSq13 {A B C D E F r t i n : ℕ} (p : PairSq13 A B C D E F r t)
    (hl : i≤r/2) (hu : r/2 < i+n)
    (hg : 0<bot10 A B C (2*i+1)) (m : ℕ) :
    panelSq13 A B C D E (m*B%A) (m*C%A) i n=false := by
  let l:=2*i+1
  let u:=2*(i+n)+1
  let T:=rootSq13 A B C D E l
  let t0:=max l (rootSq13 A B C D E u)
  have ho := odd_index10 p.rr
  have hl0 : 0<l:=Nat.succ_pos _
  have hlr : l≤r:=by unfold l;omega
  have hru : r≤u:=by unfold u;omega
  have hlt := hlr.trans_lt p.rt
  have hT : t≤T := by rw [←p.root];exact sqAntitone13 hlr hl0 hg D E
  have ht : t0≤t := max_le hlt.le (by rw [←p.root];exact sqAntitone13 hru p.hr.pos p.hp D E)
  have hh:=sqMono13 hl0 (le_trans hl0 (le_max_left _ _)) hlr ht
  have hh':=sqMono13 p.hr.pos p.ht.pos hru hT
  have hd := dual10_fails (Nat.mod_lt (m*B) p.ha) (Nat.mod_lt (m*C) p.ha)
    hh.1 hh'.1 hh.2 hh'.2 (duo_multiple10 m p.symm)
  change (T≤l || dual10 A (m*B%A) (m*C%A) (cubic13 l t0) (quad13 l t0)
    (cubic13 u T) (quad13 u T))=false
  rw [hd,Bool.or_false,decide_eq_false_iff_not]
  exact (hlt.trans_le hT).not_ge

theorem walk_failsSq13 {A B C D E F r t i n : ℕ} (p : PairSq13 A B C D E F r t)
    (hl : i≤r/2) (hu : r/2 < i+n)
    (hg : 0<bot10 A B C (2*i+1)) (m k : ℕ) :
    walkSq13 A B C D E F (m*B%A) (m*C%A) k i n=false := by
  induction k generalizing i n with
  | zero =>
    apply Bool.eq_false_iff.mpr
    intro h
    have hh := span_checked9 (directSq13 A B C D E F) i n h _ hl hu
    rw [direct_failsSq13 p] at hh
    contradiction
  | succ k ih =>
    rw [walkSq13]
    split
    · apply Bool.eq_false_iff.mpr
      intro h
      have hh := span_checked9 (directSq13 A B C D E F) i n h _ hl hu
      rw [direct_failsSq13 p] at hh
      contradiction
    rw [panel_failsSq13 p hl hu hg m,Bool.false_or]
    by_cases ht : r/2 < i+n/2
    · rw [ih hl ht hg,Bool.false_and]
    · have hg' : 0<bot10 A B C (2*(i+n/2)+1) := bot_pos10 (by omega) (Nat.succ_pos _) hg
      rw [ih (i:=i+n/2) (n:=n-n/2) (by omega) (by omega) hg',Bool.and_false]
#print axioms sqAntitone13
#print axioms sqMono13
#print axioms pair_of_sq13
#print axioms direct_failsSq13
#print axioms panel_failsSq13
#print axioms walk_failsSq13
end OeisA245212
