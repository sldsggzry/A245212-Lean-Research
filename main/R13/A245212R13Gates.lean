import A245212R12All
import A245212R13Shape

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-- A uniform upper envelope for the final step. -/
theorem last_envelope13 {h x y z w u : ℕ} (p : Constraints13 h x y z w)
    (hle : u11 x y*z≤u) : 2^h ≤ 4*u*(2*h*u+1)^2 := by
  have hu : 4*u≤4*u*(2*h*u+1)^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _) (n:=2))
  by_cases hg : 4*u<2^h
  · have hw := (p.wbound (by omega)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left (2*h) hle) 1)
    have hm := Nat.mul_le_mul hle (Nat.pow_le_pow_left hw 2)
    have hf := p.finish
    rw [mul_assoc 4]
    omega
  · exact (le_of_not_gt hg).trans hu

theorem line_envelope13 {h x y z w : ℕ} (p : Constraints13 h x y z w)
    (yhi : y≤highY11 h x) :
    let u := 36*x^2*(highY11 h x)
    let u3 := u*(4*h*u+1)
    2^h ≤ 4*u3*(2*h*u3+1)^2 := by
  let u := 36*x^2*(highY11 h x)
  let u3 := u*(4*h*u+1)
  have hu : u11 x y≤u := Nat.mul_le_mul_left _ yhi
  by_cases hg : 4*u<2^h
  · have hz := (p.zbound (by omega)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left (4*h) hu) 1)
    exact last_envelope13 p (Nat.mul_le_mul hu hz)
  · exact (le_of_not_gt hg).trans (le_trans
      (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right u (Nat.succ_pos (4*h*u))))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _) (n:=2))))

theorem block_envelope13 {h x y z w l r : ℕ} (p : Constraints13 h x y z w)
    (hl : 0<l) (hly : l≤y) (hyr : y≤r) (ha : 0<A11 h x l) :
    let u := 36*x^2*r
    let Z := 2*(G11 h x*r)/A11 h x l+1
    let u3 := u*Z
    2^h ≤ 4*u3*(2*h*u3+1)^2 := by
  have hu : u11 x y≤36*x^2*r := Nat.mul_le_mul_left _ hyr
  have hb := (A11_mono (h:=h) (x:=x) hl hly)
  have hz : z≤2*(G11 h x*r)/A11 h x l+1 := by
    have hnear := p.near
    unfold hiT11 at hnear
    apply hnear.trans
    apply Nat.add_le_add_right
    apply (Nat.le_div_iff_mul_le ha).mpr
    refine le_trans (Nat.mul_le_mul_left _ hb) ?_
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ hyr))
  exact last_envelope13 p (Nat.mul_le_mul hu hz)


theorem y_fails13 {h x y z w : ℕ} (p : Constraints13 h x y z w) :
    yTest13 h x y=false := by
  have hp := p.pair
  let i:=loI13 h x y
  let n:=sizeI13 h x y
  let r:=4*i+1
  let T:=root12 (A11 h x y) (B11 h x y) (D11 h x y) (E11 h x y) r
  have ho := hp.rr
  have hz := p.near
  have h1 : B11 h x y / A11 h x y < z :=
    (Nat.div_lt_iff_lt_mul hp.ha).mpr (by rw [mul_comm];exact hp.hp)
  have hl := p.yz
  have hi : i≤z/4 := by unfold i loI13;omega
  have hr : r≤z := by unfold r;omega
  have hb : B11 h x y < A11 h x y*r := by
    rw [mul_comm]
    apply (Nat.div_lt_iff_lt_mul hp.ha).mp
    unfold r i loI13
    omega
  have hu : z/4 < i+n := by unfold n sizeI13;unfold i at hi ⊢;omega
  have hw : w≤T := by
    rw [←hp.root]
    exact root_antitone12 hr hb _ _
  have hlat : period7 h ≤ 2*u11 x y*hiT11 h x y*T^2 := by
    rw [mul_assoc 2,mul_assoc 2]
    exact p.lattice.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ hz) (Nat.pow_le_pow_left hw 2)))
  have hrun : runPart13 h x y i n 45=false :=
    walk_fails12 hp hi hu hb (pick13 h (A11 h x y) (B11 h x y) (D11 h x y)) 45
  change (y%4 !=1 || !candidate9 y || A11 h x y==0 || blocked11 (A11 h x y) (v11 h x y) (w11 h x y) y ||
    hiT11 h x y<r || T≤r || 2*u11 x y*hiT11 h x y*T^2<period7 h ||
    runPart13 h x y i n 45)=false
  simp [p.yr,two_unblocked13 p,candidate9_prime p.yp,hp.ha.ne',(hr.trans hz).not_gt,
    ((hr.trans_lt hp.rt).trans_le hw).not_ge,hlat.not_gt,hrun]

theorem y_index13 {h x y z w : ℕ} (p : Constraints13 h x y z w) :
    startY11 h x≤y/2 ∧ y/2<startY11 h x+countY11 h x ∧
    testY13 h x (y/2)=false := by
  have ho := odd_index10 p.oy
  have hl := p.yl
  have hu := p.yu
  unfold countY11 startY11 testY13
  rw [ho,y_fails13 p]
  exact ⟨by omega,by omega,rfl⟩

theorem y_block_fails13 {h x y z w : ℕ} (p : Constraints13 h x y z w) :
    yBlock13 h x ((y/2-startY11 h x)/64)=false := by
  obtain ⟨hl,hu,hf⟩ := y_index13 p
  let k:=(y/2-startY11 h x)/64
  let i:=startY11 h x+64*k
  let n:=min 64 (countY11 h x-64*k)
  let l:=2*i+1
  let r:=l+126
  let A:=A11 h x l
  let Z:=2*(G11 h x*r)/A+1
  let u3:=u11 x r*Z
  have hi : i≤y/2 := by unfold i k;omega
  have hj : y/2 < i+n := by unfold i n k;omega
  have ho := odd_index10 p.oy
  have hly : l≤y := by unfold l;omega
  have hyr : y≤r := by unfold r l;unfold n at hj;omega
  have hm : (0<A && 4*u3*(2*h*u3+1)^2<2^h)=false := by
    by_cases ha : 0<A
    · have hb : 2^h≤4*u3*(2*h*u3+1)^2 := block_envelope13 p (Nat.succ_pos _) hly hyr ha
      simp [hb.not_gt]
    · simp [ha]
  change ((0<A && 4*u3*(2*h*u3+1)^2<2^h) || slice9 (testY13 h x) i n)=false
  rw [hm,Bool.false_or]
  apply Bool.eq_false_iff.mpr
  intro hh
  have ht := span_checked9 _ i n hh _ hi hj
  rw [hf] at ht
  contradiction

theorem line_fails13 {h x y z w : ℕ} (p : Constraints13 h x y z w) :
    line13 h x=false ∧ lineHigh13 h x=false := by
  obtain ⟨hl,hu,hf⟩:=y_index13 p
  let u:=u11 x (highY11 h x)
  let u3:=u*(4*h*u+1)
  have hb : 2^h≤4*u3*(2*h*u3+1)^2 := line_envelope13 p p.yu
  have hc : (g11 h x==0 || blocked11 (G11 h x) (V11 h x) (W11 h x) (lowY11 h x) || 4*u3*(2*h*u3+1)^2<2^h)=false := by
    simp [p.cut.ne',one_unblocked13 p,hb.not_gt]
  constructor
  · change ((g11 h x==0 || blocked11 (G11 h x) (V11 h x) (W11 h x) (lowY11 h x) || 4*u3*(2*h*u3+1)^2<2^h) ||
      slice9 (testY13 h x) (startY11 h x) (countY11 h x))=false
    rw [hc,Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro he
    have hh := span_checked9 _ _ _ he _ hl hu
    rw [hf] at hh
    contradiction
  · change ((g11 h x==0 || blocked11 (G11 h x) (V11 h x) (W11 h x) (lowY11 h x) || 4*u3*(2*h*u3+1)^2<2^h) ||
      rAll (yBlock13 h x) ((countY11 h x+63)/64))=false
    rw [hc,Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro he
    have hh := rAll_point he (show (y/2-startY11 h x)/64<(countY11 h x+63)/64 by omega)
    rw [y_block_fails13 p] at hh
    contradiction

theorem layer_fails13 {h x y z w : ℕ} (p : Constraints13 h x y z w) :
    layer13 h=false ∧ highLayer13 h=false := by
  obtain ⟨i,hi,he⟩ := reduced_first (by
    have := p.xp.two_le; have ho := p.ox;rw [Nat.odd_iff] at ho;omega) p.ox p.nx
  have hj : i<xmax11 h := hi
  have hy : 2*i+3=x := he
  constructor
  · apply Bool.eq_false_iff.mpr
    intro hh
    unfold layer13 at hh
    have ht:=rAll_point hh hj
    unfold testX13 at ht
    simp [hy,candidate9_prime p.xp,(line_fails13 p).1] at ht
  · apply Bool.eq_false_iff.mpr
    intro hh
    unfold highLayer13 at hh
    have ht:=rAll_point hh hj
    unfold testHigh13 at ht
    simp [hy,candidate9_prime p.xp,(line_fails13 p).2] at ht
#print axioms last_envelope13
#print axioms line_envelope13
#print axioms block_envelope13
#print axioms y_fails13
#print axioms y_index13
#print axioms y_block_fails13
#print axioms line_fails13
#print axioms layer_fails13
end OeisA245212
