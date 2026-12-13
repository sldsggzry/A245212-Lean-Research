import A245212R12All
import A245212R13SqShape

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-- A uniform upper envelope for the final step. -/
theorem last_envelopeSq13 {h x y z w u : ℕ} (p : ConstraintsSq13 h x y z w)
    (hle : uSq13 x y*z^2≤u) : 2^h ≤ 4*u*(2*h*u+1)^2 := by
  have hu : 4*u≤4*u*(2*h*u+1)^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _) (n:=2))
  by_cases hg : 4*u<2^h
  · have hw := (p.wbound (by omega)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left (2*h) hle) 1)
    have hm := Nat.mul_le_mul hle (Nat.pow_le_pow_left hw 2)
    have hf := p.finish
    rw [mul_assoc 4]
    omega
  · exact (le_of_not_gt hg).trans hu

theorem line_envelopeSq13 {h x y z w : ℕ} (p : ConstraintsSq13 h x y z w)
    (yhi : y≤highY10 h x) :
    let u := 36*x*(highY10 h x)
    let u3 := u*(4*h*u+1)^2
    2^h ≤ 4*u3*(2*h*u3+1)^2 := by
  let u := 36*x*(highY10 h x)
  let u3 := u*(4*h*u+1)^2
  have hu : uSq13 x y≤u := Nat.mul_le_mul_left _ yhi
  by_cases hg : 4*u<2^h
  · have hz := (p.zbound (by omega)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left (4*h) hu) 1)
    exact last_envelopeSq13 p (Nat.mul_le_mul hu (Nat.pow_le_pow_left hz 2))
  · exact (le_of_not_gt hg).trans (le_trans
      (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right u (Nat.pow_pos (Nat.succ_pos (4*h*u)) (n:=2))))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _) (n:=2))))

theorem block_envelopeSq13 {h x y z w l r : ℕ} (p : ConstraintsSq13 h x y z w)
    (hl : 0<l) (hly : l≤y) (hyr : y≤r) (ha : 0<ASq13 h x l) :
    let u := 36*x*r
    let Z := 2*(G10 h x*r)/ASq13 h x l+1
    let u3 := u*Z^2
    2^h ≤ 4*u3*(2*h*u3+1)^2 := by
  have hu : uSq13 x y≤36*x*r := Nat.mul_le_mul_left _ hyr
  have hb := (ASq13_mono (h:=h) (x:=x) hl hly)
  have hz : z≤2*(G10 h x*r)/ASq13 h x l+1 := by
    have hnear := p.near
    unfold hiTSq13 at hnear
    apply hnear.trans
    apply Nat.add_le_add_right
    apply (Nat.le_div_iff_mul_le ha).mpr
    refine le_trans (Nat.mul_le_mul_left _ hb) ?_
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ hyr))
  exact last_envelopeSq13 p (Nat.mul_le_mul hu (Nat.pow_le_pow_left hz 2))


theorem y_failsSq13 {h x y z w : ℕ} (p : ConstraintsSq13 h x y z w) :
    yTestSq13 h x y=false := by
  have hp := p.pair
  let i:=loISq13 h x y
  let n:=sizeISq13 h x y
  let r:=2*i+1
  let T:=rootSq13 (ASq13 h x y) (BSq13 h x y) (CSq13 h x y) (DSq13 h x y) (ESq13 h x y) r
  have ho := odd_index10 hp.rr
  have hz := p.near
  have he : CSq13 h x y≤BSq13 h x y := by unfold CSq13 BSq13;omega
  have hg := bot_start10 hp.ha he p.yz hp.rr hp.hp
  have hi : i≤z/2 := hg.1
  have hr : r≤z := by unfold r;omega
  have hb : 0<bot10 (ASq13 h x y) (BSq13 h x y) (CSq13 h x y) r := hg.2
  have hu : z/2 < i+n := by unfold n sizeISq13;unfold i at hi ⊢;omega
  have hw : w≤T := by
    rw [←hp.root]
    exact sqAntitone13 hr (Nat.succ_pos _) hb _ _
  have hlat : period7 h ≤ 2*uSq13 x y*(hiTSq13 h x y)^2*T^2 := by
    rw [mul_assoc 2,mul_assoc 2]
    exact p.lattice.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz 2)) (Nat.pow_le_pow_left hw 2)))
  have hrun : runPartSq13 h x y i n 45=false :=
    walk_failsSq13 hp hi hu hb (weight13 (ASq13 h x y) (BSq13 h x y) (CSq13 h x y) r) 45
  change (y%4 !=1 || !candidate9 y || ASq13 h x y==0 || blocked11 (ASq13 h x y) (vSq13 h x y) (wSq13 h x y) y ||
    hiTSq13 h x y<r || T≤r || 2*uSq13 x y*(hiTSq13 h x y)^2*T^2<period7 h ||
    runPartSq13 h x y i n 45)=false
  simp [p.yr,two_unblockedSq13 p,candidate9_prime p.yp,hp.ha.ne',(hr.trans hz).not_gt,
    ((hr.trans_lt hp.rt).trans_le hw).not_ge,hlat.not_gt,hrun]

theorem y_indexSq13 {h x y z w : ℕ} (p : ConstraintsSq13 h x y z w) :
    startYSq13 h x≤y/2 ∧ y/2<startYSq13 h x+countYSq13 h x ∧
    testYSq13 h x (y/2)=false := by
  have ho := odd_index10 p.oy
  have hl := p.yl
  have hu := p.yu
  unfold countYSq13 startYSq13 testYSq13
  rw [ho,y_failsSq13 p]
  exact ⟨by omega,by omega,rfl⟩

theorem y_block_failsSq13 {h x y z w : ℕ} (p : ConstraintsSq13 h x y z w) :
    yBlockSq13 h x ((y/2-startYSq13 h x)/64)=false := by
  obtain ⟨hl,hu,hf⟩ := y_indexSq13 p
  let k:=(y/2-startYSq13 h x)/64
  let i:=startYSq13 h x+64*k
  let n:=min 64 (countYSq13 h x-64*k)
  let l:=2*i+1
  let r:=l+126
  let A:=ASq13 h x l
  let Z:=2*(G10 h x*r)/A+1
  let u3:=uSq13 x r*Z^2
  have hi : i≤y/2 := by unfold i k;omega
  have hj : y/2 < i+n := by unfold i n k;omega
  have ho := odd_index10 p.oy
  have hly : l≤y := by unfold l;omega
  have hyr : y≤r := by unfold r l;unfold n at hj;omega
  have hm : (0<A && 4*u3*(2*h*u3+1)^2<2^h)=false := by
    by_cases ha : 0<A
    · have hb : 2^h≤4*u3*(2*h*u3+1)^2 := block_envelopeSq13 p (Nat.succ_pos _) hly hyr ha
      simp [hb.not_gt]
    · simp [ha]
  change ((0<A && 4*u3*(2*h*u3+1)^2<2^h) || slice9 (testYSq13 h x) i n)=false
  rw [hm,Bool.false_or]
  apply Bool.eq_false_iff.mpr
  intro hh
  have ht := span_checked9 _ i n hh _ hi hj
  rw [hf] at ht
  contradiction

theorem line_failsSq13 {h x y z w : ℕ} (p : ConstraintsSq13 h x y z w) :
    lineSq13 h x=false ∧ lineHighSq13 h x=false := by
  obtain ⟨hl,hu,hf⟩:=y_indexSq13 p
  let u:=uSq13 x (highY10 h x)
  let u3:=u*(4*h*u+1)^2
  have hb : 2^h≤4*u3*(2*h*u3+1)^2 := line_envelopeSq13 p p.yu
  have hc : (g10 h x==0 || blocked11 (G10 h x) (V10 h x) (W10 h x) (lowYSq13 h x) || 4*u3*(2*h*u3+1)^2<2^h)=false := by
    simp [p.cut.ne',one_unblockedSq13 p,hb.not_gt]
  constructor
  · change ((g10 h x==0 || blocked11 (G10 h x) (V10 h x) (W10 h x) (lowYSq13 h x) || 4*u3*(2*h*u3+1)^2<2^h) ||
      slice9 (testYSq13 h x) (startYSq13 h x) (countYSq13 h x))=false
    rw [hc,Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro he
    have hh := span_checked9 _ _ _ he _ hl hu
    rw [hf] at hh
    contradiction
  · change ((g10 h x==0 || blocked11 (G10 h x) (V10 h x) (W10 h x) (lowYSq13 h x) || 4*u3*(2*h*u3+1)^2<2^h) ||
      rAll (yBlockSq13 h x) ((countYSq13 h x+63)/64))=false
    rw [hc,Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro he
    have hh := rAll_point he (show (y/2-startYSq13 h x)/64<(countYSq13 h x+63)/64 by omega)
    rw [y_block_failsSq13 p] at hh
    contradiction

theorem layer_failsSq13 {h x y z w : ℕ} (p : ConstraintsSq13 h x y z w) :
    layerSq13 h=false ∧ highLayerSq13 h=false := by
  obtain ⟨i,hi,he⟩ := reduced_first (by
    have := p.xp.two_le; have ho := p.ox;rw [Nat.odd_iff] at ho;omega) p.ox p.nx
  have hr:=p.xr
  have hj : i/2<xmax10 h := by unfold xmax10;omega
  have hy : 4*(i/2)+5=x := by omega
  constructor
  · apply Bool.eq_false_iff.mpr
    intro hh
    unfold layerSq13 at hh
    have ht:=rAll_point hh hj
    unfold testXSq13 at ht
    simp [hy,candidate9_prime p.xp,(line_failsSq13 p).1] at ht
  · apply Bool.eq_false_iff.mpr
    intro hh
    unfold highLayerSq13 at hh
    have ht:=rAll_point hh hj
    unfold testHighSq13 at ht
    simp [hy,candidate9_prime p.xp,(line_failsSq13 p).2] at ht
#print axioms last_envelopeSq13
#print axioms line_envelopeSq13
#print axioms block_envelopeSq13
#print axioms y_failsSq13
#print axioms y_indexSq13
#print axioms y_block_failsSq13
#print axioms line_failsSq13
#print axioms layer_failsSq13
end OeisA245212
