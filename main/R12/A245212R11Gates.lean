import A245212R10All
import A245212R11Verify
import A245212R11Shape
import A245212R11Divisor
import A245212R11Bridge

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-- A uniform upper envelope for the final step. -/
theorem last_envelope11 {h x y z w u : ℕ} (p : Constraints11 h x y z w)
    (hle : u11 x y*z^2≤u) : 2^h ≤ 4*u*(2*h*u+1) := by
  have hu : 4*u≤4*u*(2*h*u+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  by_cases hg : 4*u<2^h
  · have hw := (p.wbound (by omega)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left (2*h) hle) 1)
    have hm := Nat.mul_le_mul hle hw
    have hf := p.finish
    rw [mul_assoc 4]
    omega
  · exact (le_of_not_gt hg).trans hu

theorem line_envelope11 {h x y z w : ℕ} (p : Constraints11 h x y z w)
    (yhi : y≤highY11 h x) :
    let u := 36*x^2*(highY11 h x)
    let u3 := u*(4*h*u+1)^2
    2^h ≤ 4*u3*(2*h*u3+1) := by
  let u := 36*x^2*(highY11 h x)
  let u3 := u*(4*h*u+1)^2
  have hu : u11 x y≤u := Nat.mul_le_mul_left _ yhi
  by_cases hg : 4*u<2^h
  · have hz := (p.zbound (by omega)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left (4*h) hu) 1)
    exact last_envelope11 p (Nat.mul_le_mul hu (Nat.pow_le_pow_left hz 2))
  · exact (le_of_not_gt hg).trans (le_trans
      (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right u (Nat.pow_pos (Nat.succ_pos (4*h*u)) (n:=2))))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

theorem block_envelope11 {h x y z w l r : ℕ} (p : Constraints11 h x y z w)
    (hl : 0<l) (hly : l≤y) (hyr : y≤r) (ha : 0<A11 h x l) :
    let u := 36*x^2*r
    let Z := 2*(G11 h x*r)/A11 h x l+1
    let u3 := u*Z^2
    2^h ≤ 4*u3*(2*h*u3+1) := by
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
  exact last_envelope11 p (Nat.mul_le_mul hu (Nat.pow_le_pow_left hz 2))


theorem y_fails11 {h x y z w : ℕ} (p : Constraints11 h x y z w) :
    yTest11 h x y=false := by
  have hp := p.pair
  have he : E11 h x y≤D11 h x y := by unfold E11 D11;omega
  let i:=loI11 h x y
  let n:=sizeI11 h x y
  let t:=2*i+1
  let R:=last10 (A11 h x y) (B11 h x y) (D11 h x y) (E11 h x y) (F11 h x y) t
  have hfirst := bot_start10 hp.ha he p.yz hp.ot hp.hp
  have hi : i≤z/2 := hfirst.1
  have hb : 0<bot10 (A11 h x y) (D11 h x y) (E11 h x y) t := hfirst.2
  have ho := odd_index10 hp.ot
  have hz := p.near
  have ht : t≤z := by unfold t;omega
  have hu : z/2 < i+n := by unfold n sizeI11;unfold i at hi ⊢;omega
  have hw : w≤R := by
    rw [← last_eq10 hp]
    exact last_antitone10 ht (Nat.succ_pos _) hb _ _
  have hlat : period7 h ≤ 2*u11 x y*(hiT11 h x y)^2*R := by
    rw [mul_assoc 2,mul_assoc 2]
    exact p.lattice.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz 2)) hw))
  have hr : run11 h x y i n=false :=
    walk_fails10 hp hi hu hb (hint10 (A11 h x y) (B11 h x y) (D11 h x y)) 45
  change (y%4 !=1 || !candidate9 y || A11 h x y==0 || blocked11 (A11 h x y) (v11 h x y) (w11 h x y) y || hiT11 h x y<t || R≤t ||
    2*u11 x y*(hiT11 h x y)^2*R<period7 h || run11 h x y i n) = false
  simp [p.yr,two_unblocked11 p,candidate9_prime p.yp,hp.ha.ne',(ht.trans hz).not_gt,
    ((ht.trans_lt hp.tr).trans_le hw).not_ge,hlat.not_gt,hr]

theorem y_index11 {h x y z w : ℕ} (p : Constraints11 h x y z w) :
    startY11 h x≤y/2 ∧ y/2<startY11 h x+countY11 h x ∧
    testY11 h x (y/2)=false := by
  have ho := odd_index10 p.oy
  have hl := p.yl
  have hu := p.yu
  unfold countY11 startY11 testY11
  rw [ho,y_fails11 p]
  exact ⟨by omega,by omega,rfl⟩

theorem y_block_fails11 {h x y z w : ℕ} (p : Constraints11 h x y z w) :
    yBlock11 h x ((y/2-startY11 h x)/64)=false := by
  obtain ⟨hl,hu,hf⟩ := y_index11 p
  let k:=(y/2-startY11 h x)/64
  let i:=startY11 h x+64*k
  let n:=min 64 (countY11 h x-64*k)
  let l:=2*i+1
  let r:=l+126
  let A:=A11 h x l
  let Z:=2*(G11 h x*r)/A+1
  let u3:=u11 x r*Z^2
  have hi : i≤y/2 := by unfold i k;omega
  have hj : y/2 < i+n := by unfold i n k;omega
  have ho := odd_index10 p.oy
  have hly : l≤y := by unfold l;omega
  have hyr : y≤r := by unfold r l;unfold n at hj;omega
  have hm : (0<A && 4*u3*(2*h*u3+1)<2^h)=false := by
    by_cases ha : 0<A
    · have hb : 2^h≤4*u3*(2*h*u3+1) := block_envelope11 p (Nat.succ_pos _) hly hyr ha
      simp [hb.not_gt]
    · simp [ha]
  change ((0<A && 4*u3*(2*h*u3+1)<2^h) || slice9 (testY11 h x) i n)=false
  rw [hm,Bool.false_or]
  apply Bool.eq_false_iff.mpr
  intro hh
  have ht := span_checked9 _ i n hh _ hi hj
  rw [hf] at ht
  contradiction

theorem line_fails11 {h x y z w : ℕ} (p : Constraints11 h x y z w) :
    line11 h x=false ∧ lineHigh11 h x=false := by
  obtain ⟨hl,hu,hf⟩:=y_index11 p
  let u:=u11 x (highY11 h x)
  let u3:=u*(4*h*u+1)^2
  have hb : 2^h≤4*u3*(2*h*u3+1) := line_envelope11 p p.yu
  have hc : (g11 h x==0 || blocked11 (G11 h x) (V11 h x) (W11 h x) (lowY11 h x) || 4*u3*(2*h*u3+1)<2^h)=false := by
    simp [p.cut.ne',one_unblocked11 p,hb.not_gt]
  constructor
  · change ((g11 h x==0 || blocked11 (G11 h x) (V11 h x) (W11 h x) (lowY11 h x) || 4*u3*(2*h*u3+1)<2^h) ||
      slice9 (testY11 h x) (startY11 h x) (countY11 h x))=false
    rw [hc,Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro he
    have hh := span_checked9 _ _ _ he _ hl hu
    rw [hf] at hh
    contradiction
  · change ((g11 h x==0 || blocked11 (G11 h x) (V11 h x) (W11 h x) (lowY11 h x) || 4*u3*(2*h*u3+1)<2^h) ||
      rAll (yBlock11 h x) ((countY11 h x+63)/64))=false
    rw [hc,Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro he
    have hh := rAll_point he (show (y/2-startY11 h x)/64<(countY11 h x+63)/64 by omega)
    rw [y_block_fails11 p] at hh
    contradiction

theorem layer_fails11 {h x y z w : ℕ} (p : Constraints11 h x y z w) :
    layer11 h=false ∧ highLayer11 h=false := by
  obtain ⟨i,hi,he⟩ := reduced_first (by
    have := p.xp.two_le; have ho := p.ox;rw [Nat.odd_iff] at ho;omega) p.ox p.nx
  have hj : i<xmax11 h := hi
  have hy : 2*i+3=x := he
  constructor
  · apply Bool.eq_false_iff.mpr
    intro hh
    unfold layer11 at hh
    have ht:=rAll_point hh hj
    unfold testX11 at ht
    simp [hy,candidate9_prime p.xp,(line_fails11 p).1] at ht
  · apply Bool.eq_false_iff.mpr
    intro hh
    unfold highLayer11 at hh
    have ht:=rAll_point hh hj
    unfold testHigh11 at ht
    simp [hy,candidate9_prime p.xp,(line_fails11 p).2] at ht
#print axioms last_envelope11
#print axioms line_envelope11
#print axioms block_envelope11
#print axioms y_fails11
#print axioms y_index11
#print axioms y_block_fails11
#print axioms line_fails11
#print axioms layer_fails11
end OeisA245212
