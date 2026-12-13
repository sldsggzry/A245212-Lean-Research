import A245212Round8
import A245212R9Verify
import A245212R9Slice
import A245212R9Foundation

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-- A uniform upper envelope for the final step. -/
theorem last_envelope9 {h x y z w u : ℕ} (p : Constraints9 h x y z w)
    (hle : u9 x y*z≤u) : 2^h ≤ 4*u*(2*h*u+1) := by
  have hu : 4*u≤4*u*(2*h*u+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  by_cases hg : 4*u<2^h
  · have hw := (p.wbound (by omega)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left (2*h) hle) 1)
    have hm := Nat.mul_le_mul hle hw
    have hf := p.finish
    rw [mul_assoc 4]
    omega
  · exact (le_of_not_gt hg).trans hu

theorem line_envelope9 {h x y z w : ℕ} (p : Constraints9 h x y z w)
    (yhi : y≤upper9 h x) :
    let u := 36*x^2*(upper9 h x)^2
    let u3 := u*(4*h*u+1)
    2^h ≤ 4*u3*(2*h*u3+1) := by
  let u := 36*x^2*(upper9 h x)^2
  let u3 := u*(4*h*u+1)
  have hu : u9 x y≤u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left yhi 2)
  by_cases hg : 4*u<2^h
  · have hz := (p.zbound (by omega)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left (4*h) hu) 1)
    exact last_envelope9 p (Nat.mul_le_mul hu hz)
  · exact (le_of_not_gt hg).trans (le_trans
      (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right u (Nat.succ_pos (4*h*u))))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

theorem block_envelope9 {h x y z w l r : ℕ} (p : Constraints9 h x y z w)
    (hl : 0<l) (hly : l≤y) (hyr : y≤r) (ha : 0<A9 h x l) :
    let u := 36*x^2*r^2
    let Z := 2*(G9 h x*r^2)/A9 h x l+1
    let u3 := u*Z
    2^h ≤ 4*u3*(2*h*u3+1) := by
  have hu : u9 x y≤36*x^2*r^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hyr 2)
  have hb := (A9_mono (h:=h) (x:=x) hl hly)
  have hz : z≤2*(G9 h x*r^2)/A9 h x l+1 := by
    apply p.near.trans
    apply Nat.add_le_add_right
    apply (Nat.le_div_iff_mul_le ha).mpr
    refine le_trans (Nat.mul_le_mul_left _ hb) ?_
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hyr 2)))
  exact last_envelope9 p (Nat.mul_le_mul hu hz)

theorem terminal9_fails {h x y z w : ℕ} (p : Constraints9 h x y z w) :
    terminal9 x y (G9 h x) (V9 h x) (W9 h x) (period7 h)=false := by
  let A := A9 h x y
  let B := B9 h x y
  let C := C9 h x y
  let l := max y (B/A+1)
  let R := (B*l+C)/(A*l-B)
  have ha : 0<A := Nat.sub_pos_of_lt p.pos
  have hv : 0<V9 h x := Nat.mul_pos (show 0<rAlpha h from Nat.succ_pos _)
    ((rp_order 2 p.xp.pos).1.trans_le (rp_order 2 p.xp.pos).2.1)
  have hc : 0<C := Nat.add_pos_left (Nat.mul_pos hv (Nat.add_pos_right _ (Nat.succ_pos _))) _
  have he : A*z*w=B*(z+w)+C := p.eq
  have hz : B<A*z := by
    by_contra! hn
    have := Nat.mul_le_mul_right w hn
    rw [Nat.mul_add] at he
    omega
  have hlz : l≤z := max_le p.yz.le ((Nat.div_lt_iff_lt_mul ha).mpr (by rwa [mul_comm]))
  have hbl : B<A*l := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_of_succ_le (le_max_right _ _))
  have hr : w≤R := partner_upper9 hc he hlz hbl
  have hrl := lt_of_le_of_lt hlz (lt_of_lt_of_le p.zw hr)
  have hper : period7 h≤2*u9 x y*(2*(G9 h x*y^2)/A+1)*R := by
    rw [mul_assoc 2,mul_assoc 2]
    exact p.lattice.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ p.near) hr))
  change ((A==0 || R≤l || 2*u9 x y*(2*(G9 h x*y^2)/A+1)*R<period7 h) ||
      sumReject8 A B C (multiplier8 A B C))=false
  simp only [sumReject8_false hc he,Bool.or_false,Bool.or_eq_false_iff,
    beq_eq_false_iff_ne,decide_eq_false_iff_not,not_le,not_lt]
  exact ⟨⟨ha.ne',hrl⟩,hper⟩

theorem block9_fails {h x y z w : ℕ} (p : Constraints9 h x y z w) :
    testBlock9 h x (y/256)=false := by
  let j:=y/256
  let lo:=2*(j*128)+1
  let hi:=lo+254
  let u:=36*x^2*hi^2
  let Z:=2*(G9 h x*hi^2)/A9 h x lo+1
  let u3:=u*Z
  have ho:=p.oy
  rw [Nat.odd_iff] at ho
  have hl : 0<lo := Nat.succ_pos _
  have hly : lo≤y := by unfold lo j;omega
  have hyr : y≤hi := by unfold hi lo j;omega
  have hf : (0<A9 h x lo && 4*u3*(2*h*u3+1)<2^h)=false := by
    by_cases ha : 0<A9 h x lo
    · have hb : 2^h≤4*u3*(2*h*u3+1) := block_envelope9 p hl hly hyr ha
      simp [hb.not_gt]
    · simp [ha]
  change ((0<A9 h x lo && 4*u3*(2*h*u3+1)<2^h) ||
    rAll (fun i => let t := lo+2*i; !candidate9 t ||
      terminal9 x t (G9 h x) (V9 h x) (W9 h x) (period7 h)) 128)=false
  rw [hf,Bool.false_or]
  apply Bool.eq_false_iff.mpr
  intro hh
  have hu := rAll_point hh (show (y-lo)/2<128 by unfold hi at hyr;omega)
  have hy : lo+2*((y-lo)/2)=y := by unfold lo at *;omega
  dsimp only at hu
  rw [hy,candidate9_prime p.yp,terminal9_fails p] at hu
  contradiction

theorem line9_fails {h x y z w : ℕ} (p : Constraints9 h x y z w) : line9 h x=false := by
  obtain ⟨hg,hl,hu⟩ := next_window9 p
  let u:=36*x^2*(upper9 h x)^2
  let u3:=u*(4*h*u+1)
  have hf : 2^h≤4*u3*(2*h*u3+1) := line_envelope9 p hu
  change (g9 h x==0 || upper9 h x≤lower9 h x || 4*u3*(2*h*u3+1)<2^h ||
    slice9 (testBlock9 h x) (start9 h x) (count9 h x))=false
  have hlo : start9 h x≤y/256 := by unfold start9;omega
  have hhi : y/256-start9 h x<count9 h x := by unfold count9;omega
  simp only [
    show ¬upper9 h x≤lower9 h x by omega,hf.not_gt]
  apply Bool.eq_false_iff.mpr
  intro hh
  have hhh : slice9 (testBlock9 h x) (start9 h x) (count9 h x)=true := by
    simpa [hg.ne',show ¬upper9 h x≤lower9 h x by omega,hf.not_gt] using hh
  have ht := rAll_point (test:=fun i=>testBlock9 h x (start9 h x+i)) hhh hhi
  rw [Nat.add_sub_of_le hlo,block9_fails p] at ht
  contradiction

theorem layer9_fails {h x y z w : ℕ} (p : Constraints9 h x y z w) : layer9 h=false := by
  obtain ⟨i,hi,he⟩ := reduced_first (by
    have := p.xp.two_le; have ho := p.ox;rw [Nat.odd_iff] at ho;omega) p.ox p.nx
  apply Bool.eq_false_iff.mpr
  intro hh
  unfold layer9 at hh
  have hu := rAll_point hh hi
  dsimp only at hu
  rw [he,candidate9_prime p.xp,line9_fails p] at hu
  contradiction
#print axioms last_envelope9
#print axioms line_envelope9
#print axioms block_envelope9
#print axioms terminal9_fails
#print axioms block9_fails
#print axioms line9_fails
#print axioms layer9_fails
end OeisA245212
