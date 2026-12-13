import A245212Round8
import A245212R9Verify
import A245212R9Slice

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-- Every prime passes the small-factor screen. The integer constant
is verified as a divisor of 509!, not taken on trust. -/
theorem wheel9_dvd : wheel9 ∣ Nat.factorial 509 := by decide +kernel

theorem prime_in_factorial9 {p n : ℕ} (hp : p.Prime) (hd : p ∣ Nat.factorial n) : p≤n := by
  induction n with
  | zero => exact False.elim (hp.not_dvd_one hd)
  | succ n ih =>
    rw [Nat.factorial_succ] at hd
    exact (hp.dvd_mul.mp hd).elim (Nat.le_of_dvd (Nat.succ_pos n))
      (fun h => Nat.le_succ_of_le (ih h))

theorem candidate9_prime {x : ℕ} (hx : x.Prime) : candidate9 x=true := by
  unfold candidate9
  split
  · exact rGood_prime hx
  · rename_i h
    apply beq_iff_eq.mpr
    apply hx.coprime_iff_not_dvd.mpr
    exact fun hd => h (prime_in_factorial9 hx (hd.trans wheel9_dvd))

def G9 (h x : ℕ) := rLeft h (36*x^2)
def V9 (h x : ℕ) := rAlpha h * rf 2 x
def W9 (h x : ℕ) := rBeta h * rs 2 x
def g9 (h x : ℕ) := G9 h x - (12*V9 h x+W9 h x)
def u9 (x y : ℕ) := 36*x^2*y^2
def v9 (h x y : ℕ) := V9 h x*(3*y^2+(2*y+1))
def w9 (h x y : ℕ) := W9 h x*(y^2+(y+1))
def A9 (h x y : ℕ) := G9 h x*y^2-(4*v9 h x y+w9 h x y)
def B9 (h x y : ℕ) := 2*v9 h x y+w9 h x y
def C9 (h x y : ℕ) := v9 h x y+w9 h x y
def lower9 (h x : ℕ) := max x ((8*V9 h x+W9 h x)/g9 h x)
def upper9 (h x : ℕ) := (20*V9 h x+3*W9 h x)/g9 h x+8
def start9 (h x : ℕ) := (lower9 h x+1)/256
def count9 (h x : ℕ) := upper9 h x/256+1-start9 h x

theorem A9_eq (h x y : ℕ) :
    A9 h x y = tailGap7 h 2 2 (36*x^2) (rf 2 x) (rs 2 x) y := by
  unfold A9 G9 v9 w9 V9 W9 tailGap7 rGap
  unfold rLeft rRight
  norm_num [rf,rs]
  congr 1 <;> ring

theorem A9_mono {h x i y : ℕ} (hi : 0 < i) (hy : i≤y) : A9 h x i≤A9 h x y := by
  rw [A9_eq,A9_eq]
  exact Nat.le_of_mul_le_mul_right (le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 2))
    (scaled_gap7 hy h 2 2 (36*x^2) (rf 2 x) (rs 2 x))) (Nat.pow_pos hi)

/-- All fields below will be derived from an alleged equality, plus
the 2211 ordering of the primes. -/
structure Constraints9 (h x y z w : ℕ) : Prop where
  xp : x.Prime
  yp : y.Prime
  ox : Odd x
  oy : Odd y
  xy : x<y
  yz : y<z
  zw : z<w
  nx : NearPrefix h 36 36 1 1 x 4
  cut : 12*V9 h x+W9 h x<G9 h x
  pos : 4*v9 h x y+w9 h x y<G9 h x*y^2
  eq : A9 h x y*z*w=B9 h x y*(z+w)+C9 h x y
  near : z≤2*(G9 h x*y^2)/A9 h x y+1
  zbound : 4*u9 x y<2^h → z≤4*h*u9 x y+1
  wbound : 4*(u9 x y*z)<2^h → w≤2*h*(u9 x y*z)+1
  finish : 2^h≤2*(u9 x y*z*w)
  lattice : period7 h ≤ 2*(u9 x y*z*w)

theorem dyadic_bound9 {h u v w : ℕ} (hh : 2≤h)
    (he : rRight h 1 v w = rLeft h u) : v≤2*u := by
  have hal : h*2^h ≤ 2*rAlpha h := by
    unfold rAlpha
    have := Nat.mul_le_mul_right ((2:ℕ)^h) (show h≤2*(h-1) by omega)
    rw [mul_assoc] at this
    omega
  have hr : rAlpha h * v ≤ h * 2^h * u := by unfold rRight rLeft at he;omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<h*2^h by positivity)
  calc
    h*2^h*v ≤ 2*rAlpha h*v := Nat.mul_le_mul_right v hal
    _ = 2*(rAlpha h*v) := mul_assoc _ _ _
    _ ≤ 2*(h*2^h*u) := Nat.mul_le_mul_left 2 hr
    _ = _ := by ring

theorem partner_upper9 {A B C z w l : ℕ} (hc : 0<C)
    (he : A*z*w=B*(z+w)+C) (hl : l≤z) (ha : B<A*l) :
    w≤(B*l+C)/(A*l-B) := by
  have hw : B<A*w := by
    by_contra! hb
    have := Nat.mul_le_mul_right z hb
    rw [Nat.mul_add,mul_right_comm] at he
    omega
  have ht : (A*l-B)*w≤B*l+C := by
    rw [Nat.sub_mul]
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hl
    rw [hb] at he
    have h : A*l*w≤B*l+C+B*w := by
      linarith only [he,Nat.mul_le_mul_right b hw.le]
    omega
  exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt ha)).mpr (by rw [mul_comm];exact ht)

theorem linear_tail9 {A B C z w y : ℕ} (_hc : 0<C)
    (he : A*z*w=B*(z+w)+C) (hy : y≤z) (hz : z≤w) (hz0 : 0<z) :
    A*y^2 ≤ 2*B*y+C := by
  have hw := hy.trans hz
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hz0 (hz0.trans_le hz))
  calc
    A*y^2*(z*w) = (B*(z+w)+C)*y^2 := by rw [←he];ring
    _ ≤ _ := by
      linarith only [Nat.mul_le_mul_left (B*z*y) hw,
        Nat.mul_le_mul_left (B*w*y) hy,
        Nat.mul_le_mul_left C (Nat.mul_le_mul hy hw)]

/-- Once the smaller squared prime x is known, the next prime lies
in a short, closed interval with fully integral endpoints. -/
theorem next_window9 {h x y z w : ℕ} (p : Constraints9 h x y z w) :
    0<g9 h x ∧ lower9 h x<y ∧ y≤upper9 h x := by
  let G:=G9 h x
  let V:=V9 h x
  let W:=W9 h x
  let g:=g9 h x
  have hg : 0<g := Nat.sub_pos_of_lt p.cut
  have he : G=g+(12*V+W) := (Nat.sub_add_cancel p.cut.le).symm
  have hh : 4*(V*(3*y^2+(2*y+1)))+W*(y^2+(y+1))<G*y^2 := p.pos
  have hy := p.yp.pos
  have hl : (8*V+W)<g*y := by
    apply (Nat.mul_lt_mul_right hy).mp
    rw [he] at hh
    linarith only [hh,Nat.zero_le (4*V+W)]
  have ll : lower9 h x<y := max_lt p.xy
    ((Nat.div_lt_iff_lt_mul hg).mpr (by rw [mul_comm y g];exact hl))
  have hv : 0<V := Nat.mul_pos (show 0<rAlpha h from Nat.succ_pos _)
    ((rp_order 2 p.xp.pos).1.trans_le (rp_order 2 p.xp.pos).2.1)
  have hc : 0<C9 h x y := by
    change 0<V*(3*y^2+(2*y+1))+W*(y^2+(y+1))
    positivity
  have hu := linear_tail9 hc p.eq p.yz.le p.zw.le (hy.trans p.yz)
  have heq : A9 h x y+ (4*v9 h x y+w9 h x y)=G*y^2 := Nat.sub_add_cancel p.pos.le
  rw [he] at heq
  have hp : g*y^4 ≤ (20*V+3*W)*y^3+(15*V+4*W)*y^2+(6*V+3*W)*y+(V+W) := by
    unfold B9 C9 v9 w9 at hu
    unfold v9 w9 at heq
    unfold V W
    linarith only [hu, congrArg (fun t : ℕ => t*y^2) heq]
  have hy2 : 1≤y^2 := Nat.one_le_pow _ _ hy
  have hy1 : y≤y^2 := by simpa [sq] using Nat.mul_le_mul_left y hy
  have hu' : g*y≤20*V+3*W+8*g := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hy (n:=3))
    linarith only [hp,Nat.mul_le_mul_left (6*V+3*W) hy1,
      Nat.mul_le_mul_left (V+W) hy2, Nat.mul_le_mul_right (y^2) hl.le,
      Nat.zero_le (V*y^2)]
  have hm : y-8≤(20*V+3*W)/g := (Nat.le_div_iff_mul_le hg).mpr (by
    rw [Nat.sub_mul,mul_comm y g];omega)
  refine ⟨hg,ll,?_⟩
  change y≤(20*V+3*W)/g+8
  omega
#print axioms wheel9_dvd
#print axioms prime_in_factorial9
#print axioms candidate9_prime
#print axioms A9_eq
#print axioms A9_mono
#print axioms dyadic_bound9
#print axioms partner_upper9
#print axioms linear_tail9
#print axioms next_window9
end OeisA245212
