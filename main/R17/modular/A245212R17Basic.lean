import A245212Round7
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

def f17 (n : ℕ) : ℚ := (F n : ℚ)/(P n : ℚ)
def i17 (n : ℕ) : ℚ := (S n : ℚ)/(n : ℚ)
def r17 (u v n : ℕ) : ℚ := (f17 n)^u/(i17 n)^v
abbrev d17 := r17 4 3
abbrev g17 := r17 6 5
abbrev z17 := r17 2 1

theorem f17_pos {n : ℕ} (hn : 0<n) : 0<f17 n := by
  exact div_pos (by exact_mod_cast f5_pos hn) (by exact_mod_cast p5_pos hn)

theorem i17_one {n : ℕ} (hn : 0<n) : 1≤ i17 n := by
  rw [i17,one_le_div (by positivity)]
  exact_mod_cast sigma_base6 hn

theorem i17_pos {n : ℕ} (hn : 0<n) : 0< i17 n := zero_lt_one.trans_le (i17_one hn)

theorem r17_pos {n : ℕ} (u v : ℕ) (hn : 0<n) : 0<r17 u v n :=
  div_pos (pow_pos (f17_pos hn) _) (pow_pos (i17_pos hn) _)

theorem f17_mul {m n : ℕ} (hc : m.Coprime n) : f17 (m*n)=f17 m*f17 n := by
  rw [f17,F_mul hc,P_mul hc,Int.cast_mul,Int.cast_mul,f17,f17];ring

theorem i17_mul {m n : ℕ} (hc : m.Coprime n) : i17 (m*n)=i17 m*i17 n := by
  rw [i17,S_mul hc,Int.cast_mul,Nat.cast_mul,i17,i17];ring

theorem r17_mul {m n : ℕ} (hc : m.Coprime n) (u v : ℕ) :
    r17 u v (m*n)=r17 u v m*r17 u v n := by
  rw [r17,f17_mul hc,i17_mul hc,mul_pow,mul_pow,r17,r17];ring

theorem r17_one (u v : ℕ) : r17 u v 1=1 := by norm_num [r17,i17,f17,F,S,P]

theorem z17_min {n : ℕ} (hn : 0<n) : 1≤z17 n := by
  rw [z17,r17,one_le_div (pow_pos (i17_pos hn) _),pow_one,i17,f17,div_pow]
  have hp : (0:ℚ)<P n := by exact_mod_cast p5_pos hn
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm ((F n:ℚ)^2)]
  exact_mod_cast abundancy_square5 hn

theorem f17_solution {n : ℕ} (hn : 0<n) (ha : a n=(σ 1 n:ℤ)) : f17 n<2 := by
  have h0 : D n=0 := sub_eq_zero.mpr ha
  rw [D_eq hn] at h0
  rw [f17,div_lt_iff₀ (by exact_mod_cast p5_pos hn)]
  exact_mod_cast (by linarith only [h0,s5_pos hn] : F n<2*P n)

theorem f17_pp {p : ℕ} (hp : p.Prime) (e : ℕ) :
    f17 (p^e)=(F (p^e):ℚ)/((p:ℚ)^e*(e+1:ℚ)) := by
  rw [f17,P_pp hp];push_cast;rfl

theorem i17_pp (p e : ℕ) : i17 (p^e)=(S (p^e):ℚ)/(p:ℚ)^e := by
  rw [i17,Nat.cast_pow]

theorem i17_lt {p : ℕ} (hp : p.Prime) (e : ℕ) : i17 (p^e)<p/(p-1:ℚ) := by
  have hp1 : (1:ℚ)<p := by exact_mod_cast hp.one_lt
  have hf : ((p:ℚ)-1)*S (p^e)=(p:ℚ)^(e+1)-1 := by exact_mod_cast S_geom hp e
  rw [i17_pp,div_lt_div_iff₀ (by positivity) (by linarith)]
  rw [pow_succ] at hf
  linarith only [hf]

theorem i17_mono {p : ℕ} (hp : p.Prime) {e d : ℕ} (h : e≤d) :
    i17 (p^e) ≤ i17 (p^d) := by
  induction d,h using Nat.le_induction with
  | base => exact le_rfl
  | succ d hde ih =>
    have hp1 : (1:ℚ)<p := by exact_mod_cast hp.one_lt
    have hs : (p:ℚ)*S (p^d)=S (p^(d+1))-1 := by
      have hg:=S_geom hp d
      rw [S_step hp];push_cast
      exact_mod_cast (by linarith only [hg] : (p:ℤ)*S (p^d)=S (p^d)+(p:ℤ)^(d+1)-1)
    apply ih.trans
    rw [i17_pp,i17_pp,div_le_div_iff₀ (by positivity) (by positivity),pow_succ]
    linarith only [congrArg (fun w:ℚ=>w*p^d) hs,show (0:ℚ)<p^d by positivity]

theorem f17_mono {p : ℕ} (hp : p.Prime) {e d : ℕ} (h : e≤d) :
    f17 (p^e) ≤ f17 (p^d) := by
  induction d,h using Nat.le_induction with
  | base => exact le_rfl
  | succ d hde ih =>
    have hp1 : (1:ℚ)<p := by exact_mod_cast hp.one_lt
    have hf : (p:ℤ)*F (p^d)+S (p^(d+1))=F (p^(d+1)) := by
      have hg:=L_pp hp d
      unfold L H at hg
      rw [S_step hp,F_step hp,P_pp hp]
      rw [P_pp hp] at hg
      push_cast;rw [pow_succ];linarith only [hg]
    have hl : F (p^d)≤((d:ℤ)+1)*S (p^d) := by
      clear ih hf hde
      induction d with
      | zero => norm_num [F,S,P]
      | succ d ih =>
        rw [F_step hp,S_step hp,P_pp hp]
        push_cast
        linarith only [ih,s5_pos (Nat.pow_pos hp.pos (n:=d))]
    have hx : ((d:ℤ)+2)*p*F (p^d) ≤ ((d:ℤ)+1)*F (p^(d+1)) := by
      have hh : (p:ℤ)*S (p^d)+1=S (p^(d+1)) := by
        rw [S_step hp]; linarith only [S_geom hp d]
      linarith only [mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg p),
        congrArg (fun w:ℤ => (d+1:ℤ)*w) hh,congrArg (fun w:ℤ => (d+1:ℤ)*w) hf,Int.natCast_nonneg d]
    have hq : ((d:ℚ)+2)*p*F (p^d) ≤ ((d:ℚ)+1)*F (p^(d+1)) := by exact_mod_cast hx
    apply ih.trans
    rw [f17_pp hp,f17_pp hp,div_le_div_iff₀ (by positivity) (by positivity),pow_succ]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hq (show (0:ℚ)≤p^d by positivity)]
#print axioms f17_pos
#print axioms i17_one
#print axioms i17_pos
#print axioms r17_pos
#print axioms f17_mul
#print axioms i17_mul
#print axioms r17_mul
#print axioms r17_one
#print axioms z17_min
#print axioms f17_solution
#print axioms f17_pp
#print axioms i17_pp
#print axioms i17_lt
#print axioms i17_mono
#print axioms f17_mono
end OeisA245212
