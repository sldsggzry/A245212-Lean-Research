import A245212R14All
import A245212R15Coord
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

theorem satNum15 {p h : ℕ} (hp : 2≤p) (hh : 2≤h) :
    0<(sat15 p h).d ∧ ∃ a b : ℕ, (sat15 p h).f*(sat15 p h).d=(p:ℚ)*a ∧
      (sat15 p h).s*(sat15 p h).d=(p:ℚ)*b := by
  have hp' : (1:ℚ)<p := by exact_mod_cast (by omega : 1<p)
  have hh' : (0:ℚ)<h := by exact_mod_cast (by omega : 0<h)
  have hq : 1≤p-1 := by omega
  have hd : 1≤h*(p-1) := Nat.mul_pos (by omega) hq
  have hc : 0<(p:ℚ)-1 := by linarith
  refine ⟨Nat.mul_pos (by omega) (Nat.pow_pos hq),h*(p-1)-1,p-1,?_,?_⟩
  all_goals
    simp only [sat15,A15,B15,X15,Nat.cast_sub hd,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
    field_simp

theorem satInt15 {p h : ℕ} (hp : 2≤p) (hh : 2≤h) :
    num15 (sat15 p h) := by
  obtain ⟨hd,a,b,ha,hb⟩:=satNum15 hp hh
  exact ⟨hd,p*a,p*b,by rw [ha,Nat.cast_mul],by rw [hb,Nat.cast_mul]⟩

theorem farInt15 {h : ℕ} (hh : 2≤h) : num15 (far15 h) := by
  have h0 : 0<h := by omega
  refine ⟨h0,h,1,by simp [far15],?_⟩
  simp only [far15,Nat.cast_one]
  field_simp

theorem expr15 {p e : ℕ} (hp : p.Prime) :
    (exact15 p (e+1)).f*(exact15 p (e+1)).d=(F (p^e):ℚ) ∧
    (exact15 p (e+1)).s*(exact15 p (e+1)).d=(S (p^e):ℚ) := by
  have hp1 : (1:ℚ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℚ)<p := by linarith
  have hd : (0:ℚ)<p-1 := by linarith
  have hs : ((p:ℚ)-1)*(S (p^e):ℚ)=(p:ℚ)^(e+1)-1 := by exact_mod_cast S_geom hp e
  have hc : ((p:ℚ)-1)*((F (p^e):ℚ)-(P (p^e):ℚ))=(P (p^e):ℚ)-(S (p^e):ℚ) := by
    exact_mod_cast (show ((p:ℤ)-1)*(F (p^e)-P (p^e))=P (p^e)-S (p^e) from H_coeff hp e)
  have hP : (P (p^e):ℚ)=(p:ℚ)^e*(e+1:ℚ) := by rw [P_pp hp];push_cast;rfl
  rw [hP] at hc
  have h1 : (exact15 p (e+1)).s*(exact15 p (e+1)).d=(S (p^e):ℚ) := by
    apply mul_left_cancel₀ hd.ne'
    rw [hs]
    simp only [exact15,B15,X15,u15,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
  refine ⟨?_,h1⟩
  apply mul_left_cancel₀ hd.ne'
  have h2 : ((p:ℚ)-1)*(exact15 p (e+1)).f+(exact15 p (e+1)).s=p := by
    simp only [exact15,A15,B15,X15]
    field_simp;ring
  have h3:=congrArg (fun t : ℚ => t*(exact15 p (e+1)).d) h2
  rw [add_mul,h1,show ((exact15 p (e+1)).d:ℚ)=(e+1:ℚ)*p^e by simp [exact15]] at h3
  rw [show ((exact15 p (e+1)).d:ℚ)=(e+1:ℚ)*p^e by simp [exact15]]
  linarith only [hc,h3]

theorem exactInt15 {p h : ℕ} (hp : p.Prime) (hh : 2≤h) : num15 (exact15 p h) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  obtain ⟨hf,hs⟩:=expr15 (e:=e) hp
  have hpp := Nat.pow_pos (n:=e) hp.pos
  refine ⟨Nat.mul_pos (by omega) (Nat.pow_pos hp.pos),(F (p^e)).toNat,(S (p^e)).toNat,?_,?_⟩
  · rw [hf];exact_mod_cast (Int.toNat_of_nonneg (f5_pos hpp).le).symm
  · rw [hs];exact_mod_cast (Int.toNat_of_nonneg (s5_pos hpp).le).symm
#print axioms satNum15
#print axioms satInt15
#print axioms farInt15
#print axioms expr15
#print axioms exactInt15
end OeisA245212
