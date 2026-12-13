import A245212R13All
import A245212R14Basis

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- Repetition of powers modulo a positive modulus, proved by a
finite pigeonhole argument. No primality assumption on R. -/
theorem repeat14 {p R : ℕ} (hr : 0<R) (hc : p.Coprime R) :
    ∃ t : ℕ, 0<t ∧ p^t ≡ 1 [MOD R] := by
  let f : Fin (R+1) → Fin R := fun i => ⟨p^i.val%R,Nat.mod_lt _ hr⟩
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have haux (i j : Fin (R+1)) (hlt : i<j) (hij : f i=f j) :
      ∃ t : ℕ, 0<t ∧ p^t ≡ 1 [MOD R] := by
    refine ⟨j.val-i.val,Nat.sub_pos_of_lt hlt,?_⟩
    apply Nat.ModEq.cancel_left_of_coprime (hc.symm.pow_right i.val)
    rw [←pow_add,Nat.add_sub_of_le hlt.le,mul_one]
    exact congrArg Fin.val hij.symm
  rcases lt_or_gt_of_ne hxy with h|h
  · exact haux _ _ h he
  · exact haux _ _ h he.symm

/-- If p^e and the exponent are respectively 1 and 0 modulo
M(p-1)^2, then the entire local triple is 1 modulo M. -/
theorem neutral_block14 {p e M : ℕ} (hp : p.Prime)
    (he : M*(p-1)^2 ∣ e) (hpow : p^e ≡ 1 [MOD M*(p-1)^2]) :
    p^e ≡ 1 [MOD M] ∧ P (p^e) ≡ 1 [ZMOD (M:ℤ)] ∧
      F (p^e) ≡ 1 [ZMOD (M:ℤ)] ∧ S (p^e) ≡ 1 [ZMOD (M:ℤ)] := by
  have hx := Nat.modEq_iff_dvd.mp hpow.symm
  have ht : ((M:ℤ)*((p:ℤ)-1)^2) ∣ (e:ℤ) := by
    have h := Int.natCast_dvd_natCast.mpr he
    push_cast [Nat.cast_sub hp.one_lt.le] at h
    exact h
  push_cast [Nat.cast_sub hp.one_lt.le] at hx
  obtain ⟨x,hx⟩:=hx
  obtain ⟨t,ht⟩:=ht
  have hp1 : (p:ℤ)-1≠0 := by have := hp.one_lt;omega
  let u:=((p:ℤ)-1)*(x*((e:ℤ)+1)+t)
  let v:=(p:ℤ)*x
  have hP : P (p^e)=1+(M:ℤ)*((p:ℤ)-1)*u := by
    rw [P_pp hp]
    unfold u
    linarith only [congrArg (fun z:ℤ => z*((e:ℤ)+1)) hx,ht]
  have hS : S (p^e)=1+(M:ℤ)*((p:ℤ)-1)*v := by
    apply mul_left_cancel₀ hp1
    rw [S_geom hp,pow_succ]
    unfold v
    linarith only [congrArg (fun z:ℤ => z*p) hx]
  have hH : H (p^e)=(M:ℤ)*(u-v) := by
    apply mul_left_cancel₀ hp1
    rw [H_coeff hp,hP,hS];ring
  unfold H at hH
  refine ⟨Nat.ModEq.of_dvd (dvd_mul_right _ _) hpow,?_,?_,?_⟩
  · apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,hP]
    exact ⟨((p:ℤ)-1)*u,by ring⟩
  · apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    exact ⟨u-v+((p:ℤ)-1)*u,by linarith only [hH,hP]⟩
  · apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,hS]
    exact ⟨((p:ℤ)-1)*v,by ring⟩

theorem neutral_choice14 {M p n : ℕ} (hp : p.Prime) (hp3 : 3<p)
    (hn : 0<n) (hM : 0<M) (hc : p.Coprime M) (hd : p.Coprime n) :
    ∃ e : ℕ, 0<e ∧ 24 ∣ e ∧ M*(p-1)^2 ∣ e ∧ p^e ≡ 1 [MOD M*(p-1)^2] ∧
      a (n*p^e) ≠ (σ 1 (n*p^e) : ℤ) := by
  let R:=M*(p-1)^2
  have hr : 0<R := Nat.mul_pos hM (Nat.pow_pos (Nat.sub_pos_of_lt hp.one_lt))
  have hcp : p.Coprime (p-1) := (Nat.coprime_self_sub_right hp.one_lt.le).mpr (Nat.coprime_one_right _)
  obtain ⟨t,ht,hpow⟩:=repeat14 hr (hc.mul_right (hcp.pow_right 2))
  let e:=t*(24*R)
  have he : 0<e := Nat.mul_pos ht (by positivity)
  have h24 : 24 ∣ e := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hR : R ∣ e := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have h1 : p^e ≡ 1 [MOD R] := by
    unfold e;rw [pow_mul];simpa only [one_pow] using hpow.pow (24*R)
  by_cases hh : a (n*p^e) = (σ 1 (n*p^e) : ℤ)
  · refine ⟨e*2,by omega,dvd_mul_of_dvd_left h24 _,dvd_mul_of_dvd_left hR _,?_,?_⟩
    · rw [pow_mul];simpa only [one_pow] using h1.pow 2
    · intro hh'
      rw [mul_comm n] at hh hh'
      exact (show p≠2 by omega) (two_solutions_only_dyadic hp hn hd
        (show e<e*2 by omega) hh hh').1
  · exact ⟨e,he,h24,hR,h1,hh⟩
#print axioms repeat14
#print axioms neutral_block14
#print axioms neutral_choice14
end OeisA245212
