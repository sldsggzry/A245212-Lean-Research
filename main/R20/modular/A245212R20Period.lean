import A245212Supply19
import A245212R20Power
import A245212R20Fermat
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


/-- Equality to the identity element for all three local factors. -/
structure Quiet20 (d x : ℕ) : Prop where
  s : S x ≡ 1 [ZMOD (d:ℤ)]
  f : F x ≡ 1 [ZMOD (d:ℤ)]
  t : P x ≡ 1 [ZMOD (d:ℤ)]

theorem Quiet20.mul {d x y:ℕ} (hx:Quiet20 d x) (hy:Quiet20 d y) (hc:x.Coprime y) :
    Quiet20 d (x*y) := by
  constructor
  · rw [S_mul hc];simpa only [one_mul] using hx.s.mul hy.s
  · rw [F_mul hc];simpa only [one_mul] using hx.f.mul hy.f
  · rw [P_mul hc];simpa only [one_mul] using hx.t.mul hy.t

theorem two_to_three20 {q e d:ℕ} (hq:q.Prime) (hc:d.Coprime q)
    (hs:(d:ℤ)∣S (q^e)-1) (hf:(d:ℤ)∣F (q^e)-1) :
    Quiet20 d (q^e) := by
  have hh:=H_coeff hq e
  unfold H at hh
  have hd : (d:ℤ)∣(P (q^e)-1)*q:=by
    rw [show (P (q^e)-1)*q=S (q^e)-1+((q:ℤ)-1)*(F (q^e)-1) by linarith only [hh]]
    exact dvd_add hs (dvd_mul_of_dvd_right hf _)
  exact ⟨(Int.modEq_iff_dvd.mpr hs).symm,(Int.modEq_iff_dvd.mpr hf).symm,
    (Int.modEq_iff_dvd.mpr (stripN19 hc hd)).symm⟩

theorem clock20 {p q u:ℕ} (hq:q.Prime) (ho:Odd p) (hc:p.Coprime q)
    (hu:(q:ℤ)^u ≡ 1 [ZMOD (p:ℤ)]) (d:ℕ) :
    Quiet20 (p^d) (q^(u*p^d)) := by
  induction d with
  | zero => constructor <;>simp [Int.ModEq]
  | succ d ih =>
    have hu' : (q:ℤ)^(u*p^d) ≡ 1 [ZMOD (p:ℤ)] := by rw [pow_mul];simpa using hu.pow (p^d)
    obtain ⟨hs,hf⟩:=lift20 hq (ho.mul ho.pow) hu'
      (Int.modEq_iff_dvd.mp ih.s.symm) (Int.modEq_iff_dvd.mp ih.f.symm)
    rw [pow_succ,←Nat.mul_assoc,Nat.mul_comm (p^d) p]
    exact two_to_three20 hq (hc.mul_left (hc.pow_left d)) hs hf

theorem frobenius20 {p:ℕ} (hp:p.Prime) (x d:ℕ) :
    (x:ℤ)^(p^d) ≡ (x:ℤ) [ZMOD (p:ℤ)] := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_mul]
    exact (ih.pow p).trans (Int.modEq_iff_dvd.mpr (binom20 hp x)).symm

theorem period20 {p q e d:ℕ} (hp:p.Prime) (ho:Odd p) (hq:q.Prime) (hc:p.Coprime q)
    (hd:0<d) :
    Quiet20 (p^d) (q^e) ↔ p^d∣e ∧ (q:ℤ)^e ≡ 1 [ZMOD (p:ℤ)] := by
  have hfr (u:ℕ) : (q:ℤ)^(u*p^d) ≡ (q:ℤ)^u [ZMOD (p:ℤ)]:=by
    rw [pow_mul];simpa only [Nat.cast_pow] using frobenius20 hp (q^u) d
  constructor
  · intro h
    have ht:=Int.modEq_iff_dvd.mp h.s.symm
    have hg:=S_geom hq e
    rw [pow_succ] at hg
    have hu : ((p^d:ℕ):ℤ)∣(q:ℤ)^e-1:=by
      apply stripN19 (hc.pow_left d)
      rw [show ((q:ℤ)^e-1)*q=((q:ℤ)-1)*(S (q^e)-1) by linarith only [hg]]
      exact dvd_mul_of_dvd_right ht _
    have hv:=dvd_sub (Int.modEq_iff_dvd.mp h.t.symm) (dvd_mul_of_dvd_left hu ((e:ℤ)+1))
    rw [P_pp hq,show (q:ℤ)^e*((e:ℤ)+1)-1-((q:ℤ)^e-1)*((e:ℤ)+1)=(e:ℤ) by ring] at hv
    exact ⟨by exact_mod_cast hv,(Int.modEq_iff_dvd.mpr ((Int.natCast_dvd_natCast.mpr
      (dvd_pow_self p hd.ne')).trans hu)).symm⟩
  · rintro ⟨⟨u,rfl⟩,hu⟩
    rw [Nat.mul_comm (p^d) u] at *
    exact clock20 hq ho hc ((hfr u).symm.trans hu) d

#print axioms Quiet20.mul
#print axioms two_to_three20
#print axioms clock20
#print axioms frobenius20
#print axioms period20
end OeisA245212
