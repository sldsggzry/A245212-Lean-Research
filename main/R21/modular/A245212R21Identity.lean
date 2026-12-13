import A245212Clocks20
import A245212R21Pair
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


theorem Pair21.cancel {p q x e b:ℕ} (v:Pair21 p q x e b) :
    (p:ℤ)^(e+1)*q^(b+1)*Z21 p q x e b+
    (K21 p q x*(T21 q b-1)-N21 p q x)*q^(b+1)+
    (K21 p q x*(T21 p e-1)-N21 p q x)*p^(e+1)+K21 p q x+N21 p q x=0 := by
  have hn:0<p^e*(q^b*x):=Nat.mul_pos (Nat.pow_pos v.hp.pos) (Nat.mul_pos (Nat.pow_pos v.hq.pos) v.pos)
  have hh:=equation19 hn v.eq
  have h1:=(v.pq.pow_right b).mul_right v.px |>.pow_left e
  have h2:=v.qx.pow_left b
  rw [F_mul h1,S_mul h1,P_mul h1,F_mul h2,S_mul h2,P_mul h2,P_pp v.hp,P_pp v.hq] at hh
  have hs :
      K21 p q x*(((p:ℤ)-1)^2*F (p^e))*(((q:ℤ)-1)^2*F (q^b))+
      N21 p q x*(((p:ℤ)-1)*S (p^e))*(((q:ℤ)-1)*S (q^b))=
      2*(R21 p q)^2*P x*((e:ℤ)+1)*((b:ℤ)+1)*p^(e+1)*q^(b+1) := by
    rw [pow_succ (p:ℤ) e,pow_succ (q:ℤ) b,N21,K21,R21]
    linarith only [congrArg (fun z:ℤ=>p*q*((p:ℤ)-1)^2*((q:ℤ)-1)^2*z) hh]
  rw [F_exact21 v.hp,F_exact21 v.hq,S_geom v.hp,S_geom v.hq,←T21,←T21] at hs
  unfold Z21
  linarith only [hs]

theorem Pair21.posK {p q x e b:ℕ} (v:Pair21 p q x e b) : 0<K21 p q x :=
  mul_pos (mul_pos (Int.natCast_pos.mpr v.hp.pos) (Int.natCast_pos.mpr v.hq.pos)) (f5_pos v.pos)

theorem Pair21.posR {p q x e b:ℕ} (v:Pair21 p q x e b) : 0<R21 p q :=
  mul_pos (sub_pos.mpr (by exact_mod_cast v.hp.one_lt))
    (sub_pos.mpr (by exact_mod_cast v.hq.one_lt))

theorem Pair21.posN {p q x e b:ℕ} (v:Pair21 p q x e b) : 0<N21 p q x :=
  mul_pos (mul_pos (mul_pos (Int.natCast_pos.mpr v.hp.pos)
    (Int.natCast_pos.mpr v.hq.pos)) v.posR) (s5_pos v.pos)

theorem Pair21.capN {p q x e b:ℕ} (v:Pair21 p q x e b) :
    3*N21 p q x ≤ 2*K21 p q x*R21 p q := by
  unfold K21 N21
  have hr:=v.posR
  linarith only [mul_le_mul_of_nonneg_left (ratio21 v.big) (show 0≤(p:ℤ)*q*R21 p q by positivity)]

theorem Pair21.exactQ {p q x e b:ℕ} (v:Pair21 p q x e b) (h:Z21 p q x e b=0) :
    q∣x.divisors.card ∨ q∣e+1 ∨ q∣b+1 := by
  unfold Z21 K21 N21 at h
  have hs : (q:ℤ)∣2*(R21 p q)^2*P x*((e:ℤ)+1)*((b:ℤ)+1):=by
    rw [←sub_eq_zero.mp h]
    have hd : (q:ℤ)∣(p:ℤ)*q:=dvd_mul_left _ _
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have ht : q∣2*((p-1)*(q-1))^2*(x*x.divisors.card)*(e+1)*(b+1):=by
    apply Int.natCast_dvd_natCast.mp
    push_cast [Nat.cast_sub v.hp.one_le,Nat.cast_sub v.hq.one_le]
    exact hs
  have hq2 : ¬q∣2:=by intro hq;have:=Nat.le_of_dvd (by decide:0<2) hq;have:=v.q3;omega
  have hqp : ¬q∣p-1:=by intro hq;have:=Nat.le_of_dvd (Nat.sub_pos_of_lt v.hp.one_lt) hq;have:=v.lt;omega
  have hqq : ¬q∣q-1:=by intro hq;have:=Nat.le_of_dvd (Nat.sub_pos_of_lt v.hq.one_lt) hq;have:=v.q3;omega
  have hqR : ¬q∣((p-1)*(q-1))^2:=fun hh=>hqq ((v.hq.dvd_mul.mp (v.hq.dvd_of_dvd_pow hh)).resolve_left hqp)
  have hqx:=v.hq.coprime_iff_not_dvd.mp v.qx
  rcases v.hq.dvd_mul.mp ht with ht|ht
  · rcases v.hq.dvd_mul.mp ht with ht|ht
    · rcases v.hq.dvd_mul.mp ht with ht|ht
      · exact (hqR ((v.hq.dvd_mul.mp ht).resolve_left hq2)).elim
      · exact Or.inl ((v.hq.dvd_mul.mp ht).resolve_left hqx)
    · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr ht)

#print axioms Pair21.cancel
#print axioms Pair21.posK
#print axioms Pair21.posR
#print axioms Pair21.posN
#print axioms Pair21.capN
#print axioms Pair21.exactQ
end OeisA245212
