import A245212Quartet26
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


structure Loss28 (h D C T L:ℤ) : Prop where
  d:0<D
  t:0<T
  l:0<L
  le:L≤T
  gap:h*D*(T-L)≤C*T

theorem Loss28.join {h D C T L d c t l:ℤ} (v:Loss28 h D C T L)
    (w:Loss28 h d c t l) (hh:0≤h) :
    Loss28 h (D*d) (C*d+D*c) (T*t) (L*l) := by
  have hd:=v.d;have hd':=w.d
  have ht:=v.t;have ht':=w.t
  refine ⟨mul_pos v.d w.d,mul_pos v.t w.t,mul_pos v.l w.l,
    mul_le_mul v.le w.le w.l.le v.t.le,?_⟩
  have h1:=mul_le_mul_of_nonneg_right v.gap (mul_pos hd' ht').le
  have h2:=mul_le_mul_of_nonneg_left w.gap (mul_pos hd ht).le
  have h3:=mul_nonneg (show 0≤h*D*d by positivity)
    (mul_nonneg (sub_nonneg.mpr v.le) (sub_nonneg.mpr w.le))
  linarith only [h1,h2,h3]

theorem local28 {p e m:ℕ} (hp:p.Prime) (hm:m≤e+1) :
    Loss28 m (b22 p) 1 ((p:ℤ)*P (p^e)) (b22 p*F (p^e)) := by
  have hd:0<b22 p:=by unfold b22;have:=hp.two_le;omega
  have hs:=s5_pos (Nat.pow_pos hp.pos (n:=e))
  have hf:=f5_pos (Nat.pow_pos hp.pos (n:=e))
  have ht:=mul_pos (Int.natCast_pos.mpr hp.pos) (P_pp_pos hp e)
  have h0:(p:ℤ)*P (p^e)-b22 p*F (p^e)=S (p^e):=by
    have h:=H_coeff hp e;unfold H at h;unfold b22;linarith only [h]
  refine ⟨hd,ht,mul_pos hd hf,by omega,?_⟩
  rw [h0,mul_assoc,b22,S_geom hp,P_pp hp]
  have h1:=(mul_le_mul_of_nonneg_right (show (m:ℤ)≤(e:ℤ)+1 by omega)
    (show 0≤(p:ℤ)^(e+1) by positivity))
  rw [pow_succ] at h1 ⊢
  linarith only [h1,Int.natCast_nonneg m]

structure Trio28 (p l r i j k:ℕ) : Prop where
  hp:p.Prime
  hl:l.Prime
  hr:r.Prime
  op:Odd p
  ol:Odd l
  orr:Odd r
  pl:p≠l
  pr:p≠r
  lr:l≠r
  i0:0< i
  ij:i≤j
  jk:j≤k
  eq:a (p^i*(l^j*r^k))=(σ 1 (p^i*(l^j*r^k)):ℤ)

variable {p l r i j k:ℕ}

theorem Trio28.pt (v:Trio28 p l r i j k) : 0<p^i*(l^j*r^k):=
  Nat.mul_pos (Nat.pow_pos v.hp.pos) (Nat.mul_pos (Nat.pow_pos v.hl.pos) (Nat.pow_pos v.hr.pos))

theorem Trio28.plr (v:Trio28 p l r i j k) : (p^i).Coprime (l^j*r^k) :=
  ((Nat.coprime_primes v.hp v.hl).mpr v.pl |>.pow i j).mul_right
    ((Nat.coprime_primes v.hp v.hr).mpr v.pr |>.pow i k)

theorem Trio28.lrc (v:Trio28 p l r i j k) : (l^j).Coprime (r^k) :=
  ((Nat.coprime_primes v.hl v.hr).mpr v.lr).pow j k

theorem Trio28.full (v:Trio28 p l r i j k) :
    F (p^i)*(F (l^j)*F (r^k))+S (p^i)*(S (l^j)*S (r^k))=
    2*P (p^i)*(P (l^j)*P (r^k)) := by
  have h:=equation19 v.pt v.eq
  rw [F_mul v.plr,S_mul v.plr,P_mul v.plr,F_mul v.lrc,S_mul v.lrc,P_mul v.lrc] at h
  linarith only [h]

theorem Trio28.band (v:Trio28 p l r i j k) :
    2*(p:ℤ)^i*((l:ℤ)^j*(r:ℤ)^k)<S (p^i)*(S (l^j)*S (r^k)) ∧
    S (p^i)*(S (l^j)*S (r^k))<4*(p:ℤ)^i*((l:ℤ)^j*(r:ℤ)^k) := by
  have h0:¬∃ t:ℕ,p^i*(l^j*r^k)=2^t:=by
    intro h
    obtain ⟨t,ht⟩:=h
    have hd:p∣2^t:=ht ▸ (dvd_mul_of_dvd_left (dvd_pow_self p v.i0.ne') _)
    have hh:=v.op
    have he:=Nat.le_of_dvd (by decide:0<2) (v.hp.dvd_of_dvd_pow hd)
    have hu:=v.hp.two_le
    rw [Nat.odd_iff] at hh;omega
  have h:=(solution_band6 v.pt h0 v.eq).2.2
  rw [S_mul v.plr,S_mul v.lrc,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_pow] at h
  rw [mul_assoc 2,mul_assoc 4]
  exact h

#print axioms Loss28.join
#print axioms local28
#print axioms Trio28.pt
#print axioms Trio28.plr
#print axioms Trio28.lrc
#print axioms Trio28.full
#print axioms Trio28.band
end OeisA245212
