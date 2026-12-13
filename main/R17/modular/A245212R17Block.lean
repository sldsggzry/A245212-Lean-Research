import A245212Round7
import A245212R17Frame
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

def Part17 (n x : ℕ) := ∃ y : ℕ, x.Coprime y ∧ n=x*y

theorem Part17.refl (n : ℕ) : Part17 n n := ⟨1,by simp,by simp⟩

theorem Part17.trans {n x y : ℕ} (h : Part17 n x) (hh : Part17 x y) : Part17 n y := by
  obtain ⟨a,ha,rfl⟩:=h
  obtain ⟨b,hb,rfl⟩:=hh
  exact ⟨b*a,hb.mul_right (ha.of_dvd_left (dvd_mul_right _ _)),Nat.mul_assoc _ _ _⟩

theorem Part17.dvd {n x : ℕ} (h : Part17 n x) : x ∣ n := by
  obtain ⟨a,ha,rfl⟩:=h;exact dvd_mul_right _ _

theorem Part17.sd {n x : ℕ} (h : Part17 n x) : S x ∣ S n := by
  obtain ⟨a,ha,rfl⟩:=h;rw [S_mul ha];exact dvd_mul_right _ _

theorem Part17.fd {n x : ℕ} (h : Part17 n x) : F x ∣ F n := by
  obtain ⟨a,ha,rfl⟩:=h;rw [F_mul ha];exact dvd_mul_right _ _

theorem Part17.td {n p e : ℕ} (h : Part17 n (p^e)) (hp : p.Prime) : e+1 ∣ n.divisors.card := by
  obtain ⟨a,ha,rfl⟩:=h
  rw [ha.card_divisors_mul,Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range]
  exact dvd_mul_right _ _

theorem Part17.pd {n p e : ℕ} (h : Part17 n (p^e)) (he : 0<e) : p ∣ n :=
  (dvd_pow_self _ he.ne').trans h.dvd

structure Split17 (n p e b : ℕ) : Prop where
  pr : p.Prime
  pos : 0<b
  cop : p.Coprime b
  eq : n=p^e*b

theorem split17 {n p : ℕ} (hn : 0<n) (hp : p.Prime) :
    ∃ e b, Split17 n p e b :=
  ⟨_,_,hp,Nat.ordCompl_pos p hn.ne',Nat.coprime_ordCompl hp hn.ne',
    (Nat.ordProj_mul_ordCompl_eq_self n p).symm⟩

theorem Split17.left {n p e b : ℕ} (h : Split17 n p e b) : Part17 n (p^e) :=
  ⟨b,h.cop.pow_left e,h.eq⟩

theorem Split17.right {n p e b : ℕ} (h : Split17 n p e b) : Part17 n b :=
  ⟨p^e,(h.cop.pow_left e).symm,h.eq.trans (Nat.mul_comm _ _)⟩

theorem Split17.clear {n p e b : ℕ} (h : Split17 n p e b) : ¬p∣b :=
  h.pr.coprime_iff_not_dvd.mp h.cop

theorem Split17.powpos {n p e b : ℕ} (h : Split17 n p e b) (hd : p ∣ n) : 0<e := by
  by_contra! h0
  rw [h.eq,show e=0 by omega,pow_zero,one_mul] at hd
  exact h.clear hd

theorem Split17.s {n p e b : ℕ} (h : Split17 n p e b) : S n=S (p^e)*S b := by
  rw [h.eq,S_mul (h.cop.pow_left _)]

theorem Split17.f {n p e b : ℕ} (h : Split17 n p e b) : F n=F (p^e)*F b := by
  rw [h.eq,F_mul (h.cop.pow_left _)]

theorem Split17.i {n p e b : ℕ} (h : Split17 n p e b) : i17 n=i17 (p^e)*i17 b := by
  rw [h.eq,i17_mul (h.cop.pow_left _)]

theorem Split17.r {n p e b : ℕ} (h : Split17 n p e b) (u v : ℕ) :
    r17 u v n=r17 u v (p^e)*r17 u v b := by
  rw [h.eq,r17_mul (h.cop.pow_left _) u v]

theorem Split17.d {n p e b : ℕ} (h : Split17 n p e b) :
    d17 n=d17 (p^e)*d17 b := h.r _ _

theorem Split17.from_prime {n p e b : ℕ} (h : Split17 n p e b) {q : ℕ} (hq : q.Prime)
    (hq' : q≠p) (hd : q∣n) : q∣b := by
  rw [h.eq] at hd
  exact (hq.dvd_mul.mp hd).resolve_left (fun hq0 =>
    hq' ((Nat.dvd_prime h.pr).mp (hq.dvd_of_dvd_pow hq0) |>.resolve_left hq.ne_one))

theorem pponeS17 {p : ℕ} (hp : p.Prime) : S (p^1)=1+(p:ℤ) := by
  rw [S_step hp 0];norm_num [S]

theorem pponeF17 {p : ℕ} (hp : p.Prime) : F (p^1)=1+2*(p:ℤ) := by
  rw [F_step hp 0,P_pp hp 1];norm_num [F,P];ring

theorem evenS17 {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    (2:ℤ) ∣ S (p^(2*t+1)) := even_iff_two_dvd.mp (S_odd_power hp ho t)

theorem evenF17 {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    (2:ℤ) ∣ F (p^(4*t+2)) := by
  have h:= (F_mod_two hp ho (2*t+1)).1
  rw [show 2*(2*t+1)=4*t+2 by omega] at h
  omega

theorem fourS17 {p : ℕ} (hp : p.Prime) (ho : Odd p) (t : ℕ) :
    (4:ℤ) ∣ S (p^(4*t+3)) := by
  have hh := S_double hp t
  rw [show 4*t+3=2*(2*t+1)+1 by omega,hh]
  have op : Odd (p:ℤ) := by rw [Int.odd_iff];rw [Nat.odd_iff] at ho;omega
  have he : (2:ℤ) ∣ 1+(p:ℤ)^(2*t+1+1) :=
    even_iff_two_dvd.mp (odd_one.add_odd op.pow)
  exact (show (2:ℤ)*2 ∣ _ from mul_dvd_mul he (evenS17 hp ho t))
#print axioms Part17.refl
#print axioms Part17.trans
#print axioms Part17.dvd
#print axioms Part17.sd
#print axioms Part17.fd
#print axioms Part17.td
#print axioms Part17.pd
#print axioms split17
#print axioms Split17.left
#print axioms Split17.right
#print axioms Split17.clear
#print axioms Split17.powpos
#print axioms Split17.s
#print axioms Split17.f
#print axioms Split17.i
#print axioms Split17.r
#print axioms Split17.d
#print axioms Split17.from_prime
#print axioms pponeS17
#print axioms pponeF17
#print axioms evenS17
#print axioms evenF17
#print axioms fourS17
end OeisA245212
