import A245212Round7
import A245212R17Residue
import A245212R17Budget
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

theorem oddplus17 {p : ℕ} (hp : p.Prime) (e : ℕ) (he : Odd e) :
    1+(p:ℤ) ∣ S (p^e) := by
  obtain ⟨t,rfl⟩:=he
  induction t with
  | zero => exact ⟨1,by rw [show 2*0+1=(1:ℕ) by decide,pponeS17 hp];ring⟩
  | succ t ih =>
    rw [show 2*(t+1)+1=1+(2*t+1)+1 by omega,S_block hp 1 (2*t+1),pponeS17 hp]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ih _)

theorem oddEX17 {p : ℕ} (hp : p.Prime) (ho : Odd p) {e : ℕ}
    (hs : ¬(2:ℤ) ∣ S (p^e)) : Even e := by
  rcases Nat.even_or_odd e with he|⟨t,rfl⟩
  · exact he
  · exact (hs (evenS17 hp ho t)).elim

theorem firstAll17 {m d : ℕ} (hd : d=3 ∨ d=5) (hm : Odd m) (hs : ¬(2:ℤ) ∣ S m)
    (h : d∣σ 1 m) : d∣m.divisors.card ∧ (d:ℤ)∣F m := by
  have hpr : Nat.Prime d:=by rcases hd with rfl|rfl <;> decide
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => rw [Nat.odd_iff] at hm;omega
  | one => simp [hpr.ne_one] at h
  | prime_pow p e hp he =>
    have ho:=hm.of_dvd_nat (dvd_pow_self p he.ne')
    have ht:=firstPower17 hp hd (oddEX17 hp ho hs) (by exact_mod_cast h)
    exact ⟨ht.1.trans ((Part17.refl _).td hp),ht.2⟩
  | coprime x y hx hy hc ix iy =>
    obtain ⟨ox,oy⟩:=Nat.odd_mul.mp hm
    rw [S_mul hc] at hs
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc] at h
    rw [hc.card_divisors_mul,F_mul hc]
    rcases hpr.dvd_mul.mp h with hh|hh
    · obtain ⟨ha,hb⟩:=ix ox (fun h => hs (dvd_mul_of_dvd_left h _)) hh
      exact ⟨dvd_mul_of_dvd_left ha _,dvd_mul_of_dvd_left hb _⟩
    · obtain ⟨ha,hb⟩:=iy oy (fun h => hs (dvd_mul_of_dvd_right h _)) hh
      exact ⟨dvd_mul_of_dvd_right ha _,dvd_mul_of_dvd_right hb _⟩

theorem nine17 {a b : ℕ} (h : 9∣a*b) : 9∣a ∨ 9∣b ∨ (3∣a ∧ 3∣b) := by
  have h1 : 3∣a*b := by omega
  rcases Nat.prime_three.dvd_mul.mp h1 with ⟨x,rfl⟩|⟨x,rfl⟩
  · have h2 : 3∣x*b := by rw [mul_assoc] at h;omega
    rcases Nat.prime_three.dvd_mul.mp h2 with h3|h3 <;> omega
  · have h2 : 3∣a*x := by rw [mul_left_comm] at h;omega
    rcases Nat.prime_three.dvd_mul.mp h2 with h3|h3 <;> omega

theorem secondAll17 {m : ℕ} (hm : Odd m) (hs : ¬(2:ℤ) ∣ S m)
    (h : 9∣σ 1 m) : (9:ℤ)∣F m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => rw [Nat.odd_iff] at hm;omega
  | one => norm_num at h
  | prime_pow p e hp he =>
    have ho:=hm.of_dvd_nat (dvd_pow_self p he.ne')
    exact secondPower17 hp (oddEX17 hp ho hs) (by exact_mod_cast h)
  | coprime x y hx hy hc ix iy =>
    obtain ⟨ox,oy⟩:=Nat.odd_mul.mp hm
    rw [S_mul hc] at hs
    have h1:=fun (hh : (2:ℤ)∣S x) => hs (dvd_mul_of_dvd_left hh _)
    have h2:=fun (hh : (2:ℤ)∣S y) => hs (dvd_mul_of_dvd_right hh _)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc] at h
    rw [F_mul hc]
    rcases nine17 h with hh|hh|⟨h3,h4⟩
    · exact dvd_mul_of_dvd_left (ix ox h1 hh) _
    · exact dvd_mul_of_dvd_right (iy oy h2 hh) _
    · exact mul_dvd_mul (firstAll17 (Or.inl rfl) ox h1 h3).2 (firstAll17 (Or.inl rfl) oy h2 h4).2

theorem dynS17 {k m : ℕ} (h : Eq17 k m) : ¬(2:ℤ)^(k+1)∣S m := by
  intro hs
  have hd := dvd_mul_of_dvd_right hs (2^(k+1)-1:ℤ)
  rw [h.sm,pow_succ] at hd
  have hh : (2:ℤ) ∣ 3*(m:ℤ) := by
    apply (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^k≠0)).mp
    convert hd using 1
    ring
  have ho:=Nat.odd_iff.mp h.odd
  omega

theorem dynF17 {k m : ℕ} (h : Eq17 k m) : ¬(2:ℤ)^(k+1)∣F m := by
  intro hf
  have hd:=dvd_mul_of_dvd_right hf (((k:ℤ)+1)*2^(k+1)-(2^(k+1)-1))
  rw [h.fm,pow_succ,mul_assoc (2^k)] at hd
  have hh := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^k≠0)).mp hd
  have ho : Odd (m:ℤ) := by rw [Int.odd_iff];have :=Nat.odd_iff.mp h.odd;omega
  have ht : Odd (2*((k:ℤ)+1)*m.divisors.card-3) := by
    rw [mul_assoc,Int.odd_iff];omega
  have hu:=Int.odd_iff.mp (ho.mul ht)
  omega

theorem strict_i17 {n : ℕ} (hn : 1<n) : 1< i17 n := by
  have h : (0:ℕ)<∑ d∈n.properDivisors,d :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨1,Nat.mem_properDivisors.mpr ⟨one_dvd _,hn⟩,by decide⟩
  have hs : n<σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  rw [i17,one_lt_div (by positivity)]
  exact_mod_cast hs
#print axioms oddplus17
#print axioms oddEX17
#print axioms firstAll17
#print axioms nine17
#print axioms secondAll17
#print axioms dynS17
#print axioms dynF17
#print axioms strict_i17
end OeisA245212
