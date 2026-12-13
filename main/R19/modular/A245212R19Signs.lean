import A245212Denominator18
import A245212R19Support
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


theorem signs_plus19 {p e : ℕ} (hp : p.Prime) (he : 0<e)
    (hm : (p:ℤ) ≡ 1 [ZMOD 3]) (hs : ¬(3:ℤ)∣S (p^e)) :
    Signs19 (p^e) := by
  obtain ⟨h1,h2⟩:=linear17 (d:=3) hp hm e
  have hp1 : p%3=1:=by unfold Int.ModEq at hm;omega
  have he' : e%3=0 ∨ e%3=1:=by unfold Int.ModEq at h1;omega
  have h3:= (hm.pow e).mul (Int.ModEq.refl (n:=3) ((e:ℤ)+1))
  rw [one_pow,one_mul,←P_pp hp] at h3
  rcases he' with h0|h0
  · have h4 : (e:ℤ) ≡ 0 [ZMOD 3] := by unfold Int.ModEq;omega
    have h5:=h2.trans ((h4.add (Int.ModEq.refl 1)).mul (h4.add (Int.ModEq.refl 2)))
    norm_num at h5
    have h6 : F (p^e) ≡ 1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    have h7 : S (p^e) ≡ 1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    have h8 : P (p^e) ≡ 1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    constructor <;> simp [Wcount19,Acount19,Bcount19,Ccount19,SupportSum19.pp _ hp he,hp1,h0,h6,h7,h8]
  · have h4 : (3:ℤ)∣(e:ℤ)+2:=by omega
    have h5:=h2.dvd_iff.mpr (dvd_mul_of_dvd_right h4 _)
    have h6 : (3:ℤ)∣F (p^e):=by omega
    have h7 : S (p^e) ≡ -1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    have h8 : P (p^e) ≡ -1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    constructor <;> simp [Wcount19,Acount19,Bcount19,Ccount19,SupportSum19.pp _ hp he,hp1,h0,h6,h7,h8]

theorem signs_minus19 {p e : ℕ} (hp : p.Prime) (he : 0<e)
    (hm : (p:ℤ) ≡ -1 [ZMOD 3]) (hs : ¬(3:ℤ)∣S (p^e)) :
    Signs19 (p^e) := by
  obtain ⟨_,ha,hb⟩:=minus19 hp hm hs
  have h3:=hb.mul (Int.ModEq.refl (n:=3) ((e:ℤ)+1))
  rw [one_mul,←P_pp hp e] at h3
  have h4:=(hm.sub (Int.ModEq.refl (n:=3) 1)).mul (Int.ModEq.refl (H (p^e)))
  rw [H_coeff hp,H] at h4
  norm_num at h4
  have hp2 : p%3=2:=by unfold Int.ModEq at hm;omega
  rcases (show e%3=0 ∨ e%3=1 ∨ e%3=2 by omega) with h0|h0|h0
  · have h6 : F (p^e) ≡ 1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    have h8 : P (p^e) ≡ 1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    constructor <;> simp [Wcount19,Acount19,Bcount19,Ccount19,SupportSum19.pp _ hp he,hp2,h0,h6,ha,h8]
  · have h6 : (3:ℤ)∣F (p^e):=by unfold Int.ModEq at *;omega
    have h8 : P (p^e) ≡ -1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    constructor <;> simp [Wcount19,Acount19,Bcount19,Ccount19,SupportSum19.pp _ hp he,hp2,h0,h6,ha,h8]
  · have h6 : F (p^e) ≡ -1 [ZMOD 3] := by unfold Int.ModEq at *;omega
    have h8 : (3:ℤ)∣P (p^e):=by unfold Int.ModEq at *;omega
    constructor <;> simp [Wcount19,Acount19,Bcount19,Ccount19,SupportSum19.pp _ hp he,hp2,h0,h6,ha,h8]

theorem signs19 {n : ℕ} (hn : 0<n) (hs : ¬(3:ℤ)∣S n) : Signs19 n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => constructor <;> simp [Wcount19,Acount19,Bcount19,Ccount19,SupportSum19,F,P,S]
  | prime_pow p e hp he =>
    by_cases hd : 3∣p
    · have heq : 3=p:=(Nat.prime_dvd_prime_iff_eq ep3 hp).mp hd
      subst p;exact signs_three19 he
    rcases unit19 hd with hu|hu
    · exact signs_plus19 hp he hu hs
    · exact signs_minus19 hp he hu hs
  | coprime x y hx hy hc ix iy =>
    rw [S_mul hc] at hs
    exact Signs19.mul (by omega) (by omega) hc
      (ix (by omega) (fun hd=>hs (dvd_mul_of_dvd_left hd _)))
      (iy (by omega) (fun hd=>hs (dvd_mul_of_dvd_right hd _)))

#print axioms signs_plus19
#print axioms signs_minus19
#print axioms signs19
end OeisA245212
