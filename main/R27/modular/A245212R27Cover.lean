import A245212Quartet26
import A245212R27Ranges
import A245212R27Row
import A245212R27Slices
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


theorem cover27 {i j n:ℕ} (hc:area27 i n=true) (hl:i≤j) (hu:j< i+n) :
    plane27 (2*j+3)=true := by
  have hh:plane27 (2*(i+(j-i))+3)=true:=
    band26_sound (f:=fun u=>plane27 (2*(i+u)+3)) hc (by omega:j-i<n)
  rwa [Nat.add_sub_of_le hl] at hh

theorem slab27_all {j:ℕ} (hj:j<303) : plane27 (2*j+3)=true := by
  by_cases hj0:j<8
  · exact cover27 slab27_0 (by omega) hj0
  by_cases hj8:j<16
  · exact cover27 slab27_8 (by omega) hj8
  by_cases hj16:j<24
  · exact cover27 slab27_16 (by omega) hj16
  by_cases hj24:j<32
  · exact cover27 slab27_24 (by omega) hj24
  by_cases hj32:j<36
  · exact cover27 slab27_32 (by omega) hj32
  by_cases hj36:j<40
  · exact cover27 slab27_36 (by omega) hj36
  by_cases hj40:j<44
  · exact cover27 slab27_40 (by omega) hj40
  by_cases hj44:j<48
  · exact cover27 slab27_44 (by omega) hj44
  by_cases hj48:j<52
  · exact cover27 slab27_48 (by omega) hj48
  by_cases hj52:j<56
  · exact cover27 slab27_52 (by omega) hj52
  by_cases hj56:j<60
  · exact cover27 slab27_56 (by omega) hj56
  by_cases hj60:j<64
  · exact cover27 slab27_60 (by omega) hj60
  by_cases hj64:j<84
  · exact cover27 slab27_64 (by omega) hj64
  by_cases hj84:j<104
  · exact cover27 slab27_84 (by omega) hj84
  by_cases hj104:j<124
  · exact cover27 slab27_104 (by omega) hj104
  by_cases hj124:j<144
  · exact cover27 slab27_124 (by omega) hj124
  by_cases hj144:j<164
  · exact cover27 slab27_144 (by omega) hj144
  by_cases hj164:j<184
  · exact cover27 slab27_164 (by omega) hj164
  by_cases hj184:j<204
  · exact cover27 slab27_184 (by omega) hj184
  by_cases hj204:j<224
  · exact cover27 slab27_204 (by omega) hj204
  by_cases hj224:j<244
  · exact cover27 slab27_224 (by omega) hj224
  by_cases hj244:j<264
  · exact cover27 slab27_244 (by omega) hj244
  by_cases hj264:j<284
  · exact cover27 slab27_264 (by omega) hj264
  exact cover27 slab27_284 (by omega) hj

theorem complete27 {p h t k l e:ℕ} (b:Duo27 p h t k l e) :
    tri27 l e (k+1-l)=true := by
  have he:=b.he
  have hl:=b.lp
  have ho:=Nat.odd_iff.mp b.odd
  have h0:=b.start
  have h1:l<608 ∧ e≤limit27 l ∧ base26 l≤k+1-l:=by
    by_cases hz:k+1=l
    · obtain ⟨hl',he'⟩:=b.edge hz
      have hsmall:Nat.ble l 6=true:=Nat.ble_eq.mpr (by omega)
      simp only [base26,limit27,hsmall,if_true];omega
    have hz':l<k+1:=by omega
    have hw:e≤l:=(Nat.le_mul_of_pos_left e (show 0<k+1-l by omega)).trans b.spread
    by_cases h6:l≤6
    · simp only [base26,limit27,Nat.ble_eq.mpr h6,if_true];omega
    have hb:Nat.ble l 6=false:=by
      cases hm:Nat.ble l 6 with
      | false => rfl
      | true => exact (h6 (Nat.le_of_ble_eq_true hm)).elim
    simp only [base26,limit27,hb,Bool.false_eq_true,if_false]
    by_cases ht:128≤l
    · have hh:=b.bound hz' ht
      rw [if_pos (Nat.ble_eq.mpr ht)];omega
    rw [if_neg (fun h=>ht (Nat.le_of_ble_eq_true h))];omega
  have hh:plane27 l=true:=by
    have hh:=slab27_all (j:=l/2-1) (by omega)
    rwa [show 2*(l/2-1)+3=l by omega] at hh
  unfold plane27 at hh
  have h2:=band26_sound hh (show e-1<limit27 l by omega)
  rw [show e-1+1=e by omega,line27,Nat.ble_eq.mpr b.filter] at h2
  change band26 (fun u=>tri27 l e (base26 l+u)) (l/e+1-base26 l)=true at h2
  have h3:k+1-l≤l/e:=(Nat.le_div_iff_mul_le (by omega)).mpr b.spread
  have h4:=band26_sound h2 (show k+1-l-base26 l<l/e+1-base26 l by omega)
  rwa [Nat.add_sub_of_le h1.2.2] at h4

#print axioms cover27
#print axioms slab27_all
#print axioms complete27
end OeisA245212
