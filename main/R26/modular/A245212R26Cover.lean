import A245212Tips25
import A245212R26Ranges
import A245212R26Row
import A245212R26Slices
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


theorem slab26_all {j:ℕ} (hj:j<279) : plane26 (2*j+3)=true := by
  by_cases hj0:j<20
  · exact cover26 slab26_0 (by omega) hj0
  by_cases hj20:j<40
  · exact cover26 slab26_20 (by omega) hj20
  by_cases hj40:j<60
  · exact cover26 slab26_40 (by omega) hj40
  by_cases hj60:j<80
  · exact cover26 slab26_60 (by omega) hj60
  by_cases hj80:j<100
  · exact cover26 slab26_80 (by omega) hj80
  by_cases hj100:j<120
  · exact cover26 slab26_100 (by omega) hj100
  by_cases hj120:j<140
  · exact cover26 slab26_120 (by omega) hj120
  by_cases hj140:j<160
  · exact cover26 slab26_140 (by omega) hj140
  by_cases hj160:j<180
  · exact cover26 slab26_160 (by omega) hj160
  by_cases hj180:j<200
  · exact cover26 slab26_180 (by omega) hj180
  by_cases hj200:j<220
  · exact cover26 slab26_200 (by omega) hj200
  by_cases hj220:j<240
  · exact cover26 slab26_220 (by omega) hj220
  by_cases hj240:j<260
  · exact cover26 slab26_240 (by omega) hj240
  exact cover26 slab26_260 (by omega) hj

theorem complete26 {p h k l e:ℕ} (b:Bi26 p h k l e) :
    tri26 l e (k+1-l)=true := by
  obtain ⟨a,ha⟩:=b.even
  have he:=b.he
  have hl:=b.lp
  have ho:=Nat.odd_iff.mp b.odd
  have h0:=b.start
  have h1:l<560 ∧ a≤limit26 l ∧ base26 l≤k+1-l:=by
    by_cases hz:k+1=l
    · obtain ⟨hl',he'⟩:=b.edge hz
      have hsmall:Nat.ble l 6=true:=Nat.ble_eq.mpr (by omega)
      simp only [base26,limit26,hsmall,if_true];omega
    have hz':l<k+1:=by omega
    have hw:=b.mid hz'
    by_cases h6:l≤6
    · simp only [base26,limit26,Nat.ble_eq.mpr h6,if_true];omega
    have hb:Nat.ble l 6=false:=by
      cases hm:Nat.ble l 6 with
      | false => rfl
      | true => exact (h6 (Nat.le_of_ble_eq_true hm)).elim
    simp only [base26,limit26,hb,Bool.false_eq_true,if_false]
    by_cases ht:128≤l
    · have hh:=b.bound hz' ht
      rw [if_pos (Nat.ble_eq.mpr ht)];omega
    rw [if_neg (fun h=>ht (Nat.le_of_ble_eq_true h))];omega
  have hh:plane26 l=true:=by
    have hh:=slab26_all (j:=l/2-1) (by omega)
    rwa [show 2*(l/2-1)+3=l by omega] at hh
  unfold plane26 at hh
  have h2:=band26_sound hh (show a-1<limit26 l by omega)
  rw [show 2*(a-1+1)=e by omega] at h2
  have h3:k+1-l≤l/e:=(Nat.le_div_iff_mul_le (by omega)).mpr b.spread
  have h4:=band26_sound h2 (show k+1-l-base26 l<l/e+1-base26 l by omega)
  rwa [Nat.add_sub_of_le h1.2.2] at h4

#print axioms slab26_all
#print axioms complete26
end OeisA245212
