import A245212Quartet26
import A245212R28Support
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


variable {p l r i j k:ℕ}

def Top28 (p l r i:ℕ) := F (p^i)*l*r
def Sub28 (p l r i:ℕ) := 2*P (p^i)*(b22 l*b22 r)

theorem Trio28.first (v:Trio28 p l r i j k) :
    ((i:ℤ)+1)*((p:ℤ)*l*r-2*b22 p*(b22 l*b22 r))*(b22 p*(b22 l*b22 r))≤
    (p:ℤ)*l*r*(b22 l*b22 r+b22 p*(b22 l+b22 r)) := by
  have hp:=local28 v.hp (le_refl (i+1))
  have hl:=local28 v.hl (by have:=v.ij;omega:i+1≤j+1)
  have hr:=local28 v.hr (by have:=v.ij;have:=v.jk;omega:i+1≤k+1)
  have hw:=(hp.join (hl.join hr (by positivity)) (by positivity)).gap
  push_cast at hw
  have hs:=mul_pos (s5_pos (Nat.pow_pos v.hp.pos (n:=i)))
    (mul_pos (s5_pos (Nat.pow_pos v.hl.pos (n:=j))) (s5_pos (Nat.pow_pos v.hr.pos (n:=k))))
  have he:F (p^i)*(F (l^j)*F (r^k))≤2*P (p^i)*(P (l^j)*P (r^k)):=by
    linarith only [v.full,hs]
  have hd:=mul_pos (diff28 v.hp) (mul_pos (diff28 v.hl) (diff28 v.hr))
  have he':=mul_le_mul_of_nonneg_left he
    (show 0≤((i:ℤ)+1)*(b22 p*(b22 l*b22 r))^2 by positivity)
  apply le_of_mul_le_mul_right _ (mul_pos (P_pp_pos v.hp i)
    (mul_pos (P_pp_pos v.hl j) (P_pp_pos v.hr k)))
  linarith only [hw,he']

theorem Trio28.second (v:Trio28 p l r i j k) :
    ((j:ℤ)+1)*(Top28 p l r i-Sub28 p l r i)*(b22 l*b22 r)≤
    Top28 p l r i*(b22 l+b22 r) := by
  have hl:=local28 v.hl (le_refl (j+1))
  have hr:=local28 v.hr (by have:=v.jk;omega:j+1≤k+1)
  have hw:=(hl.join hr (by positivity)).gap
  push_cast at hw
  have hw':=mul_le_mul_of_nonneg_left hw (f5_pos (Nat.pow_pos v.hp.pos (n:=i))).le
  have hs:=mul_pos (s5_pos (Nat.pow_pos v.hp.pos (n:=i)))
    (mul_pos (s5_pos (Nat.pow_pos v.hl.pos (n:=j))) (s5_pos (Nat.pow_pos v.hr.pos (n:=k))))
  have he:F (p^i)*(F (l^j)*F (r^k))≤2*P (p^i)*(P (l^j)*P (r^k)):=by
    linarith only [v.full,hs]
  have he':=mul_le_mul_of_nonneg_left he
    (show 0≤((j:ℤ)+1)*(b22 l*b22 r)^2 by positivity)
  apply le_of_mul_le_mul_right _ (mul_pos (P_pp_pos v.hl j) (P_pp_pos v.hr k))
  unfold Top28 Sub28
  linarith only [hw',he']

theorem Trio28.other (v:Trio28 p l r i j k) (h:Top28 p l r i≤Sub28 p l r i) :
    ((j:ℤ)+1)*(Sub28 p l r i-Top28 p l r i)≤
    4*(p:ℤ)^i*(b22 l*b22 r) := by
  have hd:=mul_pos (diff28 v.hl) (diff28 v.hr)
  have hw:=((local28 v.hl (m:=0) (e:=j) (by omega)).join
    (local28 v.hr (m:=0) (e:=k) (by omega)) (by positivity)).le
  have hx:=mul_le_mul_of_nonneg_left hw (f5_pos (Nat.pow_pos v.hp.pos (n:=i))).le
  have h1:=mul_le_mul_of_nonneg_left v.band.2.le hd.le
  have h2:=congrArg (fun z:ℤ=>b22 l*b22 r*z) v.full
  have h3:(Sub28 p l r i-Top28 p l r i)*(P (l^j)*P (r^k))≤
      4*(p:ℤ)^i*((l:ℤ)^j*(r:ℤ)^k)*(b22 l*b22 r):=by
    unfold Sub28 Top28
    linarith only [hx,h1,h2]
  have h4:((j:ℤ)+1)*((l:ℤ)^j*(r:ℤ)^k)≤P (l^j)*P (r^k):=by
    rw [P_pp v.hl,P_pp v.hr]
    linarith only [show 0≤((j:ℤ)+1)*(l:ℤ)^j*(r:ℤ)^k*k by positivity]
  have hl:=v.hl.pos;have hr:=v.hr.pos
  apply le_of_mul_le_mul_right _ (show 0<(l:ℤ)^j*(r:ℤ)^k by positivity)
  linarith only [h3,mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr h)]

#print axioms Trio28.first
#print axioms Trio28.second
#print axioms Trio28.other
end OeisA245212
