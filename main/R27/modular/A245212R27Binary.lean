import A245212Quartet26
import A245212R27Blocks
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


variable {p h t k l e:ℕ}

theorem Duo27.smallS (b:Duo27 p h t k l e) :
    S (l^e)≤2*(l:ℤ)^e := by
  have h3:(2:ℤ)≤l:=by have:=b.lp;omega
  apply le_of_mul_le_mul_left _ (show 0<(l:ℤ)-1 by omega)
  linarith only [b.regular.2.1,mul_le_mul_of_nonneg_right h3
    (show 0≤(l:ℤ)^e by positivity)]

theorem Duo27.binary (b:Duo27 p h t k l e) :
    2^(k+1)≤72*(k+1)^2*(e+1)^3*(l^e)^4 := by
  have hX:0<X26 k:=by unfold X26;positivity
  have hn:0<(l:ℤ)^e:=by exact_mod_cast b.pos
  have hs:=s5_pos b.pos
  have hf:=f5_pos b.pos
  have h0:=b.v.use26 (R:=X26 k) (A:=((k:ℤ)+1)*((e:ℤ)+1)*l^e)
    (s:=S (l^e)) (f:=k*F (l^e)) (u:=F (l^e)) (v:=S (l^e)) (M:=1)
    hX (by positivity) hs hf hs.le (fs5 b.pos) (by decide)
    (by rw [b.split.1];ring) (by rw [b.split.2.1,A26];ring) (by rw [b.split.2.2];ring)
  have h1:=mul_le_mul_of_nonneg_left b.smallS
    (show 0≤18*(((k:ℤ)+1)*((e:ℤ)+1)*l^e)^2 by positivity)
  have h2:=mul_le_mul h1 (double_F21 b.pr e) hf.le (by positivity)
  have h3:X26 k≤72*((k:ℤ)+1)^2*((e:ℤ)+1)^3*((l:ℤ)^e)^4:=
    (h0.trans h2).trans_eq (by ring)
  unfold X26 at h3
  exact_mod_cast h3

theorem Duo27.aBound (b:Duo27 p h t k l e) :
    0<A26 k ∧ ((l:ℤ)-1)*(X26 k-1)≤A26 k ∧ A26 k≤((k:ℤ)+1)*X26 k := by
  have hx:1≤X26 k:=one_le_pow₀ (by decide)
  have h1:(l:ℤ)-1≤k:=by have:=b.start;omega
  unfold A26
  refine ⟨by positivity,?_,by linarith only [hx]⟩
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0≤X26 k-1 by omega),Int.natCast_nonneg k]

theorem Duo27.oddOnly (b:Duo27 p h t k l e) :
    l^e≤18*(k+1)^3*(e+1)^2*l^6*(2^(k+1))^4 := by
  have hx:1<X26 k:=one_lt_pow₀ (by decide) (Nat.succ_pos k).ne'
  have hn:0<(l:ℤ)^e:=by exact_mod_cast b.pos
  have hl:0<(l:ℤ)-1:=by have:=b.lp;omega
  have hq:=Int.natCast_pos.mpr b.pr.pos
  have h0:=b.v.use26 (R:=(l:ℤ)^e) (A:=((l:ℤ)-1)^2*((k:ℤ)+1)*((e:ℤ)+1)*X26 k)
    (s:=((l:ℤ)-1)*l*(X26 k-1)) (f:=A26 k*I26 l e) (u:=A26 k)
    (v:=((l:ℤ)-1)*(X26 k-1)) (M:=((l:ℤ)-1)^2)
    hn (by positivity) (by positivity) b.aBound.1 (by positivity) b.aBound.2.1 (by positivity)
    (by rw [b.split.1];ring)
    (by rw [b.split.2.1,mul_left_comm,b.regular.1];ring)
    (by
      rw [b.split.2.2]
      linarith only [congrArg (fun z:ℤ=>((l:ℤ)-1)*(X26 k-1)*z) b.regular.2.1])
  have h1:((l:ℤ)-1)≤l:=by omega
  have h2:0<X26 k-1:=by omega
  have h3:0<X26 k:=by omega
  have h4:=b.aBound.2.2
  have h5:X26 k-1≤X26 k:=by omega
  have h6:(l:ℤ)^e≤18*((k:ℤ)+1)^3*((e:ℤ)+1)^2*l^6*X26 k^4:=by
    apply h0.trans
    calc
      _ ≤ 18*((l:ℤ)^2*((k:ℤ)+1)*((e:ℤ)+1)*X26 k)^2*
            ((l:ℤ)*l*X26 k)*(((k:ℤ)+1)*X26 k) := by
          have:=b.aBound.1
          gcongr
      _ = _ := by ring
  unfold X26 at h6
  exact_mod_cast h6

#print axioms Duo27.smallS
#print axioms Duo27.binary
#print axioms Duo27.aBound
#print axioms Duo27.oddOnly
end OeisA245212
