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


def pass27 (G C y δ t:ℕ) : Bool :=
  Nat.ble t 1 || (Nat.beq (Nat.mod (y*C-t*G) (t*y*δ)) 0).not

def test27 (G C U y:ℕ) : Bool :=
  let δ:=y*U-G
  let g:=y/(Nat.gcd y G)
  let limit:=y*C/(G+y*δ)
  band26 (fun i=>pass27 G C y δ (g*(i+1))) (limit/g)

def row27 (G C T:ℕ) : Bool :=
  let U:=T-G
  let i:=G/U
  let j:=(2*G+C)/(2*U)
  Nat.beq U 0 || Nat.ble C (2*U) || band26 (fun a=>test27 G C U (i+1+a)) (j-i)

def tri27 (l e s:ℕ) : Bool :=
  let k:=l+s-1
  row27 (numF26 l e k) (numS26 l e k) (numT26 l e k)

def limit27 (l:ℕ) := if Nat.ble l 6 then 31 else if Nat.ble 128 l then 15 else l

def line27 (l e:ℕ) :=
  (Nat.ble (2^l) (288*l^2*(e+1)^3*(l^e)^4)).not ||
  band26 (fun u=>tri27 l e (base26 l+u)) (l/e+1-base26 l)

def plane27 (l:ℕ) : Bool := band26 (fun j=>line27 l (j+1)) (limit27 l)

def area27 (i n:ℕ) := band26 (fun j=>plane27 (2*(i+j)+3)) n

end OeisA245212
