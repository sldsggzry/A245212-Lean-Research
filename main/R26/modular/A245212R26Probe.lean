import A245212Tips25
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


def band26 (f:ℕ→Bool) : ℕ→Bool
  | 0 => true
  | n+1 => (f n) && band26 f n

def test26 (G C U y:ℕ) : Bool :=
  (Nat.beq (Nat.mod (2*G) y) 0).not ||
  (Nat.beq (Nat.mod (y*C-2*G) (2*y*(y*U-G))) 0).not

def row26 (G C T:ℕ) : Bool :=
  let U:=T-G
  let i:=G/U
  let j:=(2*G+C)/(2*U)
  Nat.beq U 0 || Nat.ble C (2*U) || band26 (fun a=>test26 G C U (i+1+a)) (j-i)

def numF26 (l e k:ℕ) : ℕ :=
  (k*2^(k+1)+1)*(l*((l-1)*(e+1)-1)*l^e+1)
def numS26 (l e k:ℕ) : ℕ :=
  (2^(k+1)-1)*(l-1)*(l*l^e-1)
def numT26 (l e k:ℕ) : ℕ :=
  (l-1)^2*(k+1)*(e+1)*2^(k+1)*l^e

def tri26 (l e s:ℕ) : Bool :=
  let k:=l+s-1
  row26 (numF26 l e k) (numS26 l e k) (numT26 l e k)

def base26 (l:ℕ) := if Nat.ble l 6 then 0 else 1
def limit26 (l:ℕ) := if Nat.ble l 6 then 15 else if Nat.ble 128 l then 7 else l/2
def plane26 (l:ℕ) : Bool :=
  band26 (fun j=>
    let e:=2*(j+1)
    band26 (fun u=>tri26 l e (base26 l+u)) (l/e+1-base26 l)) (limit26 l)

def area26 (i n:ℕ) := band26 (fun j=>plane26 (2*(i+j)+3)) n

end OeisA245212
