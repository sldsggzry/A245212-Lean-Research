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


def fn28 (p i:ℕ) := (p^(i+1)*((p-1)*(i+1)-1)+1)/(p-1)^2
def sn28 (p i:ℕ) := (p^(i+1)-1)/(p-1)
def pn28 (p i:ℕ) := p^i*(i+1)

def same28 (p l r i j:ℕ) : Bool :=
  Nat.beq (fn28 p i*(fn28 l j*fn28 r j)+sn28 p i*(sn28 l j*sn28 r j))
    (2*pn28 p i*(pn28 l j*pn28 r j))

def rem28 (p l r i j d:ℕ) : Bool :=
  Nat.beq (Nat.mod (fn28 p i*fn28 l j) (r^d)) (Nat.mod ((r-1)*sn28 p i*sn28 l j) (r^d))

def leaf28 (p l r i j:ℕ) : Bool :=
  (rem28 p l r i j (j+1)).not && ((rem28 p l r i j j).not || (same28 p l r i j).not)

def top28 (p l r i:ℕ) := fn28 p i*l*r
def sub28 (p l r i:ℕ) := 2*pn28 p i*((l-1)*(r-1))

def second28 (p l r i:ℕ) : ℕ :=
  let t:=top28 p l r i
  let s:=sub28 p l r i
  if Nat.ble t s then 4*p^i*((l-1)*(r-1))/(s-t)
  else t*((l-1)+(r-1))/((t-s)*((l-1)*(r-1)))

def line28 (p l r i:ℕ) : Bool :=
  (Nat.beq (top28 p l r i) (sub28 p l r i)).not &&
    band26 (fun a=>leaf28 p l r i (i+a)) (second28 p l r i+1-i)

def mass28 (p l r:ℕ) := (p-1)*((l-1)*(r-1))

def first28 (p l r:ℕ) :=
  p*l*r*((l-1)*(r-1)+(p-1)*((l-1)+(r-1)))/((p*l*r-2*mass28 p l r)*mass28 p l r)

def visit28 (p l r:ℕ) : Bool :=
  Nat.beq p l || Nat.beq p r || Nat.beq l r || Nat.ble (p*l*r) (2*mass28 p l r) ||
  band26 (fun a=>line28 p l r (a+1)) (first28 p l r)

def codeAt28 : ℕ→ℕ
  | 0 => 3
  | 1 => 5
  | 2 => 7
  | 3 => 11
  | _ => 13

def grid28 := band26 (fun i=>band26 (fun j=>band26 (fun k=>
  visit28 (codeAt28 i) (codeAt28 j) (codeAt28 k)) 5) 5) 5

end OeisA245212
