import A245212Round8

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

def wheel9 : ℕ := 15982040643598444277320371265136974856402799594720686504760818091215333991414038871394426514903965899103553442859146701270930684879295849706045338879593833465052745734862675359470536861467492521046077102660572015
def candidate9 (x : ℕ) := if x≤509 then rGood x else (x.gcd wheel9 == 1)

def terminal9 (x y G V W M : ℕ) : Bool :=
  let t := y^2
  let u := 36*x^2*t
  let v := V*(3*t+(2*y+1))
  let w := W*(t+(y+1))
  let A := G*t-(4*v+w)
  let B := 2*v+w
  let C := v+w
  let l := max y (B/A+1)
  let R := (B*l+C)/(A*l-B)
  A==0 || R≤l || 2*u*(2*(G*t)/A+1)*R<M || sumReject8 A B C (multiplier8 A B C)

def block9 (h x G V W M j : ℕ) : Bool :=
  let lo := 2*(j*128)+1
  let hi := lo+254
  let u := 36*x^2*hi^2
  let t := lo^2
  let A := G*t-(4*(V*(3*t+(2*lo+1)))+W*(t+(lo+1)))
  let z := 2*(G*hi^2)/A+1
  let u3 := u*z
  (0<A && 4*u3*(2*h*u3+1)<2^h) ||
    rAll (fun i => let y := lo+2*i; !candidate9 y || terminal9 x y G V W M) 128

def line9 (h x : ℕ) : Bool :=
  let V := rAlpha h * rf 2 x
  let W := rBeta h * rs 2 x
  let G := rLeft h (36*x^2)
  let g := G-(12*V+W)
  let lower := max x ((8*V+W)/g)
  let upper := (20*V+3*W)/g+8
  let u := 36*x^2*upper^2
  let u3 := u*(4*h*u+1)
  let start := (lower+1)/256
  g==0 || upper≤lower || 4*u3*(2*h*u3+1)<2^h ||
    rAll (fun j => block9 h x G V W (period7 h) (start+j)) (upper/256+1-start)

def layer9 (h : ℕ) : Bool :=
  rAll (fun i => let x := 2*i+3; !candidate9 x || line9 h x) (rXCount h 4 36)
end OeisA245212
