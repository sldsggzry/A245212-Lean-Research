import A245212R9All
import A245212R10Verify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


def runPart10 (h x y j n depth : ℕ) : Bool :=
  let A:=A10 h x y;
  let B:=B10 h x y;
  let D:=D10 h x y;
  let m:=hint10 A B D;
  walk10 A B D (E10 h x y) (F10 h x y) (m*B%A) (m*D%A) depth j n

def yBlock10 (h x k : ℕ) : Bool :=
  let i:=startY10 h x+64*k;
  let n:=min 64 (countY10 h x-64*k);
  let l:=2*i+1;
  let r:=l+126;
  let A:=A10 h x l;
  let u:=u10 x r;
  let z:=2*(G10 h x*r^2)/A+1;
  let u3:=u*z^2;
  (0<A && 4*u3*(2*h*u3+1)<2^h) || slice9 (testY10 h x) i n

def lineHigh10 (h x : ℕ) : Bool :=
  let u:=u10 x (highY10 h x);
  let u3:=u*(4*h*u+1)^2;
  g10 h x==0 || 4*u3*(2*h*u3+1)<2^h ||
    rAll (yBlock10 h x) ((countY10 h x+63)/64)

def testHigh10 (h i : ℕ) : Bool :=
  let x:=4*i+5;
  !candidate9 x || lineHigh10 h x

def highLayer10 (h : ℕ) := rAll (testHigh10 h) (xmax10 h)

end OeisA245212
