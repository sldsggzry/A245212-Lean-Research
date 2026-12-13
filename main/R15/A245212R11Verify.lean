import A245212R10All

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- If the common divisor is smaller than every remaining prime,
it already has to divide the leading prefix. -/
def blocked11 (a b c bound : ℕ) : Bool :=
  let d := Nat.gcd b c
  0<d && d≤bound && a%d !=0

def G11 (h x : ℕ) := rLeft h (36*x^2)
def V11 (h x : ℕ) := rAlpha h * rf 2 x
def W11 (h x : ℕ) := rBeta h * rs 2 x
def g11 (h x : ℕ) := G11 h x-(12*V11 h x+W11 h x)
def u11 (x y : ℕ) := 36*x^2*y
def v11 (h x y : ℕ) := V11 h x*rf 1 y
def w11 (h x y : ℕ) := W11 h x*rs 1 y
def A11 (h x y : ℕ) := G11 h x*y-(6*v11 h x y+w11 h x y)
def B11 (h x y : ℕ) := 3*v11 h x y+w11 h x y
def D11 (h x y : ℕ) := 4*v11 h x y+w11 h x y
def E11 (h x y : ℕ) := 2*v11 h x y+w11 h x y
def F11 (h x y : ℕ) := v11 h x y+w11 h x y

def hiT11 (h x y : ℕ) := 2*(G11 h x*y)/A11 h x y+1
def loI11 (h x y : ℕ) := firstT10 y (A11 h x y) (D11 h x y) (E11 h x y)
def sizeI11 (h x y : ℕ) := (hiT11 h x y+1)/2 - loI11 h x y

def run11 (h x y j n : ℕ) : Bool :=
  let A:=A11 h x y;
  let B:=B11 h x y;
  let D:=D11 h x y;
  let m:=hint10 A B D;
  walk10 A B D (E11 h x y) (F11 h x y) (m*B%A) (m*D%A) 45 j n

def yTest11 (h x y : ℕ) : Bool :=
  let A:=A11 h x y;
  let i:=loI11 h x y;
  let t:=2*i+1;
  let R:=last10 A (B11 h x y) (D11 h x y) (E11 h x y) (F11 h x y) t;
  y%4 !=1 || !candidate9 y || A==0 || blocked11 A (v11 h x y) (w11 h x y) y || hiT11 h x y<t || R≤t ||
    2*u11 x y*(hiT11 h x y)^2*R<period7 h || run11 h x y i (sizeI11 h x y)

def lowY11 (h x : ℕ) := max x ((6*V11 h x+W11 h x)/g11 h x)
def highY11 (h x : ℕ) := 3*G11 h x/g11 h x+1
def startY11 (h x : ℕ) := (lowY11 h x+1)/2
def countY11 (h x : ℕ) := (highY11 h x+1)/2-startY11 h x
def testY11 (h x i : ℕ) := yTest11 h x (2*i+1)

def line11 (h x : ℕ) : Bool :=
  let u:=u11 x (highY11 h x);
  let u3:=u*(4*h*u+1)^2;
  g11 h x==0 || blocked11 (G11 h x) (V11 h x) (W11 h x) (lowY11 h x) || 4*u3*(2*h*u3+1)<2^h ||
    slice9 (testY11 h x) (startY11 h x) (countY11 h x)

def testX11 (h i : ℕ) : Bool :=
  let x:=2*i+3;
  !candidate9 x || line11 h x
def xmax11 (h : ℕ) := rXCount h 4 36
def layer11 (h : ℕ) := rAll (testX11 h) (xmax11 h)

def runPart11 (h x y j n depth : ℕ) : Bool :=
  let A:=A11 h x y;
  let B:=B11 h x y;
  let D:=D11 h x y;
  let m:=hint10 A B D;
  walk10 A B D (E11 h x y) (F11 h x y) (m*B%A) (m*D%A) depth j n

def yBlock11 (h x k : ℕ) : Bool :=
  let i:=startY11 h x+64*k;
  let n:=min 64 (countY11 h x-64*k);
  let l:=2*i+1;
  let r:=l+126;
  let A:=A11 h x l;
  let u:=u11 x r;
  let z:=2*(G11 h x*r)/A+1;
  let u3:=u*z^2;
  (0<A && 4*u3*(2*h*u3+1)<2^h) || slice9 (testY11 h x) i n

def lineHigh11 (h x : ℕ) : Bool :=
  let u:=u11 x (highY11 h x);
  let u3:=u*(4*h*u+1)^2;
  g11 h x==0 || blocked11 (G11 h x) (V11 h x) (W11 h x) (lowY11 h x) || 4*u3*(2*h*u3+1)<2^h ||
    rAll (yBlock11 h x) ((countY11 h x+63)/64)

def testHigh11 (h i : ℕ) : Bool :=
  let x:=2*i+3;
  !candidate9 x || lineHigh11 h x

def highLayer11 (h : ℕ) := rAll (testHigh11 h) (xmax11 h)

end OeisA245212
