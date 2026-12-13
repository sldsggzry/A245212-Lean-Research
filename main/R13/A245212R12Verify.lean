import A245212R11All

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- Reverse mixed order: the linear prime r is smaller, the last prime
t is squared. The term below is the only possible integer value of t. -/
def root12 (A B D E r : ℕ) := (D*r+E)/(A*r-B)+1

def direct12 (A B D E F j : ℕ) : Bool :=
  let r:=4*j+1;
  let t:=root12 A B D E r;
  (A*r-B)*t*t != (D*r+E)*t+(E*r+F) || t≤r || !candidate9 r || !candidate9 t

def panel12 (A B D E b d i n : ℕ) : Bool :=
  let l:=4*i+1;
  let u:=4*(i+n)+1;
  let T:=root12 A B D E l;
  let t:=max l (root12 A B D E u);
  T≤l || dual10 A b d (pos10 t l) (mix10 t l) (pos10 T u) (mix10 T u)

def walk12 (A B D E F b d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,i,n => slice9 (direct12 A B D E F) i n
  | j+1,i,n =>
    if n≤32 then slice9 (direct12 A B D E F) i n else
    panel12 A B D E b d i n ||
      (walk12 A B D E F b d j i (n/2) && walk12 A B D E F b d j (i+n/2) (n-n/2))

def loI12 (h x y : ℕ) := (max y (B10 h x y / A10 h x y)+3)/4
def sizeI12 (h x y : ℕ) := (hiT10 h x y+3)/4-loI12 h x y

def runPart12 (h x y j n depth : ℕ) : Bool :=
  let A:=A10 h x y;
  let B:=B10 h x y;
  let D:=D10 h x y;
  let m:=hint10 A B D;
  walk12 A B D (E10 h x y) (F10 h x y) (m*B%A) (m*D%A) depth j n

def yTest12 (h x y : ℕ) : Bool :=
  let A:=A10 h x y;
  let i:=loI12 h x y;
  let r:=4*i+1;
  let T:=root12 A (B10 h x y) (D10 h x y) (E10 h x y) r;
  !candidate9 y || A==0 || blocked11 A (v10 h x y) (w10 h x y) y ||
    hiT10 h x y<r || T≤r || 2*u10 x y*hiT10 h x y*T^2<period7 h ||
    runPart12 h x y i (sizeI12 h x y) 45

def testY12 (h x i : ℕ) := yTest12 h x (2*i+1)
def line12 (h x : ℕ) : Bool :=
  let u:=u10 x (highY10 h x);
  let u3:=u*(4*h*u+1);
  g10 h x==0 || blocked11 (G10 h x) (V10 h x) (W10 h x) (lowY10 h x) ||
    4*u3*(2*h*u3+1)^2<2^h ||
    slice9 (testY12 h x) (startY10 h x) (countY10 h x)

def testX12 (h i : ℕ) : Bool :=
  let x:=4*i+5;
  !candidate9 x || line12 h x
def layer12 (h : ℕ) := rAll (testX12 h) (xmax10 h)

def yBlock12 (h x k : ℕ) : Bool :=
  let i:=startY10 h x+64*k;
  let n:=min 64 (countY10 h x-64*k);
  let l:=2*i+1;
  let r:=l+126;
  let A:=A10 h x l;
  let u:=u10 x r;
  let z:=2*(G10 h x*r^2)/A+1;
  let u3:=u*z;
  (0<A && 4*u3*(2*h*u3+1)^2<2^h) || slice9 (testY12 h x) i n

def lineHigh12 (h x : ℕ) : Bool :=
  let u:=u10 x (highY10 h x);
  let u3:=u*(4*h*u+1);
  g10 h x==0 || blocked11 (G10 h x) (V10 h x) (W10 h x) (lowY10 h x) ||
    4*u3*(2*h*u3+1)^2<2^h || rAll (yBlock12 h x) ((countY10 h x+63)/64)

def testHigh12 (h i : ℕ) : Bool :=
  let x:=4*i+5;
  !candidate9 x || lineHigh12 h x

def highLayer12 (h : ℕ) := rAll (testHigh12 h) (xmax10 h)
end OeisA245212
