import A245212R12All
import A245212R13Verify

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- Double-square tail. All subtractions in the terminal equation
and the rectangle bounds are justified in SqPair. -/
def rootSq13 (A B C D E r : ℕ) := top10 B D E r / bot10 A B C r + 1

def cubic13 (r t : ℕ) := 3*r*t*(r+t)+mix10 t r
def quad13 (r t : ℕ) := 3*(r^2+t^2)+2*r*t+4*(r+t)+5

def directSq13 (A B C D E F j : ℕ) : Bool :=
  let r:=2*j+1;
  let t:=rootSq13 A B C D E r;
  bot10 A B C r*t*t != top10 B D E r*t+top10 C E F r || t≤r || !candidate9 r || !candidate9 t

def panelSq13 (A B C D E b d i n : ℕ) : Bool :=
  let l:=2*i+1;
  let u:=2*(i+n)+1;
  let T:=rootSq13 A B C D E l;
  let t:=max l (rootSq13 A B C D E u);
  T≤l || dual10 A b d (cubic13 l t) (quad13 l t) (cubic13 u T) (quad13 u T)

def walkSq13 (A B C D E F b d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,i,n => slice9 (directSq13 A B C D E F) i n
  | j+1,i,n =>
    if n≤32 then slice9 (directSq13 A B C D E F) i n else
    panelSq13 A B C D E b d i n ||
      (walkSq13 A B C D E F b d j i (n/2) && walkSq13 A B C D E F b d j (i+n/2) (n-n/2))

def uSq13 (x y : ℕ) := 36*x*y
def vSq13 (h x y : ℕ) := V10 h x * rf 1 y
def wSq13 (h x y : ℕ) := W10 h x * rs 1 y
def ASq13 (h x y : ℕ) := G10 h x*y-(9*vSq13 h x y+wSq13 h x y)
def BSq13 (h x y : ℕ) := 6*vSq13 h x y+wSq13 h x y
def CSq13 (h x y : ℕ) := 3*vSq13 h x y+wSq13 h x y
def DSq13 (h x y : ℕ) := 4*vSq13 h x y+wSq13 h x y
def ESq13 (h x y : ℕ) := 2*vSq13 h x y+wSq13 h x y
def FSq13 (h x y : ℕ) := vSq13 h x y+wSq13 h x y
def lowYSq13 (h x : ℕ) := max x ((9*V10 h x+W10 h x)/g10 h x)
def startYSq13 (h x : ℕ) := (lowYSq13 h x+1)/2
def countYSq13 (h x : ℕ) := (highY10 h x+1)/2-startYSq13 h x
def hiTSq13 (h x y : ℕ) := 2*(G10 h x*y)/ASq13 h x y+1
def loISq13 (h x y : ℕ) := firstT10 y (ASq13 h x y) (BSq13 h x y) (CSq13 h x y)
def sizeISq13 (h x y : ℕ) := (hiTSq13 h x y + 1)/2 - loISq13 h x y

def runPartSq13 (h x y j n depth : ℕ) : Bool :=
  let A:=ASq13 h x y;
  let B:=BSq13 h x y;
  let C:=CSq13 h x y;
  let m:=weight13 A B C (2*loISq13 h x y+1);
  walkSq13 A B C (DSq13 h x y) (ESq13 h x y) (FSq13 h x y) (m*B%A) (m*C%A) depth j n

def yTestSq13 (h x y : ℕ) : Bool :=
  let A:=ASq13 h x y;
  let i:=loISq13 h x y;
  let r:=2*i+1;
  let T:=rootSq13 A (BSq13 h x y) (CSq13 h x y) (DSq13 h x y) (ESq13 h x y) r;
  y%4 !=1 || !candidate9 y || A==0 || blocked11 A (vSq13 h x y) (wSq13 h x y) y ||
    hiTSq13 h x y<r || T≤r || 2*uSq13 x y*(hiTSq13 h x y)^2*T^2<period7 h ||
    runPartSq13 h x y i (sizeISq13 h x y) 45

def testYSq13 (h x i : ℕ) := yTestSq13 h x (2*i+1)
def lineSq13 (h x : ℕ) : Bool :=
  let u:=uSq13 x (highY10 h x);
  let u3:=u*(4*h*u+1)^2;
  g10 h x==0 || blocked11 (G10 h x) (V10 h x) (W10 h x) (lowYSq13 h x) ||
    4*u3*(2*h*u3+1)^2<2^h ||
    slice9 (testYSq13 h x) (startYSq13 h x) (countYSq13 h x)

def testXSq13 (h i : ℕ) : Bool :=
  let x:=4*i+5;
  !candidate9 x || lineSq13 h x
def layerSq13 (h : ℕ) := rAll (testXSq13 h) (xmax10 h)

def yBlockSq13 (h x k : ℕ) : Bool :=
  let i:=startYSq13 h x+64*k;
  let n:=min 64 (countYSq13 h x-64*k);
  let l:=2*i+1;
  let r:=l+126;
  let A:=ASq13 h x l;
  let u:=uSq13 x r;
  let z:=2*(G10 h x*r)/A+1;
  let u3:=u*z^2;
  (0<A && 4*u3*(2*h*u3+1)^2<2^h) || slice9 (testYSq13 h x) i n

def lineHighSq13 (h x : ℕ) : Bool :=
  let u:=uSq13 x (highY10 h x);
  let u3:=u*(4*h*u+1)^2;
  g10 h x==0 || blocked11 (G10 h x) (V10 h x) (W10 h x) (lowYSq13 h x) ||
    4*u3*(2*h*u3+1)^2<2^h || rAll (yBlockSq13 h x) ((countYSq13 h x+63)/64)

def testHighSq13 (h i : ℕ) : Bool :=
  let x:=4*i+5;
  !candidate9 x || lineHighSq13 h x

def highLayerSq13 (h : ℕ) := rAll (testHighSq13 h) (xmax10 h)
end OeisA245212
