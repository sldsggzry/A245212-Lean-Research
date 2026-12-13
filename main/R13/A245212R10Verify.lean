import A245212R9All

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024


/-- An untrusted coefficient suggestion. None of the correctness
theorems need any hypothesis about its quality or its computation. -/
def reduce10 (A : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, v => v
  | i+1, a, b, u, v =>
    if b*b≤A then v else reduce10 A i b (a%b) v ((u+A-(a/b*v)%A)%A)

def hint10 (A B D : ℕ) : ℕ :=
  let g := A.gcd B;
  let m := suggest8 240 A B 0 1;
  let k := if m*B%A==g then m else A-m;
  reduce10 A 240 A (k*D%A) 0 k

def begin10 (A b l r : ℕ) := b*(if 2*b≤A then l else r)
def spread10 (A b l r : ℕ) := (min b (A-b))*(r-l)

def dual10 (A b d p q P Q : ℕ) : Bool :=
  let f := (begin10 A b p P + begin10 A d q Q)%A;
  0<f && f+spread10 A b p P + spread10 A d q Q<A

def top10 (B E F t : ℕ) := B*t^2+E*t+F
def bot10 (A D E t : ℕ) := A*t^2-(D*t+E)
def last10 (A B D E F t : ℕ) := top10 B E F t / bot10 A D E t
def pos10 (t r : ℕ) := t^2+2*t+2*r+3
def mix10 (t r : ℕ) := t*r-(t+r+2)

def direct10 (A B D E F j : ℕ) : Bool :=
  let t:=2*j+1;
  let a:=bot10 A D E t;
  let c:=top10 B E F t;
  c%a != 0 || c/a≤t || !candidate9 t || !candidate9 (c/a)

def panel10 (A B D E F b d i n : ℕ) : Bool :=
  let l:=2*i+1;
  let u:=2*(i+n)+1;
  let R:=last10 A B D E F l;
  let r:=max l (last10 A B D E F u);
  R≤l || dual10 A b d (pos10 l r) (mix10 l r) (pos10 u R) (mix10 u R)

def walk10 (A B D E F b d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,i,n => slice9 (direct10 A B D E F) i n
  | j+1,i,n =>
    if n≤32 then slice9 (direct10 A B D E F) i n else
    panel10 A B D E F b d i n ||
      (walk10 A B D E F b d j i (n/2) && walk10 A B D E F b d j (i+n/2) (n-n/2))

def G10 (h x : ℕ) := rLeft h (36*x)
def V10 (h x : ℕ) := rAlpha h * rf 1 x
def W10 (h x : ℕ) := rBeta h * rs 1 x
def g10 (h x : ℕ) := G10 h x-(18*V10 h x+W10 h x)
def u10 (x y : ℕ) := 36*x*y^2
def v10 (h x y : ℕ) := V10 h x*rf 2 y
def w10 (h x y : ℕ) := W10 h x*rs 2 y
def A10 (h x y : ℕ) := G10 h x*y^2-(6*v10 h x y+w10 h x y)
def B10 (h x y : ℕ) := 3*v10 h x y+w10 h x y
def D10 (h x y : ℕ) := 4*v10 h x y+w10 h x y
def E10 (h x y : ℕ) := 2*v10 h x y+w10 h x y
def F10 (h x y : ℕ) := v10 h x y+w10 h x y

def firstT10 (y A D E : ℕ) : ℕ :=
  let z:=max (y+1) (D/A+1);
  let j:=z/2;
  if bot10 A D E (2*j+1)==0 then j+1 else j

def hiT10 (h x y : ℕ) := 2*(G10 h x*y^2)/A10 h x y+1
def loI10 (h x y : ℕ) := firstT10 y (A10 h x y) (D10 h x y) (E10 h x y)
def sizeI10 (h x y : ℕ) := (hiT10 h x y+1)/2 - loI10 h x y

def run10 (h x y j n : ℕ) : Bool :=
  let A:=A10 h x y;
  let B:=B10 h x y;
  let D:=D10 h x y;
  let m:=hint10 A B D;
  walk10 A B D (E10 h x y) (F10 h x y) (m*B%A) (m*D%A) 45 j n

def yTest10 (h x y : ℕ) : Bool :=
  let A:=A10 h x y;
  let i:=loI10 h x y;
  let t:=2*i+1;
  let R:=last10 A (B10 h x y) (D10 h x y) (E10 h x y) (F10 h x y) t;
  !candidate9 y || A==0 || hiT10 h x y<t || R≤t ||
    2*u10 x y*(hiT10 h x y)^2*R<period7 h || run10 h x y i (sizeI10 h x y)

def lowY10 (h x : ℕ) := max x ((12*V10 h x+W10 h x)/g10 h x)
def highY10 (h x : ℕ) := 3*G10 h x/g10 h x+1
def startY10 (h x : ℕ) := (lowY10 h x+1)/2
def countY10 (h x : ℕ) := (highY10 h x+1)/2-startY10 h x
def testY10 (h x i : ℕ) := yTest10 h x (2*i+1)

def line10 (h x : ℕ) : Bool :=
  let u:=u10 x (highY10 h x);
  let u3:=u*(4*h*u+1)^2;
  g10 h x==0 || 4*u3*(2*h*u3+1)<2^h ||
    slice9 (testY10 h x) (startY10 h x) (countY10 h x)

def testX10 (h i : ℕ) : Bool :=
  let x:=4*i+5;
  !candidate9 x || line10 h x
def xmax10 (h : ℕ) := rXCount h 4 36 / 2
def layer10 (h : ℕ) := rAll (testX10 h) (xmax10 h)
end OeisA245212
