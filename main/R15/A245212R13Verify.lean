import A245212R12All

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

/-- A weighted variant of the previous Euclidean suggestion. Its
accuracy is immaterial: only the checked modular intervals are used. -/
def tilt13 (A W : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, v => v
  | i+1, a, b, u, v =>
    if b*b*W≤A then v else tilt13 A W i b (a%b) v ((u+A-(a/b*v)%A)%A)

def weight13 (A B D W : ℕ) : ℕ :=
  let g := A.gcd D;
  let m := suggest8 240 A D 0 1;
  let k := if m*D%A==g then m else A-m;
  tilt13 A W 240 A (k*B%A) 0 k

def pick13 (h A B D : ℕ) : ℕ :=
  if h≥80 && B>A*10000000 then weight13 A B D (min 512 (B/(A*30000000)+1)) else hint10 A B D

def loI13 (h x y : ℕ) := (max y (B11 h x y / A11 h x y)+3)/4
def sizeI13 (h x y : ℕ) := (hiT11 h x y+3)/4-loI13 h x y

def runPart13 (h x y j n depth : ℕ) : Bool :=
  let A:=A11 h x y;
  let B:=B11 h x y;
  let D:=D11 h x y;
  let m:=pick13 h A B D;
  walk12 A B D (E11 h x y) (F11 h x y) (m*B%A) (m*D%A) depth j n

def yTest13 (h x y : ℕ) : Bool :=
  let A:=A11 h x y;
  let i:=loI13 h x y;
  let r:=4*i+1;
  let T:=root12 A (B11 h x y) (D11 h x y) (E11 h x y) r;
  y%4 !=1 || !candidate9 y || A==0 || blocked11 A (v11 h x y) (w11 h x y) y ||
    hiT11 h x y<r || T≤r || 2*u11 x y*hiT11 h x y*T^2<period7 h ||
    runPart13 h x y i (sizeI13 h x y) 45

def testY13 (h x i : ℕ) := yTest13 h x (2*i+1)
def line13 (h x : ℕ) : Bool :=
  let u:=u11 x (highY11 h x);
  let u3:=u*(4*h*u+1);
  g11 h x==0 || blocked11 (G11 h x) (V11 h x) (W11 h x) (lowY11 h x) ||
    4*u3*(2*h*u3+1)^2<2^h ||
    slice9 (testY13 h x) (startY11 h x) (countY11 h x)

def testX13 (h i : ℕ) : Bool :=
  let x:=2*i+3;
  !candidate9 x || line13 h x
def layer13 (h : ℕ) := rAll (testX13 h) (xmax11 h)

def yBlock13 (h x k : ℕ) : Bool :=
  let i:=startY11 h x+64*k;
  let n:=min 64 (countY11 h x-64*k);
  let l:=2*i+1;
  let r:=l+126;
  let A:=A11 h x l;
  let u:=u11 x r;
  let z:=2*(G11 h x*r)/A+1;
  let u3:=u*z;
  (0<A && 4*u3*(2*h*u3+1)^2<2^h) || slice9 (testY13 h x) i n

def lineHigh13 (h x : ℕ) : Bool :=
  let u:=u11 x (highY11 h x);
  let u3:=u*(4*h*u+1);
  g11 h x==0 || blocked11 (G11 h x) (V11 h x) (W11 h x) (lowY11 h x) ||
    4*u3*(2*h*u3+1)^2<2^h || rAll (yBlock13 h x) ((countY11 h x+63)/64)

def testHigh13 (h i : ℕ) : Bool :=
  let x:=2*i+3;
  !candidate9 x || lineHigh13 h x

def highLayer13 (h : ℕ) := rAll (testHigh13 h) (xmax11 h)
end OeisA245212
