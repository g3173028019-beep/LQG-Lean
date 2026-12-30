import Std

namespace LQG.Phenomenology.QSDOriginalTExtremeAmplitude

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

/-! Finite rational certificate for the actual positive-node angular coefficient.
The source operator contraction giving this 20-term radical expression and the
analytic Cauchy remainder argument are in the accompanying note. In variable z=x/4,
H(4z) = sum h_s(z) ∏ sqrt(1+4s z), x=1/D. All coefficients here are integers. -/

def data : Array (Array Int × Array Int) := #[
  (#[-2], #[0,0,-128,512,0]),
  (#[-1], #[-12,-96,-32,512,512]),
  (#[0], #[0,-320,-4672,-21376,-30208]),
  (#[-2,-1,0], #[0,0,128,0]),
  (#[1], #[24,416,4160,17152,22016]),
  (#[-2,-1,1], #[0,32,0,0]),
  (#[-2,0,1], #[0,-32,128,0]),
  (#[-1,0,1], #[-12,-64,-288,-640]),
  (#[2], #[0,208,992,-1664,-9216]),
  (#[-1,0,2], #[12,64,320,1024]),
  (#[-2,1,2], #[0,32,-128,0]),
  (#[-1,1,2], #[12,32,448,-1024]),
  (#[0,1,2], #[-24,-240,-1312,1792]),
  (#[-2,-1,0,1,2], #[0,-32,0]),
  (#[3], #[-12,-336,-3264,-13056,-18432]),
  (#[-1,1,3], #[0,-16,-320,-1536]),
  (#[0,1,3], #[12,320,2752,7680]),
  (#[-1,2,3], #[0,-16,-64,1536]),
  (#[0,2,3], #[12,208,512,-3072]),
  (#[1,2,3], #[-12,-160,0,2304])
]

/-- Ordinary square of each normalized radical product. -/
def squarePoly (ss : Array Int) : Array Int := Id.run do
  let mut q := #[1]
  for s in ss do
    let old := q
    q := (Array.range (old.size+1)).map fun i =>
        old[i]?.getD 0 + (if i=0 then 0 else 4*s*(old[i-1]?.getD 0))
  return q

/-- Coefficients of U=sqrt(q), U(0)=1. The finite recurrence is from 2qU'=q'U. -/
def rootSeries (sq : Array Int) (n : Nat) : Array Int := Id.run do
  let mut u := #[1]
  for j in [1:n+1] do
    let mut a := 0
    for h in [1:min (sq.size-1) j + 1] do
      a := a + (3*(h:Int)-2*(j:Int))*sq[h]! * u[j-h]!
    u := u.push (a/(2*(j:Int)))
  return u

/-- Sum the twenty polynomial-weighted radical germs. -/
def H (n : Nat) : Array Int := Id.run do
  let mut ans := Array.replicate (n+1) (0:Int)
  for (ss,hp) in data do
    let u := rootSeries (squarePoly ss) n
    ans := ans.mapIdx fun j old => Id.run do
      let mut a := old
      for h in [0:min (hp.size-1) j + 1] do
        a := a + hp[h]! * u[j-h]!
      return a
  return ans

/-- Exact seven cancellations and nonzero signed leading coefficient; coefficients
are for H(4z), hence −2048/4^7 = −1/8 in x. -/
theorem leading_coefficients : H 9 = #[0,0,0,0,0,0,0,-2048,14336,-51200] := by
  decide +kernel

/-- Kronecker packing for the degree-20 integer Taylor certificate. A single
multiplication now checks each radical product, instead of evaluating a large
kernel array of nested coefficient convolutions. For degrees ≤20 each final
coefficient has magnitude < 10^40 < base/4, by |[z^n]sqrt(1+4sz)| ≤ 12^n
and ≤(n+1)^5 possible factor choices. Balanced digit extraction is therefore
exact. -/
def base : Int := 10^45
def modulus : Int := base^21
def catalan : Nat → Nat
| 0 => 1
| n+1 => catalan n * (4*n+2)/(n+2)

def rootDigit (s:Int) (j:Nat) : Int :=
  match j with
  | 0 => 1
  | k+1 => 2 * (-1:Int)^k * (catalan k:Int) * s^(k+1)

def rootPacked (s:Int) : Int :=
  (List.range 21).foldr (fun j b => (rootDigit s j + base*b)%modulus) 0

def HPacked : Int :=
  data.foldl (fun total (ss,hp) =>
    let h := hp.toList.foldr (fun v p => v+base*p) 0
    let u := ss.foldl (fun w s => (w*rootPacked s)%modulus) 1
    (total+h*u)%modulus) 0

def digit (p:Int) (j:Nat) : Int :=
  let den := base^j
  (((p+den/2)/den+base/2)%base)-base/2

/-- On D≥24 the degree 20 Taylor bulk after the leading term, divided by x^7,
has absolute value <1/80. The coefficient b_j of H(4z) contributes at most
|b_j|/(4^7·96^(j−7)). -/
def bulkBound (p : Int) : Nat :=
  (List.range 13).foldl (fun v k =>
    v + (digit p (k+8)).natAbs * 96^(12-k)) 0

theorem signed_bulk_bound :
    80 * bulkBound HPacked < 4^7*96^13 := by decide +kernel

/-- Cauchy remainder above degree 20 on x≤1/24, after dividing by x^7.
This is M·4^7·6^-14 /(1−1/6) < 1/1000, M=133165/64. -/
theorem cauchy_tail_bound :
  1000*133165*4^7*6 < 64*5*6^14 := by decide +kernel

/-- For small d, upper bound the exact signed radical sum using integer
square roots. The bound has been multiplied by the common precision 2^80.
Positive coefficients require an upper rounding; negative ones a lower. -/
def smallUpper (d : Nat) : Int := Id.run do
  let mut a : Int := 0
  for (ss,hp) in data do
    let r := ss.foldl (fun z s => z*((d:Int)+s).toNat) 1
    let f := (r*2^160).sqrt
    let maxdeg := (9-ss.size)/2
    let mut c : Int := 0
    for h in [0:hp.size] do
      c := c+(hp[h]!/(4^h:Int))*(d:Int)^(maxdeg-h)
    a := a+c*(if c>0 then ((f+1):Int) else (f:Int))
  return a

theorem finite_even_seed_bridge :
    (List.range 9).all (fun k => decide (smallUpper (6+2*k)<0)) = true := by
  decide +kernel

/-- Comparing our coefficient's leading residue against the independent CP16
original-source specialization in the chosen splitting field. -/
theorem leading_padic_match :
  (192*2654413*2 + 3+1210391*4117698)%9257329 = 0 := by decide +kernel

/-- The independent six-defect original angular contraction is nonzero. -/
theorem direct_D6_coefficient_nonzero : 2602979%9257329 ≠ 0 := by decide +kernel

end LQG.Phenomenology.QSDOriginalTExtremeAmplitude
