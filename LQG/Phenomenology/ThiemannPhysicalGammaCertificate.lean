import LQG.Phenomenology.ThiemannPhysicalGammaData

/-! # True original projector, γ=19/80: 70-loss negative density witness
All entries in the supplied proof-carrying filter data are checked by
local equations. This avoids expanding a whole tree of redundant power
series computations in the kernel. No floating-point, finite-gravity-matrix
surrogate, native-decide axiom, or truncated negative Bessel tower.
For the rationalization and the physical interpretation see
ThiemannPhysicalProjectorRadical and tr-actual-sandwiched-density.md. -/
namespace LQG.Phenomenology.TRPhysicalGammaCertificate
open LQG.Phenomenology.TRPhysicalGammaData
private def S : Int := 27044
private def x : Int := -24156
private def I : Nat := 27
private def L : Nat := 70
private def N : Nat := 102
private def K : Nat := 53
private def q : Array Int := #[11,33,-37,67,-64,76,-59,52,-23,4,28,-49,75,-87,100,-100,
                              99,-88,78,-62,49,-34,24,-14,8,-3,2]
private def get (A:Nat→Int) (k:Nat) : Int := A k
private def qof (i:Nat):Int := q[i]?.getD 0
private def back (A:Nat→Int)(i d:Nat):Int := if d≤i then get A (i-d) else 0
private def tab (n:Nat)(f:Nat→Int) := ((List.range n).map f).toArray
private def sum (n:Nat)(f:Nat→Int) := (List.range n).foldl (fun v i=>v+f i) 0
private def all (n:Nat)(f:Nat→Bool) := (List.range n).all f
private def U (i:Nat):Int := if i=0 then 1 else if i=2 then -731377936 else 0
private def t (i:Nat) := get b i-2*x*back b i 1+S^2*back b i 2
private def fact (n:Nat) := (List.range n).foldl (fun (v:Int) (i:Nat)=>v*((i:Int)+1)) 1

/-- The univariate Legendre recurrence and normalized rank-three separated
sources for the original two-variable radical. -/
private def sourceChecks : Bool :=
  get U 2 == -S^2 &&
  get b 0==1 && get b 1==x && all (N-2) (fun k=>let j:Nat:=k+2
    (j:Int)*get b j == (2*(j:Int)-1)*x*get b (j-1)-((j:Int)-1)*S^2*get b (j-2)) &&
  all N (fun i=> get radX i == get b i+S*back b i 1-S^2*back b i 2-S^3*back b i 3 &&
           get radY i == t i-S*(if i=0 then 0 else t (i-1)))

/-- Expansion of the two denominators and contraction with q. The Laurent
exponent is d−I−1; all negative-order powers cancel in the analytic projector.
No term is evaluated outside its mathematical finite support. -/
private def combValue (d j:Nat) := sum I fun l=>
  if d≤l+I-1 then let k:Nat:=l+I-1-d; ((l:Int)+1)*((k:Int)+1)*qof (j+l+k) else 0
private def col (A:Nat→Int)(d:Nat) := sum (min (d+1) I) fun j=>
  get comb (d*I+j)*S^(d-j)*get A j
private def combine (p:Nat) := sum K fun d=>
  back radX (p+I+1) d*get ly d+back radY (p+I+1) d*get lx d-2*back U (p+I+1) d*get lu d

private def row (d:Nat) : Bool := all I (fun j=>get comb (d*I+j)==combValue d j) &&
  get lx d==col radX d && get ly d==col radY d && get lu d==col U d
private def chunk (d:Nat) : Bool := all 3 (fun j=>if d+j<K then row (d+j) else true)
private def out (p:Nat) : Bool := all 8 (fun j=>if p+j<L+1 then get a (p+j)==combine (p+j) else true)

private def boundCheck : Bool :=
  let F:=fact (L+1)
  let T:=4*S^(L+1+I)*F
  let h:=fun (n:Nat)=> if n=0 then 0 else
      (4*(n:Int)*qof (n-1)*S^(n+I)-get a (n-1))*S^(L+1-n)*(F/(n:Int))
  let P:=sum I fun i=>qof i*((i:Int)+1)*h (i+1)
  let B:=sum L fun i=>((i:Int)+1)*(6761*(h i+h (i+2))-722*h (i+1))^2
  all (L+1) (fun i=>((i:Int)+1)*(F/((i:Int)+1))==F) && decide (0<P) && decide (0<T) &&
    decide (4*6400*(500*6400+6761)*P*T < 500*B)

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
private theorem source_pass : sourceChecks=true := by decide +kernel
private theorem chunk_0 : chunk 0=true := by decide +kernel
private theorem chunk_3 : chunk 3=true := by decide +kernel
private theorem chunk_6 : chunk 6=true := by decide +kernel
private theorem chunk_9 : chunk 9=true := by decide +kernel
private theorem chunk_12 : chunk 12=true := by decide +kernel
private theorem chunk_15 : chunk 15=true := by decide +kernel
private theorem chunk_18 : chunk 18=true := by decide +kernel
private theorem chunk_21 : chunk 21=true := by decide +kernel
private theorem chunk_24 : chunk 24=true := by decide +kernel
private theorem chunk_27 : chunk 27=true := by decide +kernel
private theorem chunk_30 : chunk 30=true := by decide +kernel
private theorem chunk_33 : chunk 33=true := by decide +kernel
private theorem chunk_36 : chunk 36=true := by decide +kernel
private theorem chunk_39 : chunk 39=true := by decide +kernel
private theorem chunk_42 : chunk 42=true := by decide +kernel
private theorem chunk_45 : chunk 45=true := by decide +kernel
private theorem chunk_48 : chunk 48=true := by decide +kernel
private theorem chunk_51 : chunk 51=true := by decide +kernel
private theorem out_0 : out 0=true := by decide +kernel
private theorem out_8 : out 8=true := by decide +kernel
private theorem out_16 : out 16=true := by decide +kernel
private theorem out_24 : out 24=true := by decide +kernel
private theorem out_32 : out 32=true := by decide +kernel
private theorem out_40 : out 40=true := by decide +kernel
private theorem out_48 : out 48=true := by decide +kernel
private theorem out_56 : out 56=true := by decide +kernel
private theorem out_64 : out 64=true := by decide +kernel
private theorem bound_pass : boundCheck=true := by decide +kernel

theorem full_physical_gamma_certificate :
    sourceChecks=true ∧
    chunk 0=true ∧
    chunk 3=true ∧
    chunk 6=true ∧
    chunk 9=true ∧
    chunk 12=true ∧
    chunk 15=true ∧
    chunk 18=true ∧
    chunk 21=true ∧
    chunk 24=true ∧
    chunk 27=true ∧
    chunk 30=true ∧
    chunk 33=true ∧
    chunk 36=true ∧
    chunk 39=true ∧
    chunk 42=true ∧
    chunk 45=true ∧
    chunk 48=true ∧
    chunk 51=true ∧
    out 0=true ∧
    out 8=true ∧
    out 16=true ∧
    out 24=true ∧
    out 32=true ∧
    out 40=true ∧
    out 48=true ∧
    out 56=true ∧
    out 64=true ∧
    boundCheck=true :=
  ⟨source_pass,chunk_0,chunk_3,chunk_6,chunk_9,chunk_12,chunk_15,chunk_18,chunk_21,chunk_24,chunk_27,chunk_30,chunk_33,chunk_36,chunk_39,chunk_42,chunk_45,chunk_48,chunk_51,out_0,out_8,out_16,out_24,out_32,out_40,out_48,out_56,out_64,bound_pass⟩
end LQG.Phenomenology.TRPhysicalGammaCertificate
#print axioms LQG.Phenomenology.TRPhysicalGammaCertificate.full_physical_gamma_certificate
