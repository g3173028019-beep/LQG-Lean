import LQG.Continuum.HanCenterSurfaceCensus
/-! Exact local test cochains for the spin-one-half compact curvature
of the physical signed box: dA is the true oriented cubical coboundary.
The reported three-current covariance is 4〈dA,dB〉, not an independent
plaquette Ansatz. -/
namespace LQG.Continuum.MaxwellProbe
open Lean.Grind Std CenterSurface
def stencil (e:Edge):List (Face×Int):=
 ([0,1,2,3]:List Nat).flatMap (fun j=>if j=e.dir then [] else
 let i₀:=min j e.dir
 let i₁:=max j e.dir
 let b:Int:=if e.dir<j then 1 else -1
 [(⟨e.base,i₀,i₁⟩,b),(⟨e.base-stride j,i₀,i₁⟩,-b)])
def gram (e f:Edge):Int:=((stencil e).flatMap (fun (p,a)=>
 (stencil f).map (fun (r,b)=>if p=r then a*b else 0))).sum
def datum (offset:Nat)(axis:Nat):Edge:=⟨p₀.base+offset,axis⟩
theorem physical_currents :
 4*gram (datum 0 0) (datum 0 0)=24 ∧
 4*gram (datum 0 0) (datum 0 1)= -4 ∧
 4*gram (datum 0 0) (datum 1 1)=4 ∧
 4*gram (datum 0 0) (datum 7 0)= -4 ∧
 4*gram (datum 0 0) (datum 2 0)=0:=by decide +kernel
variable {R:Type} [CommRing R]
def curl (a:Nat→Nat→R)(x i j:Nat):R:=
 a x i+a (x+stride i) j-a (x+stride j) i-a x j
def dcurl (a:Nat→Nat→R)(x i j k:Nat):R:=
 curl a (x+stride i) j k-curl a x j k
 -curl a (x+stride j) i k+curl a x i k
 +curl a (x+stride k) i j-curl a x i j
theorem bianchi (a:Nat→Nat→R)(x i j k:Nat):dcurl a x i j k=0:=by
 simp only [dcurl,curl]
 have A:x+stride i+stride j=x+stride j+stride i:=by omega
 have B:x+stride i+stride k=x+stride k+stride i:=by omega
 have C:x+stride j+stride k=x+stride k+stride j:=by omega
 rw [A,B,C];grind
theorem fundamental_loss_shift (f w t:R):
 (f+t*w)^2-f^2=2*t*(f*w)+t^2*w^2:=by grind
#print axioms physical_currents
#print axioms bianchi
end LQG.Continuum.MaxwellProbe
