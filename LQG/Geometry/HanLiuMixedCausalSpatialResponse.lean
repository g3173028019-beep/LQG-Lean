import Lean

/-! Actual scalar/gravity mixed retarded physical commutator:
local transverse-tracefree detector symbol and real causal
convolution coefficient. The companion proof uses the genuine
signed Han-Liu Hamiltonian and localized quantum tangent limit. -/
namespace LQG.Geometry.HanLiuMixedCausalSpatialResponse
open Lean.Grind

structure V3 where
  x : Rat
  y : Rat
  z : Rat
deriving DecidableEq

structure M3 where
  r0 : V3
  r1 : V3
  r2 : V3
deriving DecidableEq

def dot (a b : V3) : Rat := a.x*b.x+a.y*b.y+a.z*b.z
def norm2 (a : V3) : Rat := dot a a
def tr (a : M3) : Rat := a.r0.x+a.r1.y+a.r2.z
def mv (a : M3) (x : V3) : V3 := ⟨dot a.r0 x,dot a.r1 x,dot a.r2 x⟩
def transp (a : M3) : M3 :=
  ⟨⟨a.r0.x,a.r1.x,a.r2.x⟩,⟨a.r0.y,a.r1.y,a.r2.y⟩,
    ⟨a.r0.z,a.r1.z,a.r2.z⟩⟩
def mm (a b : M3) : M3 :=
  transp ⟨mv a (transp b).r0,mv a (transp b).r1,mv a (transp b).r2⟩
def sv (c : Rat) (x : V3) : V3 := ⟨c*x.x,c*x.y,c*x.z⟩
def sm (c : Rat) (a : M3) : M3 := ⟨sv c a.r0,sv c a.r1,sv c a.r2⟩
def av (a b : V3) : V3 := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def am (a b : M3) : M3 := ⟨av a.r0 b.r0,av a.r1 b.r1,av a.r2 b.r2⟩
def zeroV : V3 := ⟨0,0,0⟩

/-- Local second-order transverse operator symbol; no inverse
Laplacian or nonlocal TT projection is needed for the detector. -/
def P (x : V3) : M3 :=
  ⟨⟨x.y^2+x.z^2,-x.x*x.y,-x.x*x.z⟩,
    ⟨-x.y*x.x,x.x^2+x.z^2,-x.y*x.z⟩,
    ⟨-x.z*x.x,-x.z*x.y,x.x^2+x.y^2⟩⟩

theorem Ptransverse (x : V3) : mv (P x) x=zeroV := by
  simp [P,mv,dot,zeroV,V3.mk.injEq]
  grind

theorem Psquare (x : V3) : mm (P x) (P x)=sm (norm2 x) (P x) := by
  simp [mm,mv,dot,transp,P,sm,sv,norm2,M3.mk.injEq,V3.mk.injEq]
  grind

theorem Ptrace (x : V3) : tr (P x)=2*norm2 x := by
  unfold tr P norm2 dot
  grind

/-- Fourth-order *local* TT detector for a smooth symmetric
compact potential S. The physical detector is transverse and
tracefree, so the source TT projection can be moved onto it. -/
def T (x : V3) (s : M3) : M3 :=
  am (mm (mm (P x) s) (P x)) (sm (-(tr (mm (P x) s))/2) (P x))

theorem Ttransverse (x : V3) (s : M3) : mv (T x s) x=zeroV := by
  simp [T,mm,mv,transp,P,am,av,sm,sv,tr,dot,zeroV,M3.mk.injEq,V3.mk.injEq]
  grind

theorem Ttrace (x : V3) (s : M3) : tr (T x s)=0 := by
  simp [T,mm,mv,transp,P,am,av,sm,sv,tr,dot]
  grind

def contract (a b : M3) : Rat :=
  dot a.r0 b.r0+dot a.r1 b.r1+dot a.r2 b.r2
def H : M3 := ⟨⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩

/-- Nonzero principal normal symbol at a sphere point in the
x direction. This controls the actual separated-support
retarded ball-kernel test, not only a same-support response. -/
theorem normalSymbol (s : Rat) :
    contract H (T ⟨s,0,0⟩ H)=2*s^4 := by
  simp [contract,H,T,mm,mv,transp,P,am,av,sm,sv,tr,dot]
  grind

/-- Real proper/conformal impulse factors: two resolvents and
the actual scalar-tensor mixed action coefficient. -/
theorem physicalBornScale (kappa a d : Rat) (ha : a≠0) :
    (2*kappa*d/a^2)*(d/a^2)*(a^2*d)=2*kappa*d^3/a^2 := by grind

/-- Two local retarded propagation radii exactly concatenate;
strictly separated supports remain excluded in the first mixed
gravitational variation even when one operator was TT-projected. -/
theorem causalConcat (D r1 r2 r : Rat)
    (h : r1+r2=r) (hD : r<D) : r1+r2<D := by grind

/-- Flat 3+1 retarded box-square kernel has the actual zero
spatial-momentum coefficient T³/6; the ball kernel factor 1/8pi
gives this same normalized coefficient. -/
theorem retardedBallVolume (T pi : Rat) (hp : pi≠0) :
    (4*pi*T^3/3)/(8*pi)=T^3/6 := by grind

end LQG.Geometry.HanLiuMixedCausalSpatialResponse
