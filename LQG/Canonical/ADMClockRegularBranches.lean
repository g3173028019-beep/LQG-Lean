import LQG.Canonical.ADMClockDensityVariation
/-! Two key regular Kuchař clock densities on the complete local
three-dimensional ADM phase space: dust K=√(c²−d) and massless-scalar
K=√(−c+√(c²−d)). Their actual derivatives are deduced from the two
square identities and invertibility on the chosen regular branch.
Thus vanishing of the bulk bracket is not an assumed matter-clock law. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]
def dustC (c ri:R):R:=c*ri
def dustD (half ri:R):R:= -(half*ri)
def kgC (half k ri:R):R:= -(half*k*ri)
def kgD (half ki ri:R):R:= -(half*half*ki*ri)

theorem implicit_root (A:AlgDer R)(r ri f half:R)(root:r*r=f)(un:ri*r=1)(hh:half+half=1):
    A.d r=half*ri*A.d f :=by
  have e:=congrArg A.d root;rw [A.mul] at e
  calc
    A.d r=(half+half)*(ri*r)*A.d r:=by rw [hh,un];grind
    _=half*ri*(A.d r*r+r*A.d r):=by grind
    _=_:=by rw [e]

theorem dust_root_chain (A:AlgDer R)(c d r ri half:R)(rr:r*r=c*c-d)(un:ri*r=1)(hh:half+half=1):
    A.d r=dustC c ri*A.d c+dustD half ri*A.d d :=by
  rw [implicit_root A r ri _ half rr un hh,A.sub,A.mul]
  have h:=congrArg (fun v:R=>v*ri*c*A.d c) hh
  unfold dustC dustD;grind

theorem kg_root_chain (A:AlgDer R)(c d r ri k ki half:R)(rr:r*r=c*c-d)(kr:k*k= -c+r)
    (ur:ri*r=1)(uk:ki*k=1)(hh:half+half=1):
    A.d k=kgC half k ri*A.d c+kgD half ki ri*A.d d :=by
  have n:A.d (-c)= -(A.d c):=by
    have z:(0:R)-c= -c:=by grind
    rw [←z,A.sub,d_zero];grind
  rw [implicit_root A k ki _ half kr uk hh,A.add,n,dust_root_chain A c d r ri half rr ur hh]
  have t:c*ri-1= -(k*k*ri):=by have e:=congrArg (fun v:R=>v*ri) kr;grind
  have coeff:half*ki*(c*ri-1)= -(half*k*ri):=by
    rw [t];have e:=congrArg (fun v:R=>half*k*ri*v) uk;grind
  have e:=congrArg (fun v:R=>v*A.d c) coeff
  unfold kgC kgD dustC dustD;grind

theorem dust_symbol_zero (c d r ri half:R)(rr:r*r=c*c-d)(ur:ri*r=1)(hh:half+half=1):
    clockPDE d r (dustC c ri) (dustD half ri)=0 :=by
  have h2:(2:R)*half=1:=by grind
  have h:=congrArg (fun v:R=>v*r*ri) h2
  have z:=congrArg (fun v:R=>v*v*d*ri*ri) h2
  calc
    _=(c*c-d)*ri*ri-r*ri:=by unfold clockPDE dustC dustD;grind
    _=0:=by rw [←rr];have e:=congrArg (fun v:R=>v*v) ur;grind

theorem kg_symbol_zero (c d r ri k ki half:R)(rr:r*r=c*c-d)(kr:k*k= -c+r)
    (ur:ri*r=1)(uk:ki*k=1)(hh:half+half=1):
    clockPDE d k (kgC half k ri) (kgD half ki ri)=0 :=by
  let a:=kgC half k ri;let b:=kgD half ki ri
  have u:(half*ri*ki)*(2*r*k)=1:=by
    calc
      _=(half+half)*(ri*r)*(ki*k):=by grind
      _=_:=by rw [hh,ur,uk];grind
  have hc:2*r*a= -k:=by
    calc
      _= -(k*((half+half)*(ri*r))):=by unfold a kgC;grind
      _=_:=by rw [hh,ur];grind
  have hd:4*r*k*b= -1:=by
    calc
      _= -((half+half)*(half+half)*(ri*r)*(ki*k)):=by unfold b kgD;grind
      _=_:=by rw [hh,ur,uk];grind
  have poly:k*k*(k*k)-2*r*(k*k)-d=0:=by rw [kr];grind
  have e:(2*r*k)*(2*r*k)*clockPDE d k a b=0:=by
    calc
      _=k*k*((2*r*a)*(2*r*a))+2*r*(k*k)*(4*r*k*b)-d*((4*r*k*b)*(4*r*k*b)):=by unfold clockPDE;grind
      _=_:=by rw [hc,hd];grind
  calc
    clockPDE d k a b=((half*ri*ki)*(2*r*k))*((half*ri*ki)*(2*r*k))*clockPDE d k a b:=by rw [u];grind
    _=(half*ri*ki)*(half*ri*ki)*((2*r*k)*(2*r*k)*clockPDE d k a b):=by grind
    _=0:=by rw [e];grind

def clockCanonical (D:Derivs R)(m:MetricData R)(p:Mat R)(K a t n s:R):R:=
  let C:=scalarDensity D m p;let l:=covMomentum D m p
  compositeCanonical D m p (clockMetricCoeff m C l K a t) a (clockShift m l t) n s

/-- Off-shell in THREE unrestricted spatial dimensions: for a regular
dust root, the local Poisson bracket is an explicitly witnessed
ordinary divergence. This is not just its value on C=C_a=0. -/
theorem dust_clock_offshell (D:Derivs R)(dc:commuteSpace D)(m:MetricData R)(p:Mat R)
    (ps:∀i j,p i j=p j i)(r ri n s:R)
    (rr:r*r=(clockC m (scalarDensity D m p))*(clockC m (scalarDensity D m p))-
                   clockD m (covMomentum D m p))(ur:ri*r=1):
    modBoundary D (clockCanonical D m p r (dustC (clockC m (scalarDensity D m p)) ri)
        (dustD m.half ri) n s) 0 :=by
  let c:=clockC m (scalarDensity D m p);let d:=clockD m (covMomentum D m p)
  have z:=multidim_clock_symbol D dc m p ps r (dustC c ri) (dustD m.half ri) n s
  dsimp only [] at z
  rw [dust_symbol_zero c d r ri m.half rr ur m.halves] at z
  simpa only [clockCanonical,c,Semiring.zero_mul] using z

/-- Same statement for the actual nested Klein-Gordon clock root on
a regular branch (singular turning points explicitly not included). -/
theorem kg_clock_offshell (D:Derivs R)(dc:commuteSpace D)(m:MetricData R)(p:Mat R)
    (ps:∀i j,p i j=p j i)(r ri k ki n s:R)
    (rr:r*r=(clockC m (scalarDensity D m p))*(clockC m (scalarDensity D m p))-
                   clockD m (covMomentum D m p))
    (kr:k*k= -clockC m (scalarDensity D m p)+r)(ur:ri*r=1)(uk:ki*k=1):
    modBoundary D (clockCanonical D m p k (kgC m.half k ri) (kgD m.half ki ri) n s) 0 :=by
  let c:=clockC m (scalarDensity D m p);let d:=clockD m (covMomentum D m p)
  have z:=multidim_clock_symbol D dc m p ps k (kgC m.half k ri) (kgD m.half ki ri) n s
  dsimp only [] at z
  rw [kg_symbol_zero c d r ri k ki m.half rr kr ur uk m.halves] at z
  simpa only [clockCanonical,c,Semiring.zero_mul] using z

#print axioms kg_root_chain
#print axioms dust_clock_offshell
#print axioms kg_clock_offshell
end LQG.Canonical.CurvedADM
