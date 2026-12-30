import LQG.Canonical.ADMCurvedWarpedRicci
/-! Periodic a=2+sin x in the anisotropic warped chart. An explicit
periodic primitive computes the mean without discarding a hidden
boundary or inferring a global integral merely from pointwise sign.
Other coordinates are spectators (unit normalized volume). -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]
theorem d_numeral (A:AlgDer R)(n:Nat):A.d (OfNat.ofNat (α:=R) n)=0 :=by
  induction n with
  | zero=>exact d_zero A
  | succ k ih=>rw [Semiring.ofNat_succ k,A.add,ih,d_one];grind
def periodicPrimitive (s c:R):R:=48*(s*c)-32*(c*c*c)-3*(s*c*(c*c-s*s))

/-- Identity in the sine/cosine differential algebra. A genuine
derivative, of the displayed periodic primitive, is on the right. -/
theorem warped_periodic_primitive (A:AlgDer R)(s c:R)
    (ds:A.d s=c)(dc:A.d c= -s)(circle:s*s+c*c=1):
    12*(2*((2+s)*c)*((2+s)*c))=51+A.d (periodicPrimitive s c) := by
  have eq1:=congrArg (fun t:R=>t*t) circle
  have eq2:=congrArg (fun t:R=>t*(s*s)) circle
  have eq3:=congrArg (fun t:R=>t*(c*c)) circle
  have h48:A.d 48=0:=d_numeral A 48
  have h32:A.d 32=0:=d_numeral A 32
  have h3:A.d 3=0:=d_numeral A 3
  simp only [periodicPrimitive,A.mul,A.sub,h48,h32,h3,ds,dc];grind

theorem warped_periodic_HH (D:Derivs R)(s c b half:R)(un:b*(2+s)=1)(hh:half+half=1)
    (ds:D.d .x s=c)(dc:D.d .x c= -s)(circle:s*s+c*c=1)
    (sy:D.d .y s=0)(sz:D.d .z s=0):
    12*canonicalJet D (warped (2+s) b half un hh) transverseMomentum 1 (half*((2+s)*(2+s)))=
      51+D.d .x (periodicPrimitive s c) :=by
  have dt i:D.d i 2=0:=d_two (spatialDer D i)
  have ay:D.d .y (2+s)=0:=by rw [D.add,dt,sy];grind
  have az:D.d .z (2+s)=0:=by rw [D.add,dt,sz];grind
  rw [curved_nonzero_formula D _ b half un hh ay az]
  have ax:D.d .x (2+s)=c:=by rw [D.add,dt,ds];grind
  rw [ax]
  exact warped_periodic_primitive (spatialDer D .x) s c ds dc circle

theorem warped_periodic_curvature (D:Derivs R)(s c b half:R)(un:b*(2+s)=1)(hh:half+half=1)
    (ds:D.d .x s=c)(dc:D.d .x c= -s)(sy:D.d .y s=0)(sz:D.d .z s=0):
    potential D (warped (2+s) b half un hh)=2*s :=by
  have dt i:D.d i 2=0:=d_two (spatialDer D i)
  have ay:D.d .y (2+s)=0:=by rw [D.add,dt,sy];grind
  have az:D.d .z (2+s)=0:=by rw [D.add,dt,sz];grind
  rw [warped_curvature_density D _ b half un hh ay az]
  have ax:D.d .x (2+s)=c:=by rw [D.add,dt,ds];grind
  rw [ax,dc];grind

#print axioms warped_periodic_HH
#print axioms warped_periodic_curvature
end LQG.Canonical.CurvedADM
