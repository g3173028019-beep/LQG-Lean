import LQG.Kinematics.PolymerSpatialDipoleLimit
/-! All Taylor coefficients of the *actual normalized angular heat
profile*. Integrate the derivative of u(1-u²)^(n+1) with its vanishing
endpoints; this computes the moments rather than postulating them. -/
namespace LQG.Kinematics.Polymer.Spatial.Heat
open Lean.Grind Cluster Polymer.Window
variable {R:Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def derivT : Test R→Test R
 | .c _=>.c 0 | .u=>.c 1 | .add a b=>.add (derivT a) (derivT b)
 | .scale h f=>.scale h (derivT f)
 | .mul f g=>.add (.mul (derivT f) g) (.mul f (derivT g))
 | .negExp f=>.scale (-1) (.mul (.negExp f) (derivT f))
def powers (f:Test R):Nat→Test R | 0=>.c 1 | n+1=>.mul (powers f n) f
theorem evalpow (E:R→R)(u:R)(f:Test R)(n:Nat):
 value E u (powers f n)=powr (value E u f) n:=by
 induction n with | zero=>rfl | succ n ih=>change _*_=(_:_)*_;rw [ih]
theorem derivativePower (E:R→R)(t:R)(f:Test R)(n:Nat):value E t (derivT (powers f (n+1)))=
 (val n+1)*powr (value E t f) n*value E t (derivT f):=by
 induction n with
 | zero=>dsimp [derivT,powers,value,val,Matter.Binary.countK,powr,Polymer.Detector.power];grind
 | succ n ih=>
   change value E t (derivT (powers f (n+1)))*value E t f+
     value E t (powers f (n+1))*value E t (derivT f)=
     ((val n+1)+1)*(powr (value E t f) n*value E t f)*value E t (derivT f)
   rw [ih,evalpow];change _+(powr (value E t f) n*value E t f)*_= _;grind
def primitive (n:Nat):Test R:=.mul .u (powers v (n+1))
theorem endpoint (E:R→R)(n:Nat):value E 1 (primitive (R:=R) n)=0 ∧ value E 0 (primitive (R:=R) n)=0:=by
 change 1*value E 1 (powers v (n+1))=0 ∧ 0*value E 0 (powers v (n+1))=0
 rw [evalpow];change 1*(powr (value E 1 v) n*value E 1 v)=0 ∧ _
 dsimp [v,u2,value];grind
theorem primitive_derivative (E:R→R)(t:R)(n:Nat):
 value E t (derivT (primitive n))=value E t (.add (.scale (2*val n+3) (powers v (n+1)))
   (.scale (-(2*(val n+1))) (powers v n))):=by
 change 1*value E t (powers v (n+1))+t*value E t (derivT (powers v (n+1)))=
   (2*val n+3)*value E t (powers v (n+1))+ -(2*(val n+1))*value E t (powers v n)
 rw [derivativePower,evalpow,evalpow]
 change 1*(powr (value E t v) n*value E t v)+_=
   (2*val n+3)*(powr (value E t v) n*value E t v)+_
 dsimp [value,v,u2,derivT];grind
variable {E:R→R}(A:Angular E)
/-- Ordinary fundamental theorem of calculus on the explicitly
smooth polynomial primitives (no unbounded or singular boundary). -/
def FTC:Prop:=∀n:Nat,A.avg (derivT (primitive n))=
 value E 1 (primitive (R:=R) n)-value E 0 (primitive (R:=R) n)
theorem recurrence (ft:FTC A)(n:Nat):
 (2*val n+3)*A.avg (powers v (n+1))=2*(val n+1)*A.avg (powers v n):=by
 have h:=ft n;obtain ⟨o,z⟩:=endpoint (R:=R) E n;rw [o,z] at h
 have eq:=ext A _ _ (fun t _ _=>primitive_derivative E t n)
 rw [eq,A.add,A.scal,A.scal] at h;grind
def denominator:Nat→R | 0=>1 | n+1=>2*(2*val n+3)*denominator n
def fourFactorial:Nat→R | 0=>1 | n+1=>4*(val n+1)*fourFactorial n
theorem all_moments (ft:FTC A)(n:Nat):denominator n*A.avg (powers v n)=fourFactorial n:=by
 induction n with
 | zero=>change 1*A.avg (.c 1)=1;rw [A.const];grind
 | succ n ih=>
   change 2*(2*val n+3)*denominator n*A.avg (powers v (n+1))=4*(val n+1)*fourFactorial n
   calc _=2*denominator n*((2*val n+3)*A.avg (powers v (n+1))):=by grind
        _=4*(val n+1)*(denominator n*A.avg (powers v n)):=by rw [recurrence A ft];grind
        _=_:=by rw [ih]
#print axioms primitive_derivative
#print axioms all_moments
end LQG.Kinematics.Polymer.Spatial.Heat
