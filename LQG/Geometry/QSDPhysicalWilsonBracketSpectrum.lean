/- Exact two-step transfer numerator for the physical scalar-cycle
holonomy/Casimir commutator. Its infinite Jacobi spectral analysis is
separate and analytic; this leaf checks the true color coefficients and
the skew leading transfer identity. -/
namespace LQG.Geometry.QSDPhysicalWilsonBracketSpectrum
open Lean.Grind
variable {R:Type} [CommRing R]
abbrev M (R:Type) := R × R × R × R
def mul (a b:M R) : M R :=
 (a.1*b.1+a.2.1*b.2.2.1,a.1*b.2.1+a.2.1*b.2.2.2,
  a.2.2.1*b.1+a.2.2.2*b.2.2.1,a.2.2.1*b.2.1+a.2.2.2*b.2.2.2)
def add (a b:M R) : M R :=
 (a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,a.2.2.2+b.2.2.2)
def sm (s:R) (a:M R) : M R := (s*a.1,s*a.2.1,s*a.2.2.1,s*a.2.2.2)
def eye : M R := (1,0,0,1)
def skew : M R := (0,-1,1,0)
def transp (a:M R) : M R := (a.1,a.2.2.1,a.2.1,a.2.2.2)
def numer (z e:R) : M R := (2*e,-(z-1),z,0)
theorem true_pair_transfer (z e:R) :
 mul (numer (z+1) e) (numer z e) =
 add (add (sm (-(z*(z+1))) eye) (sm (z+1) (add eye (sm (2*e) skew))))
   (4*e*e-1,4*e,0,0) := by
 simp [mul,numer,add,sm,eye,skew]
 grind
theorem skew_norm_cancellation (h:R) :
 mul (transp (add eye (sm h skew))) (add eye (sm h skew)) =
 sm (1+h*h) eye := by
 simp [mul,transp,add,eye,sm,skew]
 grind
-- 2j=n+2 for the safe color lower boundary j=1; the difference
-- of Casimirs for the raising link is (2*n+7)/4=(n+7/2)/2.
def c4 (n:Int) := n*(n+2)
theorem physical_color_slope (n:Int) :
 c4 (n+3)-c4 (n+2)=2*n+7 := by simp [c4]; grind
theorem initial_bonds :
 (List.range 4).map (fun n=>2*n+7)=[7,9,11,13] := by decide
#print axioms true_pair_transfer
#print axioms skew_norm_cancellation
#print axioms physical_color_slope
end LQG.Geometry.QSDPhysicalWilsonBracketSpectrum
