import LQG.Continuum.ReggeActualTwoScreenBeam
/-! A finite-aperture observable survives refinement even at a focal
plane where the differential optical matrix cannot be inverted. The
reference ray is propagated through both actual one-sided meshes
and subtracted; no numerical derivative at a lattice crease is used. -/
namespace LQG.Continuum.NullBeam
open Std Lean.Grind NullWaveTrain
variable {R:Type}[CommRing R]
def parallel (x y:R):Ray R:=⟨⟨x,y⟩,⟨0,0⟩⟩
def rayArea (o x y:Vec R):R:=area (sub x o) (sub y o)
def gridArea (A B h L H:R)(w z:R→R):R:=
 let exit:=fun x y=> (outRay A B h L H w z (parallel x y)).p
 rayArea (exit 0 0) (exit 1 0) (exit 0 1)
theorem detector_ideal (A B L H:R):
 let g:=fun x y=> (ideal A B L H (parallel x y)).p
 rayArea (g 0 0) (g 1 0) (g 0 1)=beamArea (2*A) (4*B) L H:=by
 simp only [rayArea,area,sub,ideal,parallel,beamArea,spread,pair,free,kick,add,smul,tidal];grind
theorem detector_identity (o x y f u v:Vec R):
 let X:=sub u f;let Y:=sub v f;let E:=sub (sub x o) X;let D:=sub (sub y o) Y
 rayArea o x y-rayArea f u v=area E Y+area X D+area E D:=by
 unfold rayArea area sub;grind
/-- Coefficients of the measured outgoing relative positions. They
do not depend on the location H of the final observing screen. -/
def post (A B h L:R)(w z:R→R)(x y:R):Ray R:=
 let m:=middle A h L w (parallel x y);measured m (crossRead B h z m.p)
def relativeRay (X O:Ray R):Ray R:=⟨sub X.p O.p,sub X.v O.v⟩
theorem measured_polynomial (A B h L H:R)(w z:R→R):
 let q:=post A B h L w z;let X:=relativeRay (q 1 0) (q 0 0)
 let Y:=relativeRay (q 0 1) (q 0 0)
 gridArea A B h L H w z = area X.p Y.p
    +H*(area X.v Y.p+area X.p Y.v)+H^2*area X.v Y.v:=by
 change rayArea (free H (post A B h L w z 0 0)).p
    (free H (post A B h L w z 1 0)).p (free H (post A B h L w z 0 1)).p=_
 simp only [rayArea,area,sub,relativeRay,free,smul,add];grind
section ordered
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem square_bound {x y U V:R}(X: -U≤x ∧ x≤U)(Y: -V≤y ∧ y≤V):
 -(U*V)≤x*y ∧ x*y≤U*V:=by
 have xm:0≤U-x:=by grind
 have xp:0≤U+x:=by grind
 have ym:0≤V-y:=by grind
 have yp:0≤V+y:=by grind
 have p:=OrderedRing.mul_nonneg xm ym;have q:=OrderedRing.mul_nonneg xp yp
 have r:=OrderedRing.mul_nonneg xm yp;have s:=OrderedRing.mul_nonneg xp ym;grind
private theorem area_bound {U V:R}{x y:Vec R}(X:Tube U x)(Y:Tube V y):
 -(2*U*V)≤area x y ∧ area x y≤2*U*V:=by
 have p:=square_bound X.1 Y.2;have q:=square_bound X.2 Y.1;unfold area;grind
private theorem diff_bound {C:R}{x o u f:Vec R}
 (X:Tube C (sub x u))(O:Tube C (sub o f)):
 Tube (2*C) (sub (sub x o) (sub u f)):=by
 dsimp only [Tube,sub] at X O ⊢;grind
theorem detector_bound {o x y f u v:Vec R}{U C:R}
 (O:Tube C (sub o f))(X:Tube C (sub x u))(Y:Tube C (sub y v))
 (A:Tube U (sub u f))(B:Tube U (sub v f)):
 let bound:=8*U*C+8*C^2;
 -bound≤rayArea o x y-rayArea f u v ∧ rayArea o x y-rayArea f u v≤bound:=by
 have a:=area_bound (diff_bound X O) B;have b:=area_bound A (diff_bound Y O)
 have c:=area_bound (diff_bound X O) (diff_bound Y O)
 have id:=detector_identity o x y f u v
 dsimp only at id ⊢;grind
def amplitude (A B L H:R):R:=1+(2*A)*(L+H)+(4*B)*H*(1+(2*A)*L)
private theorem ideal_spread (A B L H:R)(ap:0≤A)(bp:0≤B)(lp:0≤L)(jp:0≤H):
 let g:=fun x y=> (ideal A B L H (parallel x y)).p
 Tube (amplitude A B L H) (sub (g 1 0) (g 0 0)) ∧
 Tube (amplitude A B L H) (sub (g 0 1) (g 0 0)):=by
 have al:=OrderedRing.mul_nonneg ap lp
 have ah:=OrderedRing.mul_nonneg ap jp
 have bh:=OrderedRing.mul_nonneg bp jp
 have mix:=OrderedRing.mul_nonneg al bh
 dsimp only [Tube,amplitude,parallel,ideal,pair,tidal,free,kick,sub,smul,add]
 grind
/-- For each fixed physical detector and time the RHS is O(h),
uniform in the independently translated two lattices. The smoothed
Jacobi area is not silently identified with a finite-mesh derivative. -/
theorem three_probe_rate (A B h L H:R)(w z:R→R)
 (ap:0≤A)(bp:0≤B)(hp:0≤h)(lp:0≤L)(jp:0≤H)(W:Covers h w)(Z:Covers h z):
 let c:=rateP A B L H*h;let bound:=8*amplitude A B L H*c+8*c^2
 let err:=gridArea A B h L H w z-beamArea (2*A) (4*B) L H;
 -bound≤err ∧ err≤bound:=by
 have P(x y:R):= (measured_error A B h L H w z (parallel x y) ap bp hp lp jp W Z).2
 have I:=ideal_spread A B L H ap bp lp jp
 have G:=detector_bound (P 0 0) (P 1 0) (P 0 1) I.1 I.2
 dsimp only at G;rw [detector_ideal] at G;exact G
end ordered
#print axioms measured_polynomial
#print axioms three_probe_rate
end LQG.Continuum.NullBeam
