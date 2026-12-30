import LQG.Continuum.ReggeCubicalProductHinges
/-! Product S²×S² Euclidean Regge action in the two area-scale sector.
Both factors are closed intrinsically polyhedral cube surfaces. All
nonzero mixed-dimensional contributions are vertex times face or face
times vertex. The summed Regge curvature is 8π(A+B) exactly, independently
of n,m. Matching the smooth ROUND product's restricted Einstein action
and its negative relative-radius direction is NOT convergence of the
cube's metric to a round sphere or solution of all untruncated lattice
equations. Primary smooth comparison: Volkov–Wipf hep-th/0003081v2,
Secs. 3,4; one actual tensor eigenmode checked below, not the spectrum. -/
namespace LQG.Continuum.ProductRegge
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {R:Type} [CommRing R]
/-- n-grid tile area, not the total area. With 2 times each Regge deficit
the curvature weight per quarter-turn is π. -/
def gridArea (n:Nat)(tile:R):R:=(faceTiles n:R)*tile
def curvature (pi:R)(n m:Nat)(s t:R):R:=
 pi*((cornerList.length:R)*(faceTiles m:R)*t+(cornerList.length:R)*(faceTiles n:R)*s)
def fourVolume (n m:Nat)(s t:R):R:=(faceTiles n:R)*(faceTiles m:R)*(s*t)
def scaledRegge (pi lam:R)(n m:Nat)(s t:R):R:=
 2*lam*fourVolume n m s t-curvature pi n m s t
def smooth (pi lam A B:R):R:=2*lam*A*B-8*pi*(A+B)
theorem area_action (pi lam:R)(n m:Nat)(s t:R):
 scaledRegge pi lam n m s t=smooth pi lam (gridArea n s) (gridArea m t):=by
 unfold scaledRegge fourVolume curvature smooth gridArea
 change 2*lam*(_*_*(s*t))-pi*((8:Nat)*(_ :R)*t+(8:Nat)*(_ :R)*s)=_
 grind
theorem fixed_area_refinement (pi lam:R)(n m k l:Nat)(s t u v:R)
 (A:gridArea n s=gridArea k u)(B:gridArea m t=gridArea l v):
 scaledRegge pi lam n m s t=scaledRegge pi lam k l u v:=by rw [area_action,area_action,A,B]
theorem two_area_variation (pi lam A B x y:R):
 smooth pi lam (A+x) (B+y)-smooth pi lam A B=
 (2*lam*B-8*pi)*x+(2*lam*A-8*pi)*y+2*lam*x*y:=by unfold smooth;grind

section ordered
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem relative_radius_negative (pi lam A s:R)(einstein:lam*A=4*pi)(lp:0<lam)(nz:s≠0):
 smooth pi lam (A+s) (A-s)-smooth pi lam A A= -2*lam*s^2 ∧
 smooth pi lam (A+s) (A-s)<smooth pi lam A A:=by
 have v:=two_area_variation pi lam A A s (-s)
 have w:=OrderedRing.mul_pos lp (OrderedRing.sq_pos nz)
 grind
theorem common_radius_positive (pi lam A s:R)(einstein:lam*A=4*pi)(lp:0<lam)(nz:s≠0):
 smooth pi lam (A+s) (A+s)-smooth pi lam A A=2*lam*s^2 ∧
 smooth pi lam A A<smooth pi lam (A+s) (A+s):=by
 have v:=two_area_variation pi lam A A s s
 have w:=OrderedRing.mul_pos lp (OrderedRing.sq_pos nz)
 grind
end ordered

/-- Smooth product's orthonormal-frame Gauss tensor, with the single
sectional-curvature Λ factored out. Product cross-blocks are flat;
within each round surface the second fundamental form is proportional
to the metric. -/
def kron (i j:Fin 4):Int:=if i=j then 1 else 0
def same (i j:Fin 4):Bool:=decide ((i.val<2)↔(j.val<2))
def Riem (i k j l:Fin 4):Int:=
 if same i j && same i k && same i l then kron i j*kron k l-kron i l*kron k j else 0
def HH (i j:Fin 4):Int:=(if i.val<2 then 1 else -1)*kron i j
def Ric (i j:Fin 4):Int:=((List.finRange 4).map fun k=>Riem i k j k).sum
def curvatureOp (i j:Fin 4):Int:=
 ((List.finRange 4).map fun k=>((List.finRange 4).map fun l=>Riem i k j l*HH k l).sum).sum
theorem ric_equation (i j:Fin 4):Ric i j=kron i j:=by revert i j;decide +kernel
theorem relative_tracefree:((List.finRange 4).map fun k=>HH k k).sum=0 ∧ HH 0 0=1:=by decide +kernel
/-- H=g₁⊕(-g₂) is parallel for the Levi-Civita product connection;
therefore its rough Laplacian is zero. Here we compute the complete
remaining spin-two operator -2R_ikjl H_kl, not a fitted second derivative. -/
theorem spin_two_eigen (i j:Fin 4): -2*curvatureOp i j= -2*HH i j:=by revert i j;decide +kernel
#print axioms fixed_area_refinement
#print axioms relative_radius_negative
#print axioms spin_two_eigen
end LQG.Continuum.ProductRegge
