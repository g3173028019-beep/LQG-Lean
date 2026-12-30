import LQG.Geometry.QSDMilneBulkHeatSpectrum
/-! Exact tensor geometry behind dust-clock transition-rate tomography.
By complementarity of a tetrahedron, all six rates of creating a true
spin-two ALM loop are calibrated squared *opposite edge lengths*. -/
namespace LQG.Geometry.ALMDustTetraEdgeRateTomography
open LQG.Geometry.QSDMilneBulkHeatSpectrum
open Lean.Grind

def scale {R : Type} [CommRing R] (s : R) (a : Vec R) : Vec R :=
  ⟨s*a.x,s*a.y,s*a.z⟩

def minus {R : Type} [CommRing R] (a b : Vec R) : Vec R :=
  ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩

/-- N_i = twice the oriented outward area vector of face opposite i. -/
def n₀ {R : Type} [CommRing R] (a b c : Vec R) : Vec R :=
  lin 1 1 1 (cross b c) (cross c a) (cross a b)
def n₁ {R : Type} [CommRing R] (a b c : Vec R) : Vec R := scale (-1) (cross b c)
def n₂ {R : Type} [CommRing R] (a b c : Vec R) : Vec R := scale (-1) (cross c a)
def n₃ {R : Type} [CommRing R] (a b c : Vec R) : Vec R := scale (-1) (cross a b)

theorem allSixOppositeEdges {R : Type} [CommRing R] (a b c : Vec R) :
    let D:=det a b c
    let p:=n₀ a b c; let q:=n₁ a b c; let r:=n₂ a b c; let s:=n₃ a b c
    cross q r=scale D c ∧ cross r s=scale D a ∧ cross s q=scale D b ∧
    cross p q=scale D (minus c b) ∧ cross p r=scale D (minus a c) ∧
    cross p s=scale D (minus b a) := by
  cases a; cases b; cases c
  simp only [n₀,n₁,n₂,n₃,scale,lin,minus,cross,det,dot,Vec.mk.injEq]
  repeat' constructor <;> grind

theorem edgeSquare {R : Type} [CommRing R] (p q e : Vec R) (d : R)
    (h : cross p q=scale d e) :
    dot (cross p q) (cross p q)=d^2*dot e e := by
  rw [h]; simp only [dot,scale]; grind

theorem edgeGram {R : Type} [CommRing R] (a b c : Vec R) :
    dot a a+dot b b-dot (minus b a) (minus b a)=2*dot a b ∧
    dot a a+dot c c-dot (minus a c) (minus a c)=2*dot a c ∧
    dot b b+dot c c-dot (minus c b) (minus c b)=2*dot b c := by
  simp only [dot,minus]
  repeat' constructor <;> grind

/-- With measured tracial spin-two factor 1/50 and physical face
cross (3/2)V*e, the geometric factor of a rate becomes 9/200. -/
theorem spinTwoRateNormalization (e2 q v c : Rat)
    (hq : q=(3/2)^2*v^2*e2) :
    (1/50)*c^2*q=(9/200)*c^2*v^2*e2 := by grind

/-- Three incident link lengths and opposite differences recover the
entire flat Gram. Its determinant fixes the oriented-volume square
without resolving a mirror orientation. -/
def gramDet {R : Type} [CommRing R] (aa ab ac bb bc cc : R) : R :=
  aa*(bb*cc-bc^2)-ab*(ab*cc-bc*ac)+ac*(ab*bc-bb*ac)

theorem volumeFromEdgeGram {R : Type} [CommRing R] (a b c : Vec R) :
    gramDet (dot a a) (dot a b) (dot a c) (dot b b) (dot b c) (dot c c)
      =(det a b c)^2 := by
  simp only [gramDet,dot,det,cross]
  grind

end LQG.Geometry.ALMDustTetraEdgeRateTomography
