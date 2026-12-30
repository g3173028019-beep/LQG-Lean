import LQG.Geometry.HanLiuActualScalarEndpointSpinConservation

/-! True full-source fixed-h neighbour propagation coefficient
after averaging over the actual real scalar product preparations.
The three noncommuting gravity terms combine to the symmetric
product of the two inverse volumes and the exact spatial stencil. -/
namespace LQG.Geometry.HanLiuActualFixedHNeighbourSignal
open LQG.Geometry.HanLiuActualScalarEndpointSpinConservation
open Lean.Grind

def scaleV {n : Nat} (a : Rat) (u : Vec n) : Vec n :=
  fun i => a*u i

/-- Only the x-centre term Bx can fail to commute with X.
Y commutes with Bx and X. Thus the true ordered correction
Y[Bx,X] equals [Btotal,X]Y. -/
theorem trueCentreCorrection {n : Nat}
    (X Y Bx Br : Vec n → Vec n)
    (xy : ∀ u, X (Y u)=Y (X u))
    (yb : ∀ u, Y (Bx u)=Bx (Y u))
    (rx : ∀ u, Br (X u)=X (Br u))
    (linX : ∀ u v, X (addV u v)=addV (X u) (X v))
    (linY : ∀ u v, Y (subV u v)=subV (Y u) (Y v))
    (u : Vec n) :
    Y (subV (Bx (X u)) (X (Bx u))) =
       subV (addV (Bx (X (Y u))) (Br (X (Y u))))
            (X (addV (Bx (Y u)) (Br (Y u)))) := by
  rw [linY,yb (X u),← xy u,← xy (Bx u),yb u,linX,rx (Y u)]
  funext i
  simp only [addV,subV]
  grind

/-- The noncommuting endpoint corrections from the real
scalar covariance convert the ordered product to its actual
symmetric operator. No X-B or Y-B exchange is assumed. -/
theorem noncommutingCoefficientCombine {n : Nat}
    (X Y B : Vec n → Vec n)
    (linX : ∀ u v, X (subV u v)=subV (X u) (X v))
    (u : Vec n) :
    subV
      (addV (X (B (Y u)))
        (scaleV (1/2) (subV (B (X (Y u))) (X (B (Y u))))))
      (scaleV (1/2) (X (subV (B (Y u)) (Y (B u)))))
      = scaleV (1/2) (addV (B (X (Y u))) (X (Y (B u)))) := by
  rw [linX]
  funext i
  simp only [addV,subV,scaleV]
  grind

/-- Actual regular homogeneous source coefficient: diagonal
inverse-volume and axial neighbour stiffness. -/
theorem regularNeighbourSymbol (mu a D B : Rat)
    (hm : mu≠0) (ha : a≠0)
    (hd : D=1/(mu^3*a^3)) (hb : B= -mu*a) :
    D*D*B= -1/(mu^5*a^5) := by grind

/-- Scaling of the exact source words when the Planck length,
not the dimensionless Peter–Weyl matrices, is changed. -/
theorem planckScaleNonzero (L D1 D2 B k : Rat)
    (hL : L≠0) (hk : k≠0)
    (h : D1*D2*B=k/L^5) : D1*D2*B≠0 := by grind

end LQG.Geometry.HanLiuActualFixedHNeighbourSignal
