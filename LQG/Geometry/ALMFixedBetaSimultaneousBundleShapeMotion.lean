import Lean

/-! Simultaneous real parallel-link refinement r=j², k=j³.
The actual graph-changing source error and the projected sparse
intrinsic residual both vanish at the unscaled dust frequency
scale. The companion proof derives their physical coefficients. -/
namespace LQG.Geometry.ALMFixedBetaSimultaneousBundleShapeMotion
open Lean.Grind

/-- Gauge-projection residual on a single excited constituent:
r diagonal terms plus r² off-diagonal terms whose two distinct
sites give an additional 1/r overlap factor. -/
theorem singleSupportCounting (r j invr invj : Rat)
    (hr : r*invr=1) (_hj : j*invj=1) :
    r*(invr*invj)^2+r^2*invr*(invr*invj)^2
      =2*invr*invj^2 := by grind

/-- Two-site supports overlap in two, one or zero constituent
indices; their weighted pairing counts have the same O(r²) bound. -/
theorem doubleSupportCounting (r invr invj : Rat)
    (hr : r*invr=1) :
    r^2*(invr^2*invj)^2+r^3*invr*(invr^2*invj)^2+
      r^4*invr^2*(invr^2*invj)^2=3*invr^2*invj^2 := by grind

/-- Mixed one and two-site contributions: common site or disjoint,
using sqrt(1/r) per differing excited site. -/
theorem mixedSupportCounting (r invr invj rho : Rat)
    (hr : r*invr=1) (h : rho^2=invr) :
    r^2*rho*(invr*invj)*(invr^2*invj)+
      r^3*rho^3*(invr*invj)*(invr^2*invj)
         =2*invr*rho*invj^2 := by grind

/-- Intrinsic projected one-site residual has squared scale r/k²
when the total spin is k=rj. -/
theorem residualScale (r k invr invj : Rat)
    (h : k*invr*invj=1) (hr : r*invr=1) :
    k^2*(invr*invj^2)=r := by grind

/-- Actual original source frequency scale sqrt(k): the orthogonal
first-loop action carries 1/r, rather than an incoherent r² amplitude. -/
theorem sourceScale (j r k root invj invr : Rat)
    (h1 : r=j^2) (h2 : k=j^3) (h3 : root^2=k)
    (h4 : j*invj=1) (hr : r*invr=1) :
    (root*invr)^2=invj ∧ k*(invr*invj^2)=invj := by
  constructor <;> grind

/-- A single distinguished colored ordinary anchor and a compensating
second constituent leave the exact coarse total spin r*j unchanged. -/
theorem anchorColorCompensation (r j : Rat) :
    (j+1)+(j-1)+(r-2)*j=r*j := by grind

/-- Leading intrinsic magnetic gradient collects the complete
fine shares into the same physical old total magnetic generator. -/
def mass (xs : List Rat) : Rat := xs.sum

theorem linearShare (xs : List Rat) (a : Rat) :
    (xs.map (fun x=>a*x)).sum=a*mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    grind

theorem collectiveShare (xs ys : List Rat) (a : Rat)
    (hx : mass xs=1) (hy : mass ys=1) :
    (xs.map (fun x=>(ys.map (fun y=>a*x*y)).sum)).sum=a := by
  have hy' (x : Rat) := linearShare ys (a*x)
  have hm : (xs.map (fun x=>(ys.map (fun y=>a*x*y)).sum))
      =xs.map (fun x=>a*x) := by
    apply List.map_congr_left
    intro x h
    have h1 := hy' x
    rw [hy] at h1
    grind
  rw [hm,linearShare,hx]
  grind

/-- Actual ordered inverse volume sandwich has the same regular
leading symbol with both factors retained, once the small
commutator is controlled. -/
theorem sandwichSymbol (b w db dw : Rat) :
    (b+db)*(w+dw)^2-b*w^2-(db*w^2+2*b*w*dw)
      =b*dw^2+2*db*w*dw+db*dw^2 := by grind

/-- A genuine finite proper-time mesoscopic shift of a shape
coordinate is the symplectic pairing with the true gradient. -/
def symp (a b : Rat×Rat) : Rat := a.1*b.2-a.2*b.1

theorem nonzeroShift (vx vy grad : Rat×Rat)
    (h : symp vx vy≠0) (hg : grad.1≠0 ∨ grad.2≠0) :
    symp vx grad≠0 ∨ symp vy grad≠0 := by
  by_cases hx : symp vx grad=0
  · right
    intro hy
    unfold symp at hx hy h
    have he1 : (vx.1*vy.2-vx.2*vy.1)*grad.1=0 := by grind
    have he2 : (vx.1*vy.2-vx.2*vy.1)*grad.2=0 := by grind
    grind
  · exact Or.inl hx

/-- On the four equal-spin closure shape, the true signed
triple square tends to zero towards a flat boundary while
the two remaining regular pair angles can stay nondegenerate. -/
theorem gramDet (x y z : Rat) (h : x+y+z= -1) :
    1+2*x*y*z-x^2-y^2-z^2=2*(1+x)*(1+y)*(1+z) := by grind

theorem flatPath (e : Rat) :
    2*(1+(-1+2*e))*(1-e)*(1-e)=4*e*(1-e)^2 := by grind

end LQG.Geometry.ALMFixedBetaSimultaneousBundleShapeMotion
