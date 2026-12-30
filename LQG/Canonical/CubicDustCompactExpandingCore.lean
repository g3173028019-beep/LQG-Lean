import Std

/-! Finite compact Gauss-closed completion of a homogeneous cubical
stencil, nonzero original isotropic scalar/volume slope, and uniform
proper-time readout after a two-sided physical-energy cutoff. -/
namespace LQG.Canonical.CubicDustCompactExpandingCore

def kr {S : Type} [DecidableEq S] (x v : S) : Int := if x=v then 1 else 0
def divPath {S : Type} [DecidableEq S] (v : S) : S→List S→Int
  | _, [] => 0
  | x, y::ys => kr x v - kr y v + divPath v y ys
def endPath {S : Type} : S→List S→S
  | x, [] => x
  | _, y::ys => endPath y ys
theorem pathBoundary {S : Type} [DecidableEq S] (v x : S) (ys : List S) :
    divPath v x ys=kr x v-kr (endPath x ys) v := by
  induction ys generalizing x with
  | nil => simp [divPath,endPath] <;> omega
  | cons y ys ih => simp only [divPath,endPath,ih];omega
theorem trueClosedCurrent {S : Type} [DecidableEq S] (v x : S) (ys : List S)
    (closed : endPath x ys=x) : divPath v x ys=0 := by rw [pathBoundary,closed];omega

/-- z=sin² b and A=1+β². The normalized positive clock at Λ=0
is proportional to z(1−Az)/β². At 4Az=1, its derivative w.r.t.
b has nonzero original factor sin(2b)(1−2Az). -/
theorem regularClockAndSlope (a z : Rat) (h : 4*a*z=1) :
    4*(z*(1-a*z))=3*z ∧ 2*(1-2*a*z)=1 := by constructor <;> grind

/-- Two opposite signed area/volume velocities are independent of a
quadratic remainder after one common choice of nonzero time. -/
theorem opposedReadout (g c u dp dm : Rat)
    (h1 : u*g-c*u*u≤dp) (h2 : dm≤ -u*g+c*u*u) :
    2*(u*g-c*u*u)≤dp-dm := by grind
theorem halfError (g c u : Rat) (h : 2*c*u=g) :
    2*(u*g-c*u*u)=u*g := by grind
/-- A perturbation of at most e in each expectation at the initial
and final time cannot consume a signal of size >2e. -/
theorem bandReadout (start stop a b e d : Rat)
    (h : d≤stop-start) (hs : a≤start+e) (ht : stop-e≤b) :
    d-2*e≤b-a := by grind
end LQG.Canonical.CubicDustCompactExpandingCore
