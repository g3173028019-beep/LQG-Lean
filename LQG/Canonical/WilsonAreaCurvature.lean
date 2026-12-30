import LQG.Canonical.GeneralWilsonCurvature
import LQG.Canonical.AreaQuotient
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-! Genuine joint (h□−I)/area limit for arbitrary smooth coordinate transports.
The answer is the independent, oriented Ashtekar–Barbero curvature in su(2),
not a definition of curvature by plaquettes. -/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph Matrix Filter Topology
noncomputable section

def patch (x : V3) (a b : Coord) (p : Plane) : V3 :=
  x + p.1 • Pi.single a 1 + p.2 • Pi.single b 1

def patchComponent (A : Form1) (x : V3) (a b c : Coord) : MField :=
  fun p=>hat (A c (patch x a b p))

private def hatEntry (i j : Fin 2) : V3→L[ℝ]ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => hat v i j
      map_add' := fun _ _=>congrFun (congrFun (hat_add _ _) i) j
      map_smul' := fun r v=>congrFun (congrFun (hat_smul r v) i) j }

private theorem dAlong (A : Form1) (x : V3) (a c : Coord) (reg : RegularIn (A c) x a) :
    jet (fun t=>hat (A c (coordLine x a t))) (hat (dCoord (A c) x a)) 0 := by
  have h : HasDerivAt (fun t=> A c (coordLine x a t)) (dCoord (A c) x a) 0 :=
    hasDerivAt_pi.2 fun i=> (reg i).hasDerivAt
  intro i j
  exact (hatEntry i j).hasFDerivAt.comp_hasDerivAt 0 h

private theorem patch_x (A : Form1) (x : V3) (a b c : Coord) (reg : RegularIn (A c) x a) :
    jet (fun s=>patchComponent A x a b c (s,0)) (hat (dCoord (A c) x a)) 0 := by
  simpa [patchComponent,patch,coordLine] using dAlong A x a c reg

private theorem patch_y (A : Form1) (x : V3) (a b c : Coord) (reg : RegularIn (A c) x b) :
    jet (fun t=>patchComponent A x a b c (0,t)) (hat (dCoord (A c) x b)) 0 := by
  simpa [patchComponent,patch,coordLine] using dAlong A x b c reg

theorem hat_sub (u v : V3) : hat (u-v)=hat u-hat v := by
  have h : hat (-v) = -hat v := by simpa using hat_smul (-1) v
  rw [sub_eq_add_neg,hat_add,h,sub_eq_add_neg]

private theorem box_smooth (E : EdgePair) : SmoothM (mat (box E)) := by
  have h : SmoothM (mat (eastNorth E)) :=
    smooth_mul (smooth_comp E.smooth_h (p:=fun u=>(u.1,0)) (by fun_prop)) E.smooth_v
  have v : SmoothM (mat (northEast E)) :=
    smooth_mul (smooth_comp E.smooth_v (p:=fun u=>(0,u.2)) (by fun_prop)) E.smooth_h
  exact smooth_mul h (smooth_inverse (northEast E) v)

/-- Full matrix convergence with independent signed edge lengths, through
nonzero area. No ratio bound, fixed direction, or simultaneous δ=ε assumption. -/
theorem actual_wilson_area (E : EdgePair) (Ax Ay : MField)
    (H : ∀ p, mx (mat E.h) p = mat E.h p * Ax p)
    (V : ∀ p, my (mat E.v) p = mat E.v p * Ay p)
    (hAx : jet (fun t=>Ax (0,t)) (my Ax (0,0)) 0)
    (hAy : jet (fun s=>Ay (s,0)) (mx Ay (0,0)) 0) :
    Tendsto (areaQuotient (mat (box E))) (𝓝[nonzeroArea] (0,0)) (𝓝 (curvature2 Ax Ay (0,0))) := by
  have hK := box_from_edge_odes E Ax Ay H V hAx hAy
  have x (s : ℝ) : mat (box E) (s,0)=1 := by simp [mat,box,comparison,eastNorth,northEast,E.v0]
  have y (t : ℝ) : mat (box E) (0,t)=1 := by simp [mat,box,comparison,eastNorth,northEast,E.h0]
  exact tendsto_pi_nhds.2 fun i=>tendsto_pi_nhds.2 fun j=>
    entry_complex_limit _ (box_smooth E) _ hK x y i j

theorem patch_curvature_area (E : EdgePair) (A : Form1) (x : V3) (a b : Coord)
    (rA : ChartRegular A x)
    (H : ∀ p, mx (mat E.h) p = mat E.h p * patchComponent A x a b a p)
    (V : ∀ p, my (mat E.v) p = mat E.v p * patchComponent A x a b b p) :
    Tendsto (areaQuotient (mat (box E))) (𝓝[nonzeroArea] (0,0)) (𝓝 (hat (curvature A x a b))) := by
  let X:=patchComponent A x a b a
  let Y:=patchComponent A x a b b
  have dx:=patch_x A x a b b (rA a b)
  have dy:=patch_y A x a b a (rA b a)
  have hx : mx Y (0,0) = hat (dCoord (A b) x a) := by ext i j; exact (dx i j).deriv
  have hy : my X (0,0) = hat (dCoord (A a) x b) := by ext i j; exact (dy i j).deriv
  have d : curvature2 X Y (0,0) = hat (curvature A x a b) := by
    rw [curvature2,hx,hy,curvature,hat_add,hat_sub,hat_cross]
    simp [X,Y,patchComponent,patch]
  rw [←d]
  exact actual_wilson_area E X Y H V (hy.symm ▸ dy) (hx.symm ▸ dx)

#print axioms actual_wilson_area
#print axioms patch_curvature_area
end
end LQG.Canonical.Plaquette
