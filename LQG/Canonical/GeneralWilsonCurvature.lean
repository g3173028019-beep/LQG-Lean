import LQG.Canonical.TwoRouteHolonomy

/-! Curvature from general smooth SU(2) edge transports. For arbitrary
inhomogeneous, noncommuting fields there is no substitution of an exponential
of a constant connection: the hypotheses are the ordinary along-edge transport
ODEs and the unit initial conditions, plus differentiability in the transverse
base point. The curvature does not appear among the hypotheses. -/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph Matrix
noncomputable section

structure EdgePair where
  h : UField
  v : UField
  smooth_h : SmoothM (mat h)
  smooth_v : SmoothM (mat v)
  h0 : ∀ t, h (0,t)=1
  v0 : ∀ s, v (s,0)=1

def eastNorth (E : EdgePair) : UField := fun p=>E.h (p.1,0)*E.v p
def northEast (E : EdgePair) : UField := fun p=>E.v (0,p.2)*E.h p
def box (E : EdgePair) : UField := comparison (eastNorth E) (northEast E)

def curvature2 (Ax Ay : MField) (p : Plane) : M2 :=
  mx Ay p - my Ax p + (Ax p*Ay p-Ay p*Ax p)

private theorem east_smooth (E : EdgePair) : SmoothM (mat (eastNorth E)) :=
  smooth_mul (smooth_comp E.smooth_h (p:=fun u=>(u.1,0)) (by fun_prop)) E.smooth_v

private theorem north_smooth (E : EdgePair) : SmoothM (mat (northEast E)) :=
  smooth_mul (smooth_comp E.smooth_v (p:=fun u=>(0,u.2)) (by fun_prop)) E.smooth_h

private theorem east_y (E : EdgePair) (Ay : MField)
    (hy : ∀ s, my (mat E.v) (s,0)=Ay (s,0)) (s : ℝ) :
    my (mat (eastNorth E)) (s,0) = mat E.h (s,0)*Ay (s,0) := by
  ext i j
  change deriv (fun t => (mat E.h (s,0)*mat E.v (s,t)) i j) 0 = _
  simpa only [zero_mul,zero_add,hy] using
    (jet_mul (jet_const (mat E.h (s,0)) 0) (jet_y E.smooth_v (s,0)) i j).deriv

private theorem north_x (E : EdgePair) (Ax : MField)
    (hx : ∀ t, mx (mat E.h) (0,t)=Ax (0,t)) (t : ℝ) :
    mx (mat (northEast E)) (0,t) = mat E.v (0,t)*Ax (0,t) := by
  ext i j
  change deriv (fun s => (mat E.v (0,t)*mat E.h (s,t)) i j) 0 = _
  simpa only [zero_mul,zero_add,hx] using
    (jet_mul (jet_const (mat E.v (0,t)) 0) (jet_x E.smooth_h (0,t)) i j).deriv

/-- Only the initial velocity of each family at the moving base point is
needed. C² is used to interchange the two actual derivatives of the return
route. The connection itself only needs these two transverse derivatives. -/
theorem box_initial_curvature (E : EdgePair) (Ax Ay : MField)
    (hx : ∀ t, mx (mat E.h) (0,t)=Ax (0,t)) (hy : ∀ s, my (mat E.v) (s,0)=Ay (s,0))
    (hAx : jet (fun t=>Ax (0,t)) (my Ax (0,0)) 0)
    (hAy : jet (fun s=>Ay (s,0)) (mx Ay (0,0)) 0) :
    jet (fun s=> my (mat (box E)) (s,0)) (curvature2 Ax Ay (0,0)) 0 := by
  have H0 : mat E.h (0,0)=1 := by simp [mat,E.h0]
  have V0 : mat E.v (0,0)=1 := by simp [mat,E.v0]
  have a:=jet_x E.smooth_h (0,0)
  have b:=jet_y E.smooth_v (0,0)
  rw [hx] at a; rw [hy] at b
  have P := jet_mul a hAy
  have Q := jet_mul b hAx
  simp only [H0,one_mul] at P
  simp only [V0,one_mul] at Q
  have dP : jet (fun s=>my (mat (eastNorth E)) (s,0)) (Ax (0,0)*Ay (0,0)+mx Ay (0,0)) 0 := by
    simp_rw [east_y E Ay hy]; exact P
  have q : my (mx (mat (northEast E))) (0,0)=Ay (0,0)*Ax (0,0)+my Ax (0,0) := by
    ext i j; change deriv (fun t=>mx (mat (northEast E)) (0,t) i j) 0=_
    simp_rw [north_x E Ax hx]; exact (Q i j).deriv
  have dQ := smooth_mixed (mat (northEast E)) (north_smooth E) (0,0)
  rw [q] at dQ
  have hh := mixed_two_routes (eastNorth E) (northEast E) (east_smooth E) (north_smooth E)
    (fun s=> by simp [eastNorth,northEast,E.h0,E.v0])
    (fun t=> by simp [eastNorth,northEast,E.h0,E.v0]) _ _ dP dQ
  simp only [northEast,E.v0,E.h0,one_mul,inv_one,OneMemClass.coe_one,mul_one] at hh
  convert hh using 1
  · rfl
  unfold curvature2; abel

/-- Any given C² horizontal/vertical solution of the usual ordinary transport
equations has the full Barbero matrix curvature as the true mixed derivative
of its rectangular holonomy. This does not assert existence on all of a
principal bundle or for distributional generalized connections. -/
theorem box_from_edge_odes (E : EdgePair) (Ax Ay : MField)
    (H : ∀ p, mx (mat E.h) p = mat E.h p * Ax p)
    (V : ∀ p, my (mat E.v) p = mat E.v p * Ay p)
    (hAx : jet (fun t=>Ax (0,t)) (my Ax (0,0)) 0)
    (hAy : jet (fun s=>Ay (s,0)) (mx Ay (0,0)) 0) (i j : Fin 2) :
    HasDerivAt (fun s => deriv (fun t => (box E (s,t)).val i j) 0) (curvature2 Ax Ay (0,0) i j) 0 := by
  exact box_initial_curvature E Ax Ay (fun t=>by simpa [mat,E.h0] using H (0,t))
    (fun s=> by simpa [mat,E.v0] using V (s,0)) hAx hAy i j

#print axioms box_initial_curvature
#print axioms box_from_edge_odes
end
end LQG.Canonical.Plaquette
