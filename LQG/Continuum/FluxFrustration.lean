import LQG.Continuum.TwistGap
import LQG.Continuum.RectangleError
/-! Stability of the Pfaffian obstruction. A nonorthogonal measured
sector in an s^4 periodic lattice requires errors of order at least
s⁻² in the closest-center plaquette holonomies. The universal constant
comes from four compact actual Wilson lines, not a volume-dependent
regularity assumption. -/
noncomputable section
open scoped BigOperators
namespace LQG.Continuum.Sheet.Twist
open LQG.Kinematics.Graph LQG.Continuum.Cube
def label {l:ℕ} (U:Assignment l):Label:=fun p=>flux U (planes p).1 (planes p).2
def faceError {l:ℕ} (U:Assignment l) (x:Lattice l) (i j:Dir):ℝ:=
  opdist (evaluate U x i j) (phase (bitFace U x i j))
theorem observed_label {l:ℕ} (U:Assignment l):obstruction (label U)=fluxPf U:=rfl

theorem measured_cycle_error {l:ℕ} (U:Assignment l) (i j:Dir) {r:ℝ}
    (h:∀x,faceError U x i j ≤ r):
    opdist (basedCycle U i*basedCycle U j) (phase (flux U i j)*(basedCycle U j*basedCycle U i))
      ≤ ((l:ℝ)+1)^2*r:=by
  let H:=fun x y:ℕ=>U (grid l i j x y) i
  let V:=fun x y:ℕ=>U (grid l i j x y) j
  let b:=fun x y:ℕ=>bitFace U (grid l i j x y) i j
  have he (x y:ℕ):opdist (H x y*V (x+1) y) (phase (b x y)*(V x y*H x (y+1))) ≤ r:=by
    let z:=grid l i j x y
    dsimp [H,V,b];rw [grid_x,grid_y]
    have hh:=error_right (evaluate U z i j) (phase (bitFace U z i j)) (U z j*U (next z j) i)
    rw [show evaluate U z i j*(U z j*U (next z j) i)=U z i*U (next z i) j by unfold evaluate square;group] at hh
    exact hh.le.trans (h z)
  have hH:(H · (l+1))=(H · 0):=by funext x;simp [H,grid]
  have hV:V (l+1)=V 0:=by ext y;simp [V,grid]
  have hs:=rectangle_error he (l+1) (l+1)
  rw [hH,hV] at hs
  simpa [H,V,b,flux,grid,basedCycle,pow_two] using hs

theorem uniform_flux_gap:∃κ:ℝ,0<κ ∧ ∀(l:ℕ) (U:Assignment l) (r:ℝ),
    fluxPf U≠0 → (∀x i j,i<j→faceError U x i j ≤ r) → κ ≤ 6*((l:ℝ)+1)^2*r:=by
  obtain ⟨κ,hp,hκ⟩:=uniform_frustration
  refine ⟨κ,hp,?_⟩;intro l U r hx h
  have oriented (p:Fin 6):(planes p).1 < (planes p).2:=by decide +revert
  have he (p:Fin 6):residual (label U) (basedCycle U) p ≤ ((l:ℝ)+1)^2*r:=
    measured_cycle_error U _ _ (fun x=>h x _ _ (oriented p))
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun p _=>he p)
  have hbad:obstruction (label U)≠0:=hx
  exact (hκ (label U) hbad (basedCycle U)).trans (sum.trans_eq (by simp;ring))
#print axioms measured_cycle_error
#print axioms uniform_flux_gap
end LQG.Continuum.Sheet.Twist
