import LQG.Continuum.RectangleStokes
import LQG.Continuum.TwistPfaffian
import LQG.Continuum.FluxBarrier
/-! Actual periodic four-dimensional link assignments: apply the
nonabelian rectangle telescoping identity to six based coordinate tori.
There is no assumed independent choice of six cycle holonomies or a
choice of a constant representative in the necessity direction. -/
noncomputable section
namespace LQG.Continuum.Sheet.Twist
open LQG.Kinematics.Graph LQG.Continuum.Cube
def ray (l:ℕ) (i:Dir) (n:ℕ):Lattice l:=Pi.single i (n:Cycle l)
def grid (l:ℕ) (i j:Dir) (x y:ℕ):Lattice l:=ray l i x+ray l j y
@[simp] theorem ray_zero (l:ℕ) (i:Dir):ray l i 0=0:=by simp [ray]
@[simp] theorem ray_period (l:ℕ) (i:Dir):ray l i (l+1)=0:=by
  unfold ray;rw [ZMod.natCast_self];simp
theorem ray_succ (l:ℕ) (i:Dir) (n:ℕ):ray l i (n+1)=ray l i n+Pi.single i 1:=by
  ext k;by_cases hk:k=i
  · subst k;simp [ray]
  · simp [ray,Pi.single_eq_of_ne hk]
theorem grid_x (l:ℕ) (i j:Dir) (x y:ℕ):grid l i j (x+1) y=next (grid l i j x y) i:=by
  unfold grid next;rw [ray_succ];abel
theorem grid_y (l:ℕ) (i j:Dir) (x y:ℕ):grid l i j x (y+1)=next (grid l i j x y) j:=by
  unfold grid next;rw [ray_succ];abel

def basedCycle {l:ℕ} (U:Assignment l) (i:Dir):SU2:=walk (fun x=>U (ray l i x) i) (l+1)
def bitFace {l:ℕ} (U:Assignment l) (x:Lattice l) (i j:Dir):F:=bitCount (negative (evaluate U x i j))
def centeredLinks {l:ℕ} (U:Assignment l):Prop:=
  ∀x i j,evaluate U x i j=phase (bitFace U x i j)
def flux {l:ℕ} (U:Assignment l) (i j:Dir):F:=
  rectangleFlux (fun x y=>bitFace U (grid l i j x y) i j) (l+1) (l+1)

theorem based_cycle_flux {l:ℕ} {U:Assignment l} (hc:centeredLinks U) (i j:Dir):
    Rel (flux U i j) (basedCycle U i) (basedCycle U j):=by
  let H:=fun x y:ℕ=>U (grid l i j x y) i
  let V:=fun x y:ℕ=>U (grid l i j x y) j
  let b:=fun x y:ℕ=>bitFace U (grid l i j x y) i j
  have h (x y:ℕ):H x y*V (x+1) y=phase (b x y)*(V x y*H x (y+1)):=by
    dsimp [H,V,b];rw [grid_x,grid_y]
    apply mul_inv_eq_iff_eq_mul.mp
    exact hc _ _ _
  have hH (x:ℕ):H x (l+1)=H x 0:=by simp [H,grid]
  have hV:V (l+1)=V 0:=by ext y;simp [V,grid]
  have e:=periodic_rectangle h (l+1) (l+1) hH hV
  simpa [H,V,b,flux,grid,basedCycle] using e

def fluxPf {l:ℕ} (U:Assignment l):F:=pf (flux U 0 1) (flux U 0 2) (flux U 0 3)
  (flux U 1 2) (flux U 1 3) (flux U 2 3)
theorem periodic_twist_selection {l:ℕ} {U:Assignment l} (h:centeredLinks U):fluxPf U=0:=
  pfaffian_zero (based_cycle_flux h 0 1) (based_cycle_flux h 0 2) (based_cycle_flux h 0 3)
    (based_cycle_flux h 1 2) (based_cycle_flux h 1 3) (based_cycle_flux h 2 3)
#print axioms based_cycle_flux
#print axioms periodic_twist_selection
end LQG.Continuum.Sheet.Twist
