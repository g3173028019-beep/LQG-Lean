import LQG.Canonical.WedgeRecoupling
/-! True 12-term ALM/AALM curvature matrix on the complete four-half-spin
intertwiner space with arbitrary ordered (in particular symmetric)
incidence assignments. No symmetry assumption falsely freezes the node. -/
namespace LQG.Canonical.WedgeDynamics
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite LQG.Geometry.HalfSpinActual
open LQG.Canonical.CoarseTetra (pack)
abbrev Counts:=Fin 4→Fin 4→ℝ
def orderedSum (f:Counts):ℝ:=∑i:Fin 4,∑j∈univ.erase i,f i j
def irregular (c:Counts):Mat B:=∑i:Fin 4,∑j∈univ.erase i,wedge (c i j) i j
def centre (c:Counts):ℝ:=orderedSum (fun i j=>meanW (c i j))
def ra (c:Counts):ℝ:=orderedSum (fun i j=>contrast (c i j)*rowA i j)
def rb (c:Counts):ℝ:=orderedSum (fun i j=>contrast (c i j)*rowB i j)
def pencil (a r s u v:ℂ):B→ℂ:=pack ((a+s-r)*u-r*v) (-s*u+(a+r-s)*v)
theorem pencil_single (c:ℝ) (i j:Fin 4) (hi:i≠j) (u v:ℂ):
    wedge c i j*ᵥpack u v=pencil (meanW c) (contrast c*rowA i j) (contrast c*rowB i j) u v:=by
  rw [affine_action c i j hi,resolution_symmetry i j hi,linear_pack]
  unfold pencil;congr 1 <;>ring
theorem pack_scalar (a u v:ℂ):a •pack u v=pack (a*u) (a*v):=by
  simpa only [zero_smul,add_zero,zero_mul] using linear_pack a 0 u v 0 0
theorem pack_add (u v x y:ℂ):pack u v+pack x y=pack (u+x) (v+y):=by
  simpa only [one_smul,one_mul] using linear_pack 1 1 u v x y
theorem zero_pack:pack 0 0=0:=by funext p;simp [pack,LQG.Geometry.HalfSpinActual.toState,LQG.Geometry.PauliGrasp.sample,LQG.Geometry.TetraGrasp.pair]
theorem sum_pencil {J:Type} (ss:Finset J) (a r s:J→ℂ) (u v:ℂ):
    (∑j∈ss,pencil (a j) (r j) (s j) u v)=pencil (∑j∈ss,a j) (∑j∈ss,r j) (∑j∈ss,s j) u v:=by
  classical
  induction ss using Finset.induction_on with
  | empty=>simp [pencil,zero_pack]
  | @insert i t hi ih=>
    simp only [sum_insert hi]
    rw [ih];simp only [pencil,pack_add];congr 1 <;> ring
theorem irregular_action (c:Counts) (u v:ℂ):
    irregular c*ᵥpack u v=pencil (centre c) (ra c) (rb c) u v:=by
  simp only [irregular,Matrix.sum_mulVec]
  calc
    _=∑i:Fin 4,∑j∈univ.erase i,pencil (meanW (c i j))
          ((contrast (c i j):ℂ)*rowA i j) ((contrast (c i j):ℂ)*rowB i j) u v:=by
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j hj
      exact pencil_single (c i j) i j (mem_erase.mp hj).1.symm u v
    _=_:=by simp only [sum_pencil,centre,ra,rb,orderedSum,Complex.ofReal_sum,Complex.ofReal_mul]
def disc (r s:ℝ):ℝ:=r^2+s^2-r*s
theorem disc_norm (r s:ℝ):0≤disc r s ∧ (disc r s=0 ↔ r=0 ∧ s=0):=by
  have h:2*disc r s=r^2+s^2+(r-s)^2:=by unfold disc;ring
  constructor
  · nlinarith [sq_nonneg (r-s),sq_nonneg r,sq_nonneg s]
  constructor
  · intro hz;rw [hz] at h
    exact ⟨by nlinarith [sq_nonneg (r-s),sq_nonneg s],by nlinarith [sq_nonneg (r-s),sq_nonneg r]⟩
  · rintro ⟨rfl,rfl⟩;simp [disc]
#print axioms irregular_action
#print axioms disc_norm
end
end LQG.Canonical.WedgeDynamics
