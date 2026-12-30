import LQG.Canonical.JointFirstLayer
import LQG.Canonical.SpecialLoopOrientation
import LQG.Canonical.LorentzianVertexSign
/-! AALM (III.99,102,103): one incident column with all transverse
wedges and opposite orientation assigned the inverse of the same loop.
Exact old-to-old matrix element AND full first-layer squared norm.
These are on a fixed refinement before vertex averaging, not a
diagonalization of the square root on the vertex Hilbert space. -/
namespace LQG.Canonical.SpecialLoop
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph
open LQG.Geometry.HalfSpinActual LQG.Geometry.ALFinite
open LQG.Canonical.WedgeDynamics (leg operator coefficient four_node incidence_sign)
def rweight (β κ₂:ℝ):ℝ:=(1+β^2)*κ₂/2
def diagonalBlock (β κ₂ count:ℝ):Mat B:=(rweight β κ₂:ℂ) •operator count
def rayleigh (β κ₂ count:ℝ):ℝ:=rweight β κ₂*coefficient count
def transition (β κ₁ κ₂ count:ℝ) (w:B→ℂ):Ω→B→ℂ:=vertex (diagonalBlock β κ₂ count) (2*(κ₁:ℂ)) w
def parent (w:B→ℂ):Ω→B→ℂ:=vertex 1 0 w
theorem transition_formula (β κ₁ κ₂ count:ℝ) (w:B→ℂ) (g:Ω) (p:B):
    transition β κ₁ κ₂ count w g p=(diagonalBlock β κ₂ count*ᵥw) p+
    ∑d:Fin 6,(κ₁:ℂ)*(grow (wi d) (wj d) w (g d) p+grow (wj d) (wi d) w (g d)⁻¹ p):=by
  simp only [transition,vertex,wave,combination,Fintype.sum_option,modes,basis,mul_one,
    Fintype.sum_prod_type,letter,Pi.smul_apply,smul_eq_mul,opposite_routing _ _ (distinctEnds _)]
  apply congrArg (fun z:ℂ=>(diagonalBlock β κ₂ count*ᵥw) p+z)
  apply sum_congr rfl;intro d _
  simp only [grow,synth,←Finset.sum_add_distrib,Finset.mul_sum]
  apply sum_congr rfl;intro k _;ring
theorem diagonal_actual (β κ₂ count:ℝ) (w:B→ℂ) (hw:gauss leg w):
    diagonalBlock β κ₂ count*ᵥw=(rayleigh β κ₂ count:ℂ) •w:=by
  rw [diagonalBlock,smul_mulVec,four_node count w hw,smul_smul,rayleigh,Complex.ofReal_mul]
theorem old_matrix (β κ₁ κ₂ count:ℝ) (v w:B→ℂ) (hw:gauss leg w):
    graphGram (parent v) (transition β κ₁ κ₂ count w)=
      (rayleigh β κ₂ count:ℂ)*(star v ⬝ᵥw):=by
  rw [parent,transition,vacuum_matrix _ _ _ _ hw,diagonal_actual _ _ _ _ hw,dotProduct_smul,smul_eq_mul]
theorem total_norm (β κ₁ κ₂ count:ℝ) (v w:B→ℂ) (hv:gauss leg v) (hw:gauss leg w):
    graphGram (transition β κ₁ κ₂ count v) (transition β κ₁ κ₂ count w)=
      ((rayleigh β κ₂ count)^2+12*κ₁^2:ℝ)*(star v ⬝ᵥw):=by
  rw [transition,transition,total_gram _ _ _ _ _ _ hw,diagonal_actual _ _ _ _ hv,
    diagonal_actual _ _ _ _ hw,rescale_pair]
  push_cast; simp only [star_mul,Complex.star_def,Complex.conj_ofReal,map_ofNat];ring
theorem missing_variance (β κ₁ κ₂ count:ℝ) (v:B→ℂ) (hv:gauss leg v)
    (unit:star v ⬝ᵥv=1):
    graphGram (transition β κ₁ κ₂ count v) (transition β κ₁ κ₂ count v)-
      (graphGram (parent v) (transition β κ₁ κ₂ count v))^2=(12*κ₁^2:ℝ):=by
  rw [total_norm _ _ _ _ _ _ hv hv,old_matrix _ _ _ _ _ _ hv,unit]
  push_cast;ring
theorem negative_parent (β κ₁ κ₂:ℝ) (hp:0<κ₂) (c:ℕ) (hc:9≤c) (w:B→ℂ)
    (hw:gauss leg w) (unit:star w ⬝ᵥw=1):
    (graphGram (parent w) (transition β κ₁ κ₂ c w)).re<0:=by
  rw [old_matrix _ _ _ _ _ _ hw,unit,mul_one,Complex.ofReal_re]
  exact mul_neg_of_pos_of_neg (by unfold rweight;positivity) ((incidence_sign c (by omega)).2.mpr hc)
#print axioms transition_formula
#print axioms old_matrix
#print axioms total_norm
#print axioms missing_variance
#print axioms negative_parent
end
end LQG.Canonical.SpecialLoop
