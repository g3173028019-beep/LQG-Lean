import LQG.Canonical.LorentzianWedge
import LQG.Canonical.WedgeGaussSum
/-! Exact all-wedge action on the full four-half-spin Gauss intertwiner.
The common positive cell incidence count is left variable.  Eqs III.99
and III.108 of arXiv:1504.02068 use ordered wedges and κ₂(v)/2; the
latter common prefactor is suppressed. No replacement of incompatible
angle operators by jointly measured classical data enters the proof. -/
namespace LQG.Canonical.WedgeDynamics
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite LQG.Geometry.HalfSpinActual
def operator (count:ℝ):Mat B:=∑i:Fin 4,∑j∈univ.erase i,wedge count i j
def coefficient (count:ℝ):ℝ:=6*(antisym count+symmVal count)
theorem branch_eigen (i j:Fin 4) (hi:i≠j) (w:B→ℂ):
    D i j*ᵥsector (-1) i j w=((-3/4:ℝ):ℂ) •sector (-1) i j w ∧
    D i j*ᵥsector 1 i j w=((1/4:ℝ):ℂ) •sector 1 i j w:=by
  constructor
  · convert D_sector (-1) (by norm_num) i j hi w using 1 <;> norm_num
  · convert D_sector 1 (by norm_num) i j hi w using 1 <;> norm_num
theorem resolve (count:ℝ) (i j:Fin 4) (hi:i≠j) (w:B→ℂ):
    wedge count i j*ᵥw=(antisym count:ℂ) •sector (-1) i j w+
      (symmVal count:ℂ) •sector 1 i j w:=by
  obtain ⟨m,p⟩:=branch_eigen i j hi w
  have M:=actual_wedge count i j hi _ _ m
  have P:=actual_wedge count i j hi _ _ p
  rw [(values count).1] at M;rw [(values count).2] at P
  calc
    _=wedge count i j*ᵥ(sector (-1) i j w+sector 1 i j w):=by rw [split]
    _=_:=by rw [mulVec_add,M,P]
theorem four_node (count:ℝ) (w:B→ℂ) (hw:gauss leg w):
    operator count*ᵥw=(coefficient count:ℂ) •w:=by
  rw [operator,Matrix.sum_mulVec];simp only [Matrix.sum_mulVec]
  calc
    _=∑i:Fin 4,∑j∈univ.erase i,((antisym count:ℂ) •sector (-1) i j w+
          (symmVal count:ℂ) •sector 1 i j w):=by
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j hj
      exact resolve count i j (mem_erase.mp hj).1.symm w
    _=_:=by
      simp only [sum_add_distrib,←Finset.smul_sum,(all_sectors w hw).1,(all_sectors w hw).2,
        smul_smul,←add_smul]
      congr 1;push_cast [coefficient];ring
#print axioms resolve
#print axioms four_node
end
end LQG.Canonical.WedgeDynamics
