import LQG.Canonical.SamuelEmbedding
import LQG.Canonical.LorentzBivector4
import LQG.Canonical.LegendreADM
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The oriented Minkowski unit normal generated (not supplied) by an
arbitrary regular spacelike 3-frame. Components of its unnormalized Hodge
normal are signed cubic minors. This works before choosing a graph gauge
or any orthonormal coordinates on the slice. -/
namespace LQG.Canonical.Hypersurface
open LQG.Canonical.Cartan4 Matrix
noncomputable section
abbrev Frame := Coord→V

def spatial (e:Frame) : M3 := Matrix.of fun i=>toSpace (e i)
def times (e:Frame) : V3 := fun i=>e i 0
def wspace (e:Frame) : V3 := (spatial e).adjugate *ᵥ times e
def raw (e:Frame) : V := ![(spatial e).det,wspace e 0,wspace e 1,wspace e 2]
def lapseSq (e:Frame) : ℝ := -eta (raw e) (raw e)
def normal (e:Frame) : V := (Real.sqrt (lapseSq e))⁻¹ • raw e
def metric (e:Frame) : M3 := Matrix.of (fun i j=>eta (e i) (e j))
def timeLike (e:Frame) := 0<lapseSq e

theorem orth_raw (e:Frame) (a:Coord) : eta (raw e) (e a)=0 := by
  have he : (spatial e)*ᵥ(wspace e)=(spatial e).det • times e := by
    rw [wspace,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
  have h:=congrFun he a
  simp [mulVec,dotProduct,Fin.sum_univ_three,spatial,toSpace,times] at h
  change -((spatial e).det*(e a 0))+(wspace e 0)*(e a 1)+(wspace e 1)*(e a 2)+(wspace e 2)*(e a 3)=0
  change (e a 1)*(wspace e 0)+(e a 2)*(wspace e 1)+(e a 3)*(wspace e 2)=(spatial e).det*e a 0 at h
  linarith only [h]

theorem orth (e:Frame) (a:Coord) : eta (normal e) (e a)=0 := by
  rw [normal,Samuel.eta_smul_l,orth_raw,mul_zero]

theorem unit (e:Frame) (h:timeLike e) : eta (normal e) (normal e) = -1 := by
  rw [normal,Samuel.eta_smul_l,Samuel.eta_smul_r]
  rw [show eta (raw e) (raw e)= -lapseSq e by simp [lapseSq]]
  have hs:=Real.sqrt_pos.2 h
  field_simp; nlinarith [Real.sq_sqrt h.le]

theorem raw_diff : Differentiable ℝ raw := by
  apply differentiable_pi.mpr; intro i; fin_cases i <;>
    simp [raw,spatial,wspace,toSpace,times,mulVec,dotProduct,Fin.sum_univ_three,
       Matrix.adjugate_fin_three,Matrix.det_fin_three] <;> fun_prop

theorem lapse_diff : Differentiable ℝ lapseSq := by
  have h (i:Idx) : Differentiable ℝ (fun e:Frame=>raw e i) := differentiable_pi.mp raw_diff i
  unfold lapseSq eta; fun_prop

theorem normal_diff {e:Frame} (h:timeLike e) : DifferentiableAt ℝ normal e :=
  (((lapse_diff e).sqrt h.ne').inv (Real.sqrt_pos.2 h).ne').smul (raw_diff e)

theorem region_open : IsOpen {e:Frame|timeLike e} := isOpen_lt continuous_const lapse_diff.continuous

#print axioms orth
#print axioms unit
#print axioms normal_diff
end
end LQG.Canonical.Hypersurface
