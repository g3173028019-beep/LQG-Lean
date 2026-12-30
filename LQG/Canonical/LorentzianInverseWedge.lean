import LQG.Canonical.LorentzianVertex
import LQG.Canonical.EntireHalfSpinVolume
/-! Assanioussi–Lewandowski–Mäkinen (arXiv:1506.00299v1, IV.12–16):
the graph-preserving vertex correction with a square root of inverse volume
on *each* side of the flux length numerator, followed by the deficit.
ν=0 is not divided out; the spectral prescription kills that block. -/
namespace LQG.Canonical.WedgeDynamics
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.HalfSpinActual
open LQG.Geometry.WedgeFlux LQG.Geometry.AngleSpectral
open LQG.Geometry.PauliGrasp (Axis)
open scoped MatrixOrder ComplexOrder
def invRoot (V:Mat B):Mat B:=cfc (fun x:ℝ=>Real.sqrt x⁻¹) V
def sandwiched (V:Mat B) (count:ℝ) (i j:Fin 4):Mat B:=
  invRoot V*Y i j*invRoot V*deficit count i j
def hLor (V:Mat B) (count:ℝ):Mat B:=∑i:Fin 4,∑j∈univ.erase i,sandwiched V count i j
theorem inv_eigen (V:Mat B) (hV:V.IsHermitian) {v:B→ℂ} {s:ℝ} (h:V*ᵥv=(s:ℂ) •v):
    invRoot V*ᵥv=(Real.sqrt s⁻¹:ℂ) •v:=by
  unfold invRoot;rw [hV.cfc_eq]
  exact LQG.Geometry.ALVolumeSpectral.function_on_eigen _ hV _ _ _ h
theorem deficit_gauss (count:ℝ) (i j:Fin 4) (v:B→ℂ) (hv:gauss leg v):
    gauss leg (deficit count i j*ᵥv):=by
  intro a
  simp only [deficit,LQG.Geometry.AngleSpectral.interior,sub_mulVec,smul_mulVec,one_mulVec,
    mulVec_sub,mulVec_smul,hv a,angle_gauss n i j v hv a,smul_zero,sub_zero]
theorem hands_gauss (i j:Fin 4) (hi:i≠j) (v:B→ℂ) (hv:gauss leg v):
    gauss leg (Y i j*ᵥv):=by
  intro a
  unfold Y
  rw [mulVec_mulVec,←((norm_commutes n i j hi a).cfc_real Real.sqrt).eq,←mulVec_mulVec,hv a,mulVec_zero]
theorem ordered_action (V:Mat B) (hV:V.IsHermitian) (ν:ℝ) (hν:0≤ν)
    (eig:∀{v:B→ℂ},gauss leg v→V*ᵥv=(ν:ℂ) •v)
    (count:ℝ) (i j:Fin 4) (hi:i≠j) {w:B→ℂ} (hw:gauss leg w):
    sandwiched V count i j*ᵥw=((ν⁻¹:ℝ):ℂ) •(wedge count i j*ᵥw):=by
  have hm:=deficit_gauss count i j w hw
  have hp:=hands_gauss i j hi _ hm
  simp only [sandwiched,wedge,←mulVec_mulVec,inv_eigen V hV (eig hm),mulVec_smul,
    inv_eigen V hV (eig hp),smul_smul,←Complex.ofReal_mul,Real.mul_self_sqrt (inv_nonneg.mpr hν)]
theorem ordered_node (V:Mat B) (hV:V.IsHermitian) (ν:ℝ) (hν:0≤ν)
    (eig:∀{v:B→ℂ},gauss leg v→V*ᵥv=(ν:ℂ) •v)
    (count:ℝ) {w:B→ℂ} (hw:gauss leg w):
    hLor V count*ᵥw=((coefficient count/ν:ℝ):ℂ) •w:=by
  unfold hLor;rw [Matrix.sum_mulVec];simp only [Matrix.sum_mulVec]
  calc
    _=∑i:Fin 4,∑j∈univ.erase i,((ν⁻¹:ℝ):ℂ) •(wedge count i j*ᵥw):=by
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j hj
      exact ordered_action V hV ν hν eig count i j (mem_erase.mp hj).1.symm hw
    _=((ν⁻¹:ℝ):ℂ) •(operator count*ᵥw):=by simp only [operator,Matrix.sum_mulVec,←Finset.smul_sum]
    _=_:=by rw [four_node count w hw,smul_smul];congr 1;push_cast;ring
#print axioms ordered_action
#print axioms ordered_node
end
end LQG.Canonical.WedgeDynamics
