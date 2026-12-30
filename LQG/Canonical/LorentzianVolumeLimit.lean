import LQG.Canonical.LorentzianInverseWedge
/-! Actual matrix Tikhonov resolvent (IV.16 of arXiv:1506.00299),
not an assumed inverse or a formal scalar substitution. Applies equally
to zero eigenvalues and to every positive volume eigenspace. -/
namespace LQG.Canonical.WedgeDynamics
noncomputable section
open Matrix Filter Topology LQG.Geometry.ALFinite LQG.Geometry.HalfSpinActual
open scoped MatrixOrder ComplexOrder
variable {I:Type} [Fintype I] [DecidableEq I]
def shiftV (V:Mat I) (t ell:ℝ):Mat I:=V*V+((t^2*ell^6:ℝ):ℂ) •1
def trueReg (V:Mat I) (t ell:ℝ):Mat I:=(shiftV V t ell)⁻¹*V
theorem shift_positive (V:Mat I) (hV:V.IsHermitian) {t ell:ℝ} (ht:0<t) (he:0<ell):
    (shiftV V t ell).PosDef:=by
  have h1:(V*V).PosSemidef:=by simpa only [hV.eq] using posSemidef_conjTranspose_mul_self V
  have h:0<((t^2*ell^6:ℝ):ℂ):=Complex.zero_lt_real.mpr (by positivity)
  exact Matrix.PosDef.posSemidef_add h1 (Matrix.PosDef.one.smul h)
theorem resolvent_eigen (V:Mat I) (hV:V.IsHermitian) {t ell:ℝ} (ht:0<t) (he:0<ell)
    (w:I→ℂ) (r:ℝ) (hw:V*ᵥw=(r:ℂ) •w):
    trueReg V t ell*ᵥw=((r/(r^2+t^2*ell^6):ℝ):ℂ) •w:=by
  have hpos:0<r^2+t^2*ell^6:=by positivity
  have hshift:shiftV V t ell*ᵥw=((r^2+t^2*ell^6:ℝ):ℂ) •w:=by
    simp only [shiftV,add_mulVec,smul_mulVec,one_mulVec,←mulVec_mulVec,hw,mulVec_smul,smul_smul,←add_smul]
    congr 1;push_cast;ring
  let k:ℂ:=(r/(r^2+t^2*ell^6):ℝ)
  have hpre:shiftV V t ell*ᵥ(k •w)=V*ᵥw:=by
    rw [mulVec_smul,hshift,hw,smul_smul];congr 1
    change ((r/(r^2+t^2*ell^6):ℝ):ℂ)*((r^2+t^2*ell^6:ℝ):ℂ)=(r:ℂ)
    rw [←Complex.ofReal_mul,div_mul_cancel₀ _ hpos.ne']
  rw [trueReg,←mulVec_mulVec,←hpre,mulVec_mulVec,
    nonsing_inv_mul _ ((shiftV V t ell).isUnit_iff_isUnit_det.mp (shift_positive V hV ht he).isUnit),one_mulVec]
theorem scalar_reg_limit (ell r:ℝ):
    Tendsto (fun t:ℝ=>r/(r^2+t^2*ell^6)) (𝓝[>] 0) (𝓝 r⁻¹):=by
  by_cases hr:r=0
  · subst r;simpa using (tendsto_const_nhds (x:=0):Tendsto (fun _:ℝ=>(0:ℝ)) (𝓝[>] 0) (𝓝 0))
  · have hc:ContinuousAt (fun t:ℝ=>r/(r^2+t^2*ell^6)) 0:=by fun_prop (disch:=simp [hr])
    have hh:r/(r^2+(0:ℝ)^2*ell^6)=r⁻¹:=by field_simp [hr];ring
    rw [←hh];exact hc.tendsto.mono_left nhdsWithin_le_nhds
theorem true_limit (V:Mat I) (hV:V.IsHermitian) {ell:ℝ} (he:0<ell) (w:I→ℂ) (r:ℝ)
    (hw:V*ᵥw=(r:ℂ) •w):
    Tendsto (fun t=>trueReg V t ell*ᵥw) (𝓝[>] 0) (𝓝 (((r⁻¹:ℝ):ℂ) •w)):=by
  have h:=Complex.continuous_ofReal.continuousAt.tendsto.comp (scalar_reg_limit ell r)
  have hh:Tendsto (fun t:ℝ=>((r/(r^2+t^2*ell^6):ℝ):ℂ) •w) (𝓝[>] 0) (𝓝 (((r⁻¹:ℝ):ℂ) •w)):=h.smul_const _
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (resolvent_eigen V hV ht he w r hw).symm
#print axioms shift_positive
#print axioms true_limit
end
end LQG.Canonical.WedgeDynamics
