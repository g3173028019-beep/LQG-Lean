import LQG.Kinematics.SpinFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Actual compact SU(2) carrier L² basis and exact right torus
weight of every genuine spin matrix column. This is the compact
carrier used in the principal-series homogeneous realization. -/
noncomputable section
namespace LQG.SpinFoam.CompactCarrier
open MeasureTheory Matrix Complex
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open scoped Matrix InnerProductSpace
abbrev Hilbert := Lp ℂ 2 H
abbrev embedding : FunSpace→L[ℂ]Hilbert := ContinuousMap.toLp 2 H ℂ

def scale (s:Label) : ℂ := (Real.sqrt (s.twiceJ+1):ℝ)
def state (s:Label) : Hilbert := scale s • embedding (coefficientC s)

theorem scale_ne (s:Label) : scale s≠0 := by
  unfold scale
  exact_mod_cast (Real.sqrt_pos.2 (by positivity : (0:ℝ)<s.twiceJ+1)).ne'

theorem unscaled_inner (s t:Label) :
    inner ℂ (embedding (coefficientC s)) (embedding (coefficientC t))=
      if t=s then (t.twiceJ+1:ℂ)⁻¹ else 0 := by
  rw [L2.inner_def]
  calc
    _=∫ u,coefficient t u*star (coefficient s u) ∂H := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H (coefficientC s),
        ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H (coefficientC t)] with u hu hv
      change inner ℂ (embedding (coefficientC s) u) (embedding (coefficientC t) u)=_
      rw [hu,hv,RCLike.inner_apply]
      rfl
    _=_ := schur_label t s

theorem state_orthonormal : Orthonormal ℂ state := by
  rw [orthonormal_iff_ite]
  intro s t
  rw [state,state,inner_smul_left,inner_smul_right,unscaled_inner]
  by_cases h:s=t
  · subst t
    simp only [ite_true,eq_self_iff_true,scale,Complex.conj_ofReal]
    have hsq : (Real.sqrt (s.twiceJ+1:ℝ):ℂ)^2=(s.twiceJ+1:ℂ) := by
      exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ)≤s.twiceJ+1)
    have hne : (s.twiceJ+1:ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero s.twiceJ
    field_simp
    linear_combination hsq
  · simp [h,Ne.symm h]

theorem state_dense : ⊤≤(Submodule.span ℂ (Set.range state)).topologicalClosure := by
  let K := Submodule.span ℂ (Set.range state)
  have hs : spinSpan≤K.comap embedding.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro x ⟨s,rfl⟩
    change embedding (coefficientC s)∈K
    have hh : state s∈K := Submodule.subset_span ⟨s,rfl⟩
    have hp := K.smul_mem (scale s)⁻¹ hh
    simpa [state,smul_smul,scale_ne] using hp
  have hd : DenseRange (fun p:spinSpan=>embedding (p:FunSpace)) :=
    (ContinuousMap.toLp_denseRange (p:=2) ℂ H ℂ (by simp)).comp
      single_spin_dense.denseRange_subtypeVal embedding.continuous
  have hsub : Set.range (fun p:spinSpan=>embedding (p:FunSpace))⊆ (K:Set Hilbert) := by
    rintro _ ⟨p,rfl⟩
    exact hs p.property
  intro x _
  exact closure_mono hsub (hd x)

def pwBasis : HilbertBasis Label ℂ Hilbert := HilbertBasis.mk state_orthonormal state_dense
@[simp] theorem pwBasis_apply (s:Label) : pwBasis s=state s := congrFun (HilbertBasis.coe_mk _ _) s

def torusExp (θ:ℝ) : SU2 :=
  Lightlike.SU2.torus (Complex.exp (θ*Complex.I)) (by
    rw [Complex.star_def,←Complex.exp_conj,←Complex.exp_add]
    simp [Complex.conj_ofReal])

def charge (s:Label) : ℤ := (s.twiceJ:ℤ)-2*(s.tgt.val:ℤ)
def phase (n:ℤ) (θ:ℝ) : ℂ := Complex.exp (((n:ℝ)*θ:ℝ)*Complex.I)

theorem torus_rep (l:ℕ) (θ:ℝ) :
    D l (torusExp θ)=Matrix.diagonal (fun k:I l=>phase ((l:ℤ)-2*(k.val:ℤ)) θ) := by
  change Lightlike.SU2.spinMat l (torusExp θ).val=_
  rw [torusExp,Lightlike.SU2.spinMat_torus_exp]
  congr 1
  funext k
  simp only [phase,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]

theorem actual_column_equiv (s:Label) (θ:ℝ) (g:SU2) :
    coefficient s (g*torusExp θ)=phase (charge s) θ*coefficient s g := by
  unfold coefficient
  rw [Dmul,torus_rep,Matrix.mul_diagonal]
  exact mul_comm _ _

def rightT (θ:ℝ) : Hilbert→ₗᵢ[ℂ]Hilbert :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_right H (torusExp θ))

theorem actual_right_column (s:Label) (θ:ℝ) :
    rightT θ (embedding (coefficientC s))=phase (charge s) θ • embedding (coefficientC s) := by
  apply Lp.ext
  have h := Lp.coeFn_compMeasurePreserving (embedding (coefficientC s))
    (measurePreserving_mul_right H (torusExp θ))
  have A := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H (coefficientC s)
  have B := (measurePreserving_mul_right H (torusExp θ)).quasiMeasurePreserving.ae_eq_comp A
  have C := Lp.coeFn_smul (phase (charge s) θ) (embedding (coefficientC s))
  filter_upwards [h,B,A,C] with g hg hb ha hc
  change (Lp.compMeasurePreserving (fun x:SU2=>x*torusExp θ) (measurePreserving_mul_right H (torusExp θ)) (embedding (coefficientC s)) : Hilbert) g=_
  rw [hg,hb,hc]
  change coefficient s (g*torusExp θ)=phase (charge s) θ*(embedding (coefficientC s):Hilbert) g
  rw [ha]
  exact actual_column_equiv s θ g

theorem actual_right_state (s:Label) (θ:ℝ) :
    rightT θ (state s)=phase (charge s) θ • state s := by
  rw [state,map_smul,actual_right_column,smul_comm]

theorem phase_unit (n:ℤ) (θ:ℝ) : star (phase n θ)*phase n θ=1 := by
  unfold phase
  rw [Complex.star_def,←Complex.exp_conj,←Complex.exp_add]
  simp [Complex.conj_ofReal]

theorem charge_phase_injective (n m:ℤ) (h:∀ θ,phase n θ=phase m θ) : n=m := by
  by_contra hn
  have hnm : (n:ℝ)-(m:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  let θ := Real.pi/((n:ℝ)-(m:ℝ))
  have he := h θ
  have hOne : Complex.exp (((((n:ℝ)-(m:ℝ))*θ:ℝ):ℂ)*Complex.I)=1 := by
    rw [show (((((n:ℝ)-(m:ℝ))*θ:ℝ):ℂ)*Complex.I)=
      (((n:ℝ)*θ:ℝ):ℂ)*Complex.I-(((m:ℝ)*θ:ℝ):ℂ)*Complex.I by push_cast; ring,Complex.exp_sub]
    unfold phase at he
    rw [he,div_self (Complex.exp_ne_zero _)]
  have hπ : ((n:ℝ)-(m:ℝ))*θ=Real.pi := by unfold θ; field_simp
  rw [hπ,Complex.exp_pi_mul_I] at hOne
  norm_num at hOne

#print axioms pwBasis
#print axioms actual_column_equiv
#print axioms actual_right_state
#print axioms charge_phase_injective
end LQG.SpinFoam.CompactCarrier
