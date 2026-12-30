import LQG.Kinematics.SurfaceChargeCircle
/-! Fourier projection of the complete circle orbit supplies a dense span
of genuine global surface-flux eigenstates. A scalar matrix coefficient
vanishing in every Fourier grade is identically zero, including at the
identity, not merely zero for a.e. angular parameter. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Charge
open MeasureTheory SpinAxis
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable (n:Plane) (d:Point→Direction)

def grade (m:ℤ) : Submodule ℂ GlobalH where
  carrier:={v|∀ t:T,A n d t v=phase m t • v}
  zero_mem' t:=by simp
  add_mem' {v w} hv hw t:=by rw [map_add,hv,hw,smul_add]
  smul_mem' c v hv t:=by rw [map_smul,hv,smul_comm]
theorem grade_closed (m:ℤ) : IsClosed (grade n d m:Set GlobalH) := by
  have eq : (grade n d m:Set GlobalH)=⋂ t:T,{v:GlobalH | A n d t v=phase m t • v} := by ext; simp [grade]
  rw [eq]; exact isClosed_iInter (fun t=>isClosed_eq (A n d t).continuous (by fun_prop))
instance grade_complete (m:ℤ) : CompleteSpace (grade n d m) := (grade_closed n d m).completeSpace_coe

theorem continuous_unique (f:C(T,ℂ)) (hz:∀m,AddCircle.fourierCoeff f m=0) : f=0 := by
  let v:=ContinuousMap.toLp 2 haar ℂ f
  have e:=ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) haar f
  have zero : AddCircle.fourierBasis.repr v=0 := by
    ext m
    change AddCircle.fourierBasis.repr v m=0
    rw [AddCircle.fourierBasis_repr,AddCircle.fourierCoeff_congr_ae e,hz]
  have h0 : v=0 := AddCircle.fourierBasis.repr.injective (zero.trans (map_zero _).symm)
  exact (ContinuousMap.toLp_injective (p:=2) (𝕜:=ℂ) haar) (h0.trans (map_zero _).symm)

theorem detects (v:GlobalH) (hz:∀m,inner ℂ v (component n d m v)=0) : v=0 := by
  let f:C(T,ℂ):=⟨fun t=>inner ℂ v (A n d t v),continuous_const.inner (orbit_cont n d v)⟩
  have coeff (m:ℤ) : AddCircle.fourierCoeff f m=0 := by
    let Z:=innerSL ℂ v
    have integrable : Integrable (fun t:T=>phase (-m) t • A n d t v) haar :=
      ((phase (-m)).continuous.smul (orbit_cont n d v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have L:=Z.integral_comp_comm integrable
    change (∫t:T,inner ℂ v (phase (-m) t • A n d t v) ∂haar)=inner ℂ v (component n d m v) at L
    simp only [inner_smul_right,hz m] at L
    exact L
  have hh:=congrArg (fun F:C(T,ℂ)=>F 0) (continuous_unique f coeff)
  change inner ℂ v (A n d 0 v)=0 at hh
  rwa [A_zero,inner_self_eq_zero] at hh

theorem grades_total : (⨆ m:ℤ,grade n d m).topologicalClosure=⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]; apply eq_bot_iff.mpr
  intro v hv
  apply detects n d v
  intro m
  exact inner_eq_zero_symm.mp (hv _ (le_iSup (grade n d) m (component_eigen n d m · v)))

theorem distinct_phase {m k:ℤ} (ne:m≠k) : ∃ t:T,phase m t≠phase k t := by
  by_contra! h
  have eq : phase m=phase k := ContinuousMap.ext h
  have eq2 : @AddCircle.fourierLp period _ 2 _ m=AddCircle.fourierLp 2 k :=
    congrArg (ContinuousMap.toLp 2 haar ℂ) eq
  exact ne (AddCircle.orthonormal_fourier.linearIndependent.injective eq2)

theorem orthogonal_grades {m k:ℤ} (ne:m≠k) (x:grade n d m) (y:grade n d k) : inner ℂ x.val y.val=0 := by
  obtain ⟨t,ht⟩:=distinct_phase ne
  have eq:=(A n d t).inner_map_map x.val y.val
  rw [x.property t,y.property t,inner_smul_left,inner_smul_right] at eq
  have uu : phase m t*star (phase m t)=1 := by
    change phase m t * (starRingEnd ℂ (phase m t))=1
    simpa only [phase,AddCircle.fourier_neg,Complex.star_def] using unphase m t
  by_contra nz
  have hh : (starRingEnd ℂ (phase m t))*phase k t=1 :=
    mul_right_cancel₀ nz (by rw [mul_assoc]; simpa [mul_assoc] using eq)
  have eqmk : phase m t=phase k t := by
    calc _ = phase m t*(star (phase m t)*phase k t) := by rw [show star (phase m t)*phase k t=1 from hh,mul_one]
         _ = _ := by rw [←mul_assoc,uu,one_mul]
  exact ht eqmk

#print axioms grades_total
#print axioms orthogonal_grades
end LQG.Kinematics.Graph.PL.Surface.Charge
