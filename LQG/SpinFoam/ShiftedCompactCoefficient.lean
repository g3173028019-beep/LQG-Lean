import LQG.SpinFoam.ShiftedPhysicalInsertion
import LQG.SpinFoam.MovingAngularHaarWindow
/-! One common Fresnel continuation gives the leading coefficient for
ALL fixed real face-label shifts. A complex smooth multiplier at a
stationary point can be pulled out only after the local remainder has
been estimated. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Set Finset MeasureTheory AngularTriangle.Projective.Resolved Filter Matrix Metric
open scoped ContDiff Topology
noncomputable section
variable (S:CriticalConfiguration)
attribute [local irreducible] bareLocal saddleMatrix insertion measureDensity spinFactors
lemma insertion_weight (γ:ℝ)(st:StationaryData (shiftLabel γ 0 S.D) S.D)(cov:RapidityCover S.D.frame):
    let p:=shiftLabel γ 0 S.D
    ∃a:ℂ,a≠0 ∧ a^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix S p)).det ∧ ∃r:ℝ,0<r ∧
    ∀χ:LieDomain→ℂ,ContDiff ℝ ∞ χ→HasCompactSupport χ→tsupport χ⊆closedBall 0 r→χ 0=1→
    S.fresnelWeight γ a≠0 ∧ ∀d:Face→ℝ,Tendsto (fun m:ℕ=>(m:ℂ)^12*(spinFactors γ S.D.twoSpin m*S.bareLocal p (fun q=>S.insertion d q*(χ q*(S.measureDensity q:ℂ))) m)) atTop (𝓝 (S.insertion d 0*S.fresnelWeight γ a)):=by
  let p:=shiftLabel γ 0 S.D
  obtain ⟨a,an,det,r,rp,H⟩:=S.compact_coefficient p st cov
  refine ⟨a,an,det,r,rp,?_⟩;intro χ cs cc sub unit
  have nz:S.fresnelWeight γ a≠0:=mul_ne_zero (leading_ne γ S.positive) (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0<(basisJacobian:ℝ) from by exact_mod_cast basisJacobian_pos))) (mul_ne_zero (Complex.ofReal_ne_zero.mpr (S.measureDensity_pos 0).ne') (mul_ne_zero (by norm_num) an)))
  refine ⟨nz,?_⟩;intro d
  let A:=fun q=>S.insertion d q*(χ q*(S.measureDensity q:ℂ))
  have sm:ContDiff ℝ ∞ A:=(S.insertion_smooth d).mul (cs.mul (Complex.ofRealCLM.contDiff.comp S.measureDensity_smooth))
  have ch:HasCompactSupport A:=cc.mul_right.mul_left
  have ah:tsupport A⊆closedBall 0 r:=tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans sub)
  have C:=H A sm ch ah
  have E:=(spin_ratio γ S.D.twoSpin).mul C
  have z:A 0=S.insertion d 0*(S.measureDensity 0:ℂ):=by simp [A,unit]
  rw [z] at E
  have c:spinLeading γ S.D.twoSpin*((basisJacobian:ℂ)*(S.insertion d 0*↑(S.measureDensity 0)*(2^22*a)))=S.insertion d 0*S.fresnelWeight γ a:=by unfold fresnelWeight;ring
  rw [c] at E;apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  change (spinFactors γ S.D.twoSpin m/(m:ℂ)^10)*((m:ℂ)^22*S.bareLocal p A m)=(m:ℂ)^12*(spinFactors γ S.D.twoSpin m*S.bareLocal p A m)
  have ne:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne';field_simp [ne]
#print axioms insertion_weight
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
