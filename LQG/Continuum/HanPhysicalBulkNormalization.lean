import LQG.Continuum.HanOneStepNegativeSpectrum
/-! Han 2612.40411v1 Eqs. (1)–(3),(29). Remove precisely the two
microscopic normalization choices that really are local bulk factors:
six trivial-face denominators and seven freely normalized noncompact
boost incidences per site. Rotations have probability Haar and the
eighth boost is pinned. No existence of the infinite-volume pressure
or of the fixed-physical-size continuum theory is postulated here. -/
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar BoostRadial PolarHaar HanFace LQG.SpinFoam
theorem scaled_pi {I X:Type*}[Fintype I][MeasurableSpace X](μ:Measure X)[SigmaFinite μ](c:ℝ≥0):
 Measure.pi (fun _:I=>c • μ)=(c^Fintype.card I) • Measure.pi (fun _:I=>μ):=by
  apply Measure.pi_eq;intro s _
  simp only [Measure.coe_nnreal_smul_apply,Measure.pi_pi,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,ENNReal.coe_pow]
def changedPolar (V:Type*)[Fintype V](c:ℝ≥0):Measure (Both V):=
 (Measure.pi (fun _:V=>Measure.pi (fun _:Fin 7=>c • halfLaw))).prod (linkRotations V)
theorem changed_polar (V:Type*)[Fintype V](c:ℝ≥0):
 changedPolar V c=(c^7)^Fintype.card V • originalMeasure V:=by
  unfold changedPolar;rw [scaled_pi (I:=Fin 7),Fintype.card_fin,scaled_pi,Measure.prod_smul_left]
def faceUnit (l:ℝ)(A:ℕ):ℝ:=(HanFace.face l A).eval 1
def rawObservation (A:ℕ)(l:ℝ)(z:Fin A→ℂ):ℂ:=∑N∈states A,(weight l N:ℂ)*∏i:Fin A,(z i)^(N i).val
theorem raw_observation {A:ℕ}(a:3≤A){l:ℝ}(p:0<l)(z:Fin A→ℂ):
 rawObservation A l z=(faceUnit l A:ℂ)*observe A l z:=by
  have nz:(faceUnit l A:ℂ)≠0:=by exact_mod_cast (positive_partition p a).ne'
  change _=(faceUnit l A:ℂ)*(rawObservation A l z/(faceUnit l A:ℂ))
  field_simp
variable {V:Type*}[Fintype V][AddCommGroup V]
def rawModel (δ:Axis→V)(A:ℕ)(l g:ℝ)(p:Both V):ℂ:=
 ∏v:V,∏d:Plane,rawObservation A l (fun i=>readSpin δ v d (i.val+1) g (fieldOf p.1) p.2)
theorem raw_model (δ:Axis→V){A:ℕ}(a:3≤A){l:ℝ}(p:0<l)(g:ℝ)(Y:Both V):
 rawModel δ A l g Y=((faceUnit l A:ℂ)^6)^Fintype.card V*model δ A l g Y:=by
  obtain ⟨Y,U⟩:=Y;rw [←original_global]
  unfold rawModel microModel microFace
  simp only [raw_observation a p,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,readSpin]
theorem microscopic_factors (δ:Axis→V){A:ℕ}(a:3≤A){l:ℝ}(p:0<l)(g:ℝ)(c:ℝ≥0):
 (∫Y,rawModel δ A l g Y ∂changedPolar V c)=
 ((((c:ℝ):ℂ)^7*(faceUnit l A:ℂ)^6)^Fintype.card V)*(∫Y,model δ A l g Y ∂originalMeasure V):=by
  simp_rw [raw_model δ a p g]
  rw [changed_polar,integral_smul_nnreal_measure,integral_const_mul]
  simp only [NNReal.smul_def,Complex.real_smul,NNReal.coe_pow,Complex.ofReal_pow,mul_pow,mul_assoc]
#print axioms changed_polar
#print axioms microscopic_factors
end LQG.Continuum.HanBulk
