import LQG.SpinFoam.GaugeOrbitTransport

/-! Integral bookkeeping for any correlated family of node rotations. Only
the chosen faces are averaged; every remaining face keeps its genuine
integrable noncompact spherical envelope. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph Laplace Edge LightlikePort
open MeasureTheory Filter Finset
noncomputable section

def radialProduct (G:Fin 4→Frame):ℝ:=∏f,edgeRadial G f
def radialVolume:ℝ:=∫G,radialProduct G ∂gaugeHaar

theorem radialProduct_eq (D:Boundary)(G:Fin 4→Frame):
    radialProduct G=‖∏f,propagator 0 (zeroBoundary D) G f‖:=by
  rw [norm_prod];apply prod_congr rfl;intro f _
  rw [←groupFace_fixed,zero_face_modulus _ _ _ _ rfl];rfl

theorem radialProduct_integrable (D:Boundary):Integrable radialProduct gaugeHaar:=by
  simp_rw [show radialProduct=(fun G=>‖∏f,propagator 0 (zeroBoundary D) G f‖) from funext (radialProduct_eq D)]
  exact (vertex_absolutely_convergent 0 (zeroBoundary D)).norm

def selected (γ:ℝ)(D:Boundary)(G:Fin 4→Frame)(s:Finset Face):ℝ:=∏f∈s,‖propagator γ D G f‖
def shell (s:Finset Face)(G:Fin 4→Frame):ℝ:=∏ f∈(univ \ s), 16*edgeRadial G f

theorem shell_nonneg (s:Finset Face)(G:Fin 4→Frame):0 ≤ shell s G:=
  prod_nonneg (fun f _=>mul_nonneg (by norm_num) (edgeRadial_positive G f).le)
theorem selected_le_one (γ:ℝ)(D:Boundary)(s:Finset Face)(G:Fin 4→Frame):selected γ D G s ≤ 1:=
    prod_le_one₀ (fun _ _=>norm_nonneg _) (fun f _=>spin_dimension_cancels γ D G f)

theorem factor_envelope (γ:ℝ)(D:Boundary)(R:Tet→SU2)(s:Finset Face)(G:Fin 4→Frame):
  ‖∏f,propagator γ D (recenter R G) f‖ ≤ shell s G * selected γ D (recenter R G) s :=by
  rw [norm_prod,←prod_sdiff (s.subset_univ)]
  exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun f _=>norm_nonneg _) (fun f _=>recenter_envelope γ D R G f)) (prod_nonneg (fun f _=>norm_nonneg _))

theorem shells_join (s:Finset Face)(G:Fin 4→Frame):
   shell s G*(∏f∈s,edgeRadial G f)=16^(univ \ s).card*radialProduct G:=by
  rw [shell,prod_mul_distrib,prod_const,mul_assoc,prod_sdiff s.subset_univ];rfl

variable {P:Type*}[TopologicalSpace P][SecondCountableTopology P][MeasurableSpace P][BorelSpace P]
  (μ:Measure P)[IsProbabilityMeasure μ]

theorem averaged_mass (γ:ℝ)(D:Boundary)(R:P→Tet→SU2)(hR:∀a,Continuous (fun p=>R p a))(s:Finset Face)(b:ℝ)
  (bound:∀G,(∫p,selected γ D (recenter (R p) G) s ∂μ) ≤ b*∏f∈s,edgeRadial G f):
  mass γ D ≤ (16^(univ \ s).card*b) * radialVolume:=by
  letI : SFinite gaugeHaar:=by unfold gaugeHaar;infer_instance
  let K(p:P)(G:Fin 4→Frame):=‖∏f,propagator γ D (recenter (R p) G) f‖
  have cont:=recenter_cont hR
  have Km:Measurable (Function.uncurry K):=(Finset.measurable_prod univ (fun f _=>(propagator_measurable γ D f).comp cont.measurable)).norm
  have Ki:Integrable (Function.uncurry K) (μ.prod gaugeHaar):=by
    apply ((radialProduct_integrable D).const_mul (16^(Fintype.card Face):ℝ) |>.comp_snd μ).mono' Km.aestronglyMeasurable
    apply Eventually.of_forall;intro ⟨p,G⟩
    rw [Function.uncurry_apply_pair,Real.norm_of_nonneg (norm_nonneg _)]
    calc
      K p G ≤ ∏f,16*edgeRadial G f:=by dsimp only [K];rw [norm_prod];exact Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun f _=>recenter_envelope γ D (R p) G f)
      _ = _ :=by simp [prod_mul_distrib,radialProduct]
  have iden:mass γ D=∫G,(∫p,K p G ∂μ) ∂gaugeHaar:=by
    rw [←integral_integral_swap Ki]
    have eq(p:P):(∫G,K p G ∂gaugeHaar)=mass γ D:=
      recenter_haar (R p) (fun G:Fin 4→Frame=>‖∏f,propagator γ D G f‖)
    simp_rw [eq];simp
  rw [iden,radialVolume,←integral_const_mul]
  apply integral_mono Ki.integral_prod_right ((radialProduct_integrable D).const_mul _);intro G
  have sm:Measurable (fun p=>selected γ D (recenter (R p) G) s):=by
    apply Finset.measurable_prod;intro f _
    exact ((propagator_measurable γ D f).comp (cont.comp (continuous_id.prodMk continuous_const)).measurable).norm
  have si:Integrable (fun p=>selected γ D (recenter (R p) G) s) μ:=by
    apply (integrable_const (1:ℝ)).mono' sm.aestronglyMeasurable
    exact Eventually.of_forall fun p=>by rw [Real.norm_of_nonneg (show 0 ≤ selected γ D (recenter (R p) G) s from prod_nonneg (fun f _=>norm_nonneg _))];exact selected_le_one _ _ _ _
  calc
    _ ≤ ∫p,shell s G*selected γ D (recenter (R p) G) s ∂μ:=
      integral_mono_of_nonneg (Eventually.of_forall fun p=>norm_nonneg _) (si.const_mul _) (Eventually.of_forall fun p=>factor_envelope _ _ _ _ _)
    _ ≤ shell s G*(b*∏f∈s,edgeRadial G f):=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left (bound G) (shell_nonneg _ _)
    _ = _:=by rw [mul_left_comm, shells_join];ring

#print axioms radialProduct_integrable
#print axioms averaged_mass
end
end LQG.SpinFoam.Magnetic
