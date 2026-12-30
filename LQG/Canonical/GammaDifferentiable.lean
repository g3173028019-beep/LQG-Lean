import LQG.Canonical.SpinConnectionSolve

/-! # Differentiability of Γ as a function of coframe data
The Cartan solution is an explicit rational function of a coframe and its first
spatial derivatives. We prove actual parameter differentiability about every
nondegenerate coframe along a C¹ coframe perturbation. No mixed-space analytic
smoothness of the connection is taken as an extra physical axiom.
-/
namespace LQG.Canonical
open Matrix
noncomputable section

def pathC1 (f : ℝ → V3) : Prop := ∀ j, DifferentiableAt ℝ (fun t => f t j) 0

private theorem path_cross {f g : ℝ → V3} (hf : pathC1 f) (hg : pathC1 g) :
    pathC1 (fun t => f t ⨯₃ g t) := by
  intro i
  have h (a b : Coord) := ((hf a).fun_mul (hg b)).fun_sub ((hf b).fun_mul (hg a))
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

private theorem path_dot {f g : ℝ → V3} (hf : pathC1 f) (hg : pathC1 g) :
    DifferentiableAt ℝ (fun t => f t ⬝ᵥ g t) 0 :=
  DifferentiableAt.fun_sum fun i _ => (hf i).fun_mul (hg i)

theorem dualFlux_simple (p : FiberForm) (a : Coord) :
    dualFrame (fiberFlux p) a=(fiberDet p)⁻¹ • p a := by
  simp only [dualFrame,det_cofactor,cofactor_twice,smul_smul]
  by_cases h : fiberDet p=0
  · simp [h]
  · congr 1; field_simp [h]

theorem pathDetDiff (f : ℝ → FiberForm) (h : ∀ a, pathC1 (fun t => f t a)) :
    DifferentiableAt ℝ (fun t=>fiberDet (f t)) 0 :=
  path_dot (h 0) (path_cross (h 1) (h 2))

theorem liftFlux_path_diff (p U : ℝ → FiberForm) (hp : ∀ a, pathC1 (fun t => p t a))
    (hU : ∀ i, pathC1 (fun t => U t i)) (hn : fiberDet (p 0) ≠ 0) (a : Coord) :
    pathC1 (fun t => liftFluxVariation (p t) (U t) a) := by
  let M := fun t => tangentMatrix (fiberFlux (p t)) (U t)
  have HM (i j : Coord) : DifferentiableAt ℝ (fun t=> M t i j) 0 := by
    simp only [M,tangentMatrix,Matrix.of_apply,dualFlux_simple,smul_dotProduct,smul_eq_mul]
    exact ((pathDetDiff p hp).inv hn).fun_mul (path_dot (hp j) (hU i))
  have Htr : DifferentiableAt ℝ (fun t=>(M t).trace) 0 :=
    DifferentiableAt.fun_sum fun i _ => HM i i
  have Hinv (i j : Coord) : DifferentiableAt ℝ (fun t => inverseCofactorTangent (M t) i j) 0 := by
    change DifferentiableAt ℝ (fun t=>(M t).trace/2*(1:M3) i j-M t j i) 0
    exact ((Htr.div_const 2).mul_const _).fun_sub (HM j i)
  intro k
  change DifferentiableAt ℝ (fun t=>(∑ i, inverseCofactorTangent (M t) a i • p t i) k) 0
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact DifferentiableAt.fun_sum fun i _ => (Hinv a i).fun_mul (hp i k)

theorem gamma_path_diff (e v : Form1) (x : V3) (he : ChartRegular e x) (hv : ChartRegular v x)
    (hn : fiberDet (fun i => e i x)≠0) (a : Coord) :
    pathC1 (fun t=>canonicalGamma (connection e v t) a x) := by
  let p := fun t i => connection e v t i x
  let U := fun t => dualTwo (fun i j => -bareCurl (connection e v t) x i j)
  have hp (i : Coord) : pathC1 (fun t=>p t i) :=
    fun j => (differentiableAt_const (e i x j)).fun_add (((hasDerivAt_id' (0:ℝ)).mul_const _).differentiableAt)
  have aff (t : ℝ) (i j : Coord) : dCoord (connection e v t j) x i =
      dCoord (e j) x i+t • dCoord (v j) x i := dCoord_affine _ _ x i t (he i j) (hv i j)
  have d (i j : Coord) :
      pathC1 (fun t=>-bareCurl (connection e v t) x i j) := by
    intro k
    simp only [bareCurl,aff,
      Pi.neg_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have hU (i : Coord) : pathC1 (fun t=>U t i) := by
    fin_cases i
    · exact d 1 2
    · exact d 2 0
    · exact d 0 1
  apply liftFlux_path_diff p U hp hU _ a
  simpa [p,connection] using hn

#print axioms gamma_path_diff
end
end LQG.Canonical
