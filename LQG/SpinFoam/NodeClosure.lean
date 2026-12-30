import LQG.SpinFoam.RotationCoherence
import LQG.SpinFoam.SimplexKernel

/-! Equivalence between stationarity along the three genuine compact
one-parameter subgroups of a tetrahedral Lorentz frame and geometric closure
of its four spin-weighted unit boundary normals. Uses the product of the
actual ten complex wedges, hence no choice of a logarithm or branch cut. -/
namespace LQG.SpinFoam
open Complex Finset
open scoped BigOperators
noncomputable section

theorem rotate_source_wedge (n : ℕ) (p : ℝ) (a b xi eta : Spinor) (k : Fin 3) (t : ℝ)
    (hx : sizeSq xi=1) (ha : ∃ c,xi=scale c a) :
    coherentKernel n p (transport (LightlikePort.rotCurve k t) a) b xi eta =
      rotationOverlap (boundaryAxis k xi) t ^ n * coherentKernel n p a b xi eta := by
  unfold coherentKernel angular
  rw [rotation_unit_norm,rotate_source_overlap k t hx ha]
  rw [show rotationOverlap (boundaryAxis k xi) t * herm a xi * herm (antipode eta) b /
      (Real.sqrt (sizeSq a * sizeSq b):ℝ) =
    rotationOverlap (boundaryAxis k xi) t * (herm a xi * herm (antipode eta) b /
      (Real.sqrt (sizeSq a * sizeSq b):ℝ)) by ring,mul_pow]
  ring

theorem rotate_target_wedge (n : ℕ) (p : ℝ) (a b xi eta : Spinor) (k : Fin 3) (t : ℝ)
    (he : sizeSq eta=1) (hb : ∃ c,antipode eta=scale c b) :
    coherentKernel n p a (transport (LightlikePort.rotCurve k t) b) xi eta =
      rotationOverlap (boundaryAxis k eta) t ^ n * coherentKernel n p a b xi eta := by
  unfold coherentKernel angular
  rw [rotation_unit_norm,rotate_target_overlap k t he hb]
  rw [show herm a xi * (rotationOverlap (boundaryAxis k eta) t * herm (antipode eta) b) /
      (Real.sqrt (sizeSq a * sizeSq b):ℝ) =
    rotationOverlap (boundaryAxis k eta) t * (herm a xi * herm (antipode eta) b /
      (Real.sqrt (sizeSq a * sizeSq b):ℝ)) by ring,mul_pow]
  ring

def rotateFrameAt (D : VertexDatum) (a : Tet) (k : Fin 3) (t : ℝ) : VertexDatum :=
  {D with frame := fun i => if i=a then D.frame i*LightlikePort.rotCurve k t else D.frame i}

def nodeComponent (D : VertexDatum) (a : Tet) (k : Fin 3) (f : Face) : ℝ :=
  if f.val.1=a then boundaryAxis k (D.front f) else if f.val.2=a then boundaryAxis k (D.back f) else 0

def rotationFactor (D : VertexDatum) (a : Tet) (k : Fin 3) (f : Face) (t : ℝ) : ℂ :=
  if f.val.1=a ∨ f.val.2=a then rotationOverlap (nodeComponent D a k f) t ^ D.twoSpin f else 1

theorem vertex_rotates (γ : ℝ) (D : VertexDatum) (a : Tet) (k : Fin 3) (t : ℝ) (H : rate D=1) :
    vertexKernel γ (rotateFrameAt D a k t) 1 =
      (∏ f,rotationFactor D a k f t) * vertexKernel γ D 1 := by
  unfold vertexKernel
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro f _
  simp only [rotateFrameAt,mul_one]
  by_cases src : f.val.1=a
  · have tgt : f.val.2≠a := fun h => (ne_of_lt f.property) (src.trans h.symm)
    by_cases hn : D.twoSpin f=0
    · simp [rotationFactor,src,tgt,eprlIntegrand,coherentKernel,hn]
    · have h := ((rate_eq_one D).mp H f hn).1
      simp only [src,ite_true,tgt,ite_false,rotationFactor,nodeComponent,true_or,eprlIntegrand,
        transport_mul_frame] at *
      exact rotate_source_wedge _ _ _ _ _ _ k t (D.unitFront f) h 
  · by_cases tgt : f.val.2=a
    · by_cases hn : D.twoSpin f=0
      · simp [rotationFactor,src,tgt,eprlIntegrand,coherentKernel,hn]
      · have h := ((rate_eq_one D).mp H f hn).2
        simp only [src,ite_false,tgt,ite_true,rotationFactor,nodeComponent,or_true,eprlIntegrand,
          transport_mul_frame] at *
        exact rotate_target_wedge _ _ _ _ _ _ k t (D.unitBack f) h
    · simp [rotationFactor,src,tgt]

theorem rotationOverlap_zero (v : ℝ) : rotationOverlap v 0=1 := by simp [rotationOverlap]

theorem rotationOverlap_deriv (v : ℝ) :
    HasDerivAt (rotationOverlap v) (I*(v:ℂ)/2) 0 := by
  have U := (LightlikePort.isCurveThrough_rotCurve 2).2 0 0
  have L := (LightlikePort.isCurveThrough_rotCurve 2).2 1 1
  simp only [LightlikePort.rotCurve,LightlikePort.coe_pauliCurve,LightlikePort.rotGen,
    LightlikePort.pauli,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,
    mul_one,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.of_apply,
    mul_neg_one] at U L
  let A : ℂ := (1+(v:ℂ))/2
  let B : ℂ := (1-(v:ℂ))/2
  have combo := (U.mul_const A).fun_add (L.mul_const B)
  convert combo using 1
  · funext t
    simp [rotationOverlap,A,B]
    ring
  · dsimp only [A,B]
    ring

theorem rotationFactor_zero (D : VertexDatum) (a : Tet) (k : Fin 3) (f : Face) :
    rotationFactor D a k f 0=1 := by
  simp [rotationFactor,rotationOverlap_zero]

theorem rotationFactor_deriv (D : VertexDatum) (a : Tet) (k : Fin 3) (f : Face) :
    HasDerivAt (rotationFactor D a k f) (I*↑((D.twoSpin f:ℝ)*nodeComponent D a k f)/2) 0 := by
  change HasDerivAt (fun t => rotationFactor D a k f t) _ _
  by_cases h : f.val.1=a ∨ f.val.2=a
  · simp only [rotationFactor,if_pos h]
    apply ((rotationOverlap_deriv (nodeComponent D a k f)).fun_pow _).congr_deriv
    rw [rotationOverlap_zero]
    push_cast
    ring
  · obtain ⟨h1,h2⟩ := not_or.mp h
    simpa [rotationFactor,h,nodeComponent,h1,h2] using hasDerivAt_const (0:ℝ) (1:ℂ)

def nodeClosure (D : VertexDatum) (a : Tet) (k : Fin 3) : ℝ :=
  ∑ f, ((D.twoSpin f:ℝ)/2) * nodeComponent D a k f

theorem compactVariation (γ : ℝ) (D : VertexDatum) (a : Tet) (k : Fin 3) (H : rate D=1) :
    HasDerivAt (fun t => vertexKernel γ (rotateFrameAt D a k t) 1)
      (I * (nodeClosure D a k:ℂ) * vertexKernel γ D 1) 0 := by
  simp_rw [vertex_rotates γ D a k _ H]
  have hh := HasDerivAt.fun_finsetProd (u := (univ:Finset Face))
    (fun f _ => rotationFactor_deriv D a k f)
  apply (hh.mul_const (vertexKernel γ D 1)).congr_deriv
  simp only [rotationFactor_zero,Finset.prod_const_one,one_smul]
  congr 1
  unfold nodeClosure
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  ring

/-- At a maximal configuration the vertex has nonzero modulus, so the three
group derivatives vanish exactly when the physical face-area vectors close. -/
theorem stationary_rotations_iff_closure (γ : ℝ) (D : VertexDatum) (a : Tet) (H : rate D=1) :
    (∀ k, deriv (fun t => vertexKernel γ (rotateFrameAt D a k t) 1) 0=0) ↔
    ∀ k, nodeClosure D a k=0 := by
  have hn : vertexKernel γ D 1≠0 := by
    intro h
    have h₀ := vertexScaling γ D 1
    simp [h,H] at h₀
  simp only [(compactVariation γ D a _ H).deriv]
  simp [hn,I_ne_zero]

#print axioms vertex_rotates
#print axioms compactVariation
#print axioms stationary_rotations_iff_closure
end
end LQG.SpinFoam
