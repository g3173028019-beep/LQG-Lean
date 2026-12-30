import LQG.SpinFoam.NormalGeometry
import LQG.SpinFoam.ParityOrbits

/-! Existence of paired Lorentzian EPRL first-order configurations for every
normal geometry with the stated geometric area matching and quantization,
not just the symmetric example. Spinors and local closure are outputs. -/
namespace LQG.SpinFoam.NormalGeometry
open Complex Finset Matrix
open scoped BigOperators
noncomputable section
variable (P : NormalGeometry)

structure GeometricDatum where
  D : VertexDatum
  frame : D.frame=P.spinFrame
  spin : D.twoSpin=P.twoSpin
  sat : ∀ e,faceRatio D e=1
  ratio : ∀ e,sizeSq (transport (D.frame e.val.2) (D.z e))/sizeSq (transport (D.frame e.val.1) (D.z e))=P.ratio e
  crit : spinorCritical D
  front : ∀ e,D.front e=unitRay (transport (D.frame e.val.1) (D.z e))
  back : ∀ e,D.back e=reverseRay (unitRay (transport (D.frame e.val.2) (D.z e)))

theorem resolved : Nonempty (GeometricDatum P) := by
  have w (e : Face) := geometric_face_exists (P.spinFrame e.val.1) (P.spinFrame e.val.2) (P.ratio e) (P.ratio_pos e) (P.trace_ratio e)
  choose z x y hz hx hy hm hr hs hf hb using w
  let D : VertexDatum := ⟨P.spinFrame,z,hz,x,y,hx,hy,P.twoSpin⟩
  exact ⟨⟨D,rfl,rfl,hm,hr,hs,hf,hb⟩⟩

variable {P} (R : GeometricDatum P)

theorem rest_faces (e : Face) (k : Fin 3) :
    restAxis (R.D.frame e.val.1) k (boostGram (R.D.frame e.val.2))=P.sine e*boundaryAxis k (R.D.front e) ∧
    restAxis (R.D.frame e.val.2) k (boostGram (R.D.frame e.val.1))=P.sine e*boundaryAxis k (R.D.back e) :=
  rest_face_components _ _ (R.D.nonzero e) (R.D.unitFront _) (R.D.unitBack _)
    (R.sat e) (R.crit e) _ (R.ratio e) _ _ (P.ratio_components _).1 (P.ratio_components _).2 k

theorem local_closure (a : Tet) (k : Fin 3) : nodeClosure R.D a k=0 := by
  let f := restAxis (R.D.frame a) k
  let F (b:Tet) := (P.orientedScale*P.volume a) * (P.volume b * f (boostGram (R.D.frame b)))
  have self : F a=0 := by simp [F,f,rest_self]
  have zero : (∑ b,F b)=0 := by
    unfold F;rw [←Finset.mul_sum]
    have hb : (∑ b,P.volume b • boostGram (R.D.frame b))=0 := by rw [R.frame];exact P.baryGram
    have hz := congrArg f hb
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hz
    rw [hz,mul_zero]
  rw [←nodeSumNeighbors a F self] at zero
  rw [←zero]
  unfold nodeClosure
  apply Finset.sum_congr rfl
  intro e _
  rw [R.spin,←P.spin_sine]
  by_cases hf : e.val.1=a
  · subst a
    simp only [nodeComponent,if_true,F,f]
    rw [(rest_faces R e k).1]
    unfold orientation
    ring
  · by_cases hb : e.val.2=a
    · subst a
      simp only [nodeComponent,if_neg hf,if_true,F,f]
      rw [(rest_faces R e k).2]
      unfold orientation
      ring
    · simp [nodeComponent,hf,hb]

theorem solution (γ : ℝ) : StationaryData (shiftLabel γ 0 R.D) R.D := by
  refine ⟨?_,R.crit,local_closure R,?_⟩
  · simp [rate,R.sat]
  · intro a k;simp [boost_shift_decomposition,local_closure R]

theorem geometric_log (e : Face) : Real.sinh (logRatio R.D e)=P.sine e ∧ Real.cosh (logRatio R.D e)=P.cosine e := by
  unfold logRatio
  rw [R.ratio,Real.sinh_log (P.ratio_pos _),Real.cosh_log (P.ratio_pos _),P.ratio_inv,ratio]
  constructor <;> ring

theorem distinct_pair (γ : ℝ) : StationaryData (shiftLabel γ 0 R.D) (parityData R.D) ∧
    ¬Nonempty (EquivWitness R.D (parityData R.D)) := by
  apply inequivalent_stationary_mate (solution R γ)
  let e : Face := ⟨(0,1),by decide⟩
  refine ⟨e,?_⟩
  intro hzero
  have hh := (geometric_log R e).1
  rw [hzero,Real.sinh_zero] at hh
  exact P.sine_ne e hh.symm

#print axioms resolved
#print axioms local_closure
#print axioms distinct_pair
end
end LQG.SpinFoam.NormalGeometry
