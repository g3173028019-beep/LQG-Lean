import LQG.Canonical.OppositeCreationMatrix
/-! Exact norm of the actual magnetic second column on enlarged graph
space, independently of the diagonal operator in the new two-loop sector. -/
namespace LQG.Canonical.ChildOpen.TwoLoop
noncomputable section
open Matrix Finset MeasureTheory LQG.Canonical.SpecialLoop LQG.Canonical.SpecialLoop.Opposite
open LQG.Geometry.HalfSpinActual (B n)
open LQG.Geometry.ALFinite LQG.Geometry.WedgeFlux LQG.Geometry.GeneralGraspCasimir LQG.Geometry.PhysicalGraspCasimir
open LQG.Canonical.WedgeDynamics (leg)
private theorem grasp_read (i j:Fin 4) (h:i≠j) (v w:B→ℂ):
    (∑k:Fin 3,star (hands i j k*ᵥv) ⬝ᵥ(hands i j k*ᵥw))=star v ⬝ᵥ(normSquared n i j*ᵥw):=by
  have e (q:B):(∫g,star (grow i j v g q)*grow i j w g q ∂LQG.Kinematics.Graph.H)=
      ∑k:Fin 3,star ((hands i j k*ᵥv) q)*((hands i j k*ᵥw) q):=by
    simpa only [grow,mul_one] using gram_delta (fun k=>(hands i j k*ᵥv) q) (fun k=>(hands i j k*ᵥw) q) hloop loop_cont 1 loop_gram
  rw [←actual_gram i j h];unfold childGram;simp_rw [e];rw [sum_comm];rfl
private theorem clear (m u:Fin 3):
    Commute (hands 0 (jn m) u) (normSquared n (kn m) (ln m)):=by
  let C:=hands (kn m) (ln m)
  have h(k:Fin 3):Commute (hands 0 (jn m) u) (C k*C k):=
    (hands_comm (opposed m) u k).mul_right (hands_comm (opposed m) u k)
  exact ((h 0).add_right (h 1)).add_right (h 2)
theorem disjoint_read (m:Fin 3)(v w:B→ℂ):
    (∑i:Fin 3,∑j:Fin 3,star (hands (kn m) (ln m) j*ᵥ(hands 0 (jn m) i*ᵥv)) ⬝ᵥ
      (hands (kn m) (ln m) j*ᵥ(hands 0 (jn m) i*ᵥw)))=
    star v ⬝ᵥ(normSquared n 0 (jn m)*ᵥ(normSquared n (kn m) (ln m)*ᵥw)):=by
  have swap(i:Fin 3):normSquared n (kn m) (ln m)*ᵥ(hands 0 (jn m) i*ᵥw)=
      hands 0 (jn m) i*ᵥ(normSquared n (kn m) (ln m)*ᵥw):=by
    simp only [mulVec_mulVec];rw [(clear m i).eq]
  simp_rw [grasp_read _ _ (opposed m).kl,swap];exact grasp_read _ _ (opposed m).ij _ _
private theorem scalar_read (c:ℝ) (v w:B→ℂ):
    star ((c:ℂ) •v) ⬝ᵥ((c:ℂ) •w)=((c^2:ℝ):ℂ)*(star v ⬝ᵥw):=by
  have e:star ((c:ℂ) •v)=(c:ℂ) •star v:=by funext x;simp [Pi.star_apply,smul_eq_mul,mul_comm]
  rw [e,smul_dotProduct,dotProduct_smul];push_cast;change (c:ℂ)*(_*_)=_;ring
theorem norm60 (a b:ℝ) (v w:B→ℂ) (hw:gauss leg w):
    star (J b*ᵥbornVec a v) ⬝ᵥ(J b*ᵥbornVec a w)=((60*a^2*b^2:ℝ):ℂ)*(star v ⬝ᵥw):=by
  have regroup:star (J b*ᵥbornVec a v) ⬝ᵥ(J b*ᵥbornVec a w)=
      ∑m:Fin 3,∑i:Fin 3,∑j:Fin 3,star (amplitude2 a b v m i j) ⬝ᵥamplitude2 a b w m i j:=by
    simp only [dotProduct,Duo,Fintype.sum_prod_type,Pi.star_apply,second_column]
  have ev(m i j:Fin 3):star (amplitude2 a b v m i j) ⬝ᵥamplitude2 a b w m i j=
      (((8*a*b)^2:ℝ):ℂ)*(star (hands (kn m) (ln m) j*ᵥ(hands 0 (jn m) i*ᵥv)) ⬝ᵥ
      (hands (kn m) (ln m) j*ᵥ(hands 0 (jn m) i*ᵥw))):=scalar_read _ _ _
  have sumN:=congrArg (fun y:B→ℂ=>star v ⬝ᵥy) (three_matchings w hw)
  rw [dotProduct_sum,dotProduct_smul,smul_eq_mul] at sumN
  rw [regroup];simp_rw [ev,←mul_sum];rw [show (∑m:Fin 3,∑i:Fin 3,∑j:Fin 3,
      star (hands (kn m) (ln m) j*ᵥ(hands 0 (jn m) i*ᵥv)) ⬝ᵥ(hands (kn m) (ln m) j*ᵥ(hands 0 (jn m) i*ᵥw)))=
      (15/16:ℂ)*(star v ⬝ᵥw) by simp_rw [disjoint_read];exact sumN]
  push_cast;ring
#print axioms disjoint_read
#print axioms norm60
end
end LQG.Canonical.ChildOpen.TwoLoop
