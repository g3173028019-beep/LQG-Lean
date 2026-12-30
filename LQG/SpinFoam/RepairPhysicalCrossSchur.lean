import LQG.SpinFoam.MelonReducedAmplitude
import LQG.SpinFoam.RepairRotatedPhysicalCarrier
import LQG.SpinFoam.PolarizationSchur

namespace LQG.SpinFoam.Magnetic
open Complex Matrix Finset MeasureTheory LightlikePort Edge
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open scoped ComplexConjugate Matrix ENNReal
noncomputable section

lemma carrier_packet (n : ℕ) (T : Matrix (MagIx n) (MagIx n) ℂ) (g : rotations) :
    carrierPair T (coherentColumn n (ray g.1)) (coherentColumn n (ray g.2)) =
      packet n (fun i=>T i.2 i.1) g := by
  unfold carrierPair packet probePair
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ←highest_column,
    Complex.star_def,Fintype.sum_prod_type,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma carrier_fundamental_columns (h:SU2) : h.val 0 1= -conj (h.val 1 0) ∧ h.val 1 1=conj (h.val 0 0) := by
  have HH : h.valᴴ*h.val=1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup h.property)
  have hc:=congrArg (fun M:Mat2 => M 0 0) HH
  have ho:=congrArg (fun M:Mat2 => M 0 1) HH
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two] at hc ho
  have hd:=(Matrix.mem_specialUnitaryGroup_iff.mp h.property).2
  rw [Matrix.det_fin_two] at hd
  constructor
  · linear_combination -(conj (h.val 1 0))*hd + (h.val 0 0)*ho - (h.val 0 1)*hc
  · linear_combination (conj (h.val 0 0))*hd + (h.val 1 0)*ho - (h.val 1 1)*hc

def flipRay : SU2 := lift ((0:ℂ),1) (by norm_num [sizeSq])

lemma flipRay_eval (g : SU2) : ray (g * flipRay) = antipode (ray g) := by
  rw [ray_mul,flipRay,ray_lift]
  obtain ⟨h1,h2⟩:=carrier_fundamental_columns g
  simp [act,ray,antipode,h1,h2]

lemma reverse_flipRay (g : SU2) : reverseRay (ray (g*flipRay))=ray g := by
  rw [flipRay_eval]
  simp [reverseRay,antipode]

/-- Same original Barrett-normalized face integral as propagator. -/
def chartPhysical (γ:ℝ) (n:ℕ) (X Y:Frame) (ξ η:Spinor):ℂ :=
  coherentPhase γ*((n:ℂ)+1)*∫x:ℂ,chartDensity γ n X Y ξ η x

lemma matrix_physical_packet (γ : ℝ) (n : ℕ) (X Y : Frame) (u v : SU2) (r : ℝ)
    (h:X⁻¹*Y=embed u*cartanFrame (2*r)*embed v) (g : rotations) :
    chartPhysical γ n X Y (ray g.1) (reverseRay (ray g.2)) =
      (coherentPhase γ*(Real.pi:ℂ))*packet n (fun i=>
        rotatedCarrier γ r n u v i.2 i.1) g := by
  rw [chartPhysical,mul_assoc,rotated_carrier_generates γ n X Y u v r h
    (ray_unit _) (reverse_is_unit (ray_unit _)),dual_inv,carrier_packet,←mul_assoc]

lemma hs_trace_cross {I J : Type*} [Fintype I] [Fintype J]
    (A B : Matrix I J ℂ) :
    ‖∑i:J,∑j:I, B j i * conj (A j i)‖ ≤ hsNorm A*hsNorm B := by
  rw [←Fintype.sum_prod_type (f:=fun p:J×I=>B p.2 p.1 * conj (A p.2 p.1))]
  calc
    _ ≤ ∑p:J×I, ‖B p.2 p.1 * conj (A p.2 p.1)‖ := norm_sum_le _ _
    _ = ∑p:J×I, ‖A p.2 p.1‖*‖B p.2 p.1‖ := by simp [norm_mul,mul_comm]
    _ ≤ _ := by
      rw [hsNorm,hsNorm,Finset.sum_comm (s:=univ) (t:=univ) (f:=fun i j=>‖A i j‖^2),
        Finset.sum_comm (s:=univ) (t:=univ) (f:=fun i j=>‖B i j‖^2),
        ←Fintype.sum_prod_type (f:=fun p:J×I=>‖A p.2 p.1‖^2),
        ←Fintype.sum_prod_type (f:=fun p:J×I=>‖B p.2 p.1‖^2)]
      apply Real.sum_mul_le_sqrt_mul_sqrt

lemma physical_cross (γ : ℝ) (n : ℕ) (X Y U V : Frame)
    (u v a b : SU2) (r s : ℝ)
    (h:X⁻¹*Y=embed u*cartanFrame (2*r)*embed v)
    (h':U⁻¹*V=embed a*cartanFrame (2*s)*embed b) :
    (((n:ℂ)+1)^2) * (∫g:rotations,
      conj (chartPhysical γ n X Y (ray g.1) (ray g.2)) *
      chartPhysical γ n U V (ray g.1) (ray g.2) ∂rotationMeasure) =
      ∑i:pairIx n, rotatedCarrier γ s n a b i.2 i.1 *
        conj (rotatedCarrier γ r n u v i.2 i.1) := by
  let F := fun g:rotations=>conj (chartPhysical γ n X Y (ray g.1) (reverseRay (ray g.2))) *
      chartPhysical γ n U V (ray g.1) (reverseRay (ray g.2))
  have E : (fun g:rotations=>conj (chartPhysical γ n X Y (ray g.1) (ray g.2)) *
      chartPhysical γ n U V (ray g.1) (ray g.2)) =
      fun g=>F (g * ((1:SU2),flipRay)) := by
    funext g
    change _ = conj (chartPhysical γ n X Y (ray (g.1*1)) (reverseRay (ray (g.2*flipRay)))) *
      chartPhysical γ n U V (ray (g.1*1)) (reverseRay (ray (g.2*flipRay)))
    rw [mul_one,reverse_flipRay]
  rw [E,integral_mul_right_eq_self]
  have C : conj (coherentPhase γ*(Real.pi:ℂ))*(coherentPhase γ*(Real.pi:ℂ))=1 := by
    rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,norm_mul,
      coherentPhase_norm,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
      inv_mul_cancel₀ Real.pi_ne_zero,one_pow,Complex.ofReal_one]
  have fE (g:rotations) : F g =
      packet n (fun i=>rotatedCarrier γ s n a b i.2 i.1) g *
        conj (packet n (fun i=>rotatedCarrier γ r n u v i.2 i.1) g) := by
    unfold F
    rw [matrix_physical_packet γ n X Y u v r h,matrix_physical_packet γ n U V a b s h']
    simp only [map_mul]
    calc
      _ = (conj (coherentPhase γ*(Real.pi:ℂ))*(coherentPhase γ*(Real.pi:ℂ)))*
        (packet n (fun i=>rotatedCarrier γ s n a b i.2 i.1) g *
        conj (packet n (fun i=>rotatedCarrier γ r n u v i.2 i.1) g)) := by
          simp only [map_mul]; ring
      _ = _ := by rw [C,one_mul]
  simp_rw [fE]
  rw [packet_cross,←mul_assoc,←mul_pow,mul_inv_cancel₀ (by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)),one_pow,one_mul]

#print axioms carrier_packet
#print axioms physical_cross
end
end LQG.SpinFoam.Magnetic
