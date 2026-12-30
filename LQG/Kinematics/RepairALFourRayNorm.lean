import LQG.Kinematics.RepairALMicroscopicTotalRay
import LQG.Canonical.HLLActualFluxNorm
import LQG.Canonical.HLLGaplessVolumeCommutator

/-! True finite arbitrary-depth four-ray magnetic AL block bounds.
The raw cubic has only twenty-four fixed signed products after the
proved microscopic regrouping. Norms are on the actual normalized
magnetic Hilbert blocks. -/
set_option maxHeartbeats 350000
noncomputable section
namespace LQG.Kinematics.ALFourRay
open Matrix Finset
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume LQG.Geometry.ALFinite
open LQG.Geometry.PauliGrasp LQG.Geometry.ALGauss LQG.Geometry.FluxTetrahedron
open LQG.Canonical.HLLActualFluxNorm
open scoped Matrix

variable {E:Type} [Fintype E] [LinearOrder E]

def rayFlux (n:E→ℕ) (r:E→Fin 4) (i:Fin 4) (a:Axis) : magnetic n→L[ℂ]magnetic n :=
  Matrix.toEuclideanCLM (𝕜:=ℂ) (rayLegs n r i a)

def spinBudget (n:E→ℕ) : ℝ := ∑ e, ((n e:ℝ)+1)

theorem rayFlux_norm (n:E→ℕ) (r:E→Fin 4) (i:Fin 4) (a:Axis) :
    ‖rayFlux n r i a‖≤spinBudget n := by
  have he : rayFlux n r i a=∑ e∈Finset.univ.filter (fun e=>r e=i), flux n e a := by
    unfold rayFlux rayLegs flux
    rw [map_sum]
  rw [he]
  calc
    _≤∑ e∈Finset.univ.filter (fun e=>r e=i), ‖flux n e a‖ := norm_sum_le _ _
    _≤∑ e∈Finset.univ.filter (fun e=>r e=i), ((n e:ℝ)+1) := Finset.sum_le_sum
      (fun e _=>flux_norm_linear n e a)
    _≤_ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>by positivity)

theorem rayFlux_comm_norm (n:E→ℕ) (r:E→Fin 4) (i j:Fin 4) (a b:Axis) :
    ‖rayFlux n r i a*rayFlux n r j b-rayFlux n r j b*rayFlux n r i a‖≤spinBudget n := by
  have hB : 0≤spinBudget n := by
    unfold spinBudget
    exact Finset.sum_nonneg (fun _ _=>by positivity)
  by_cases h:i=j
  · subst j
    have hh := congrArg (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=SpinBasis n)) (rayLegs_lie n r i a b)
    rw [show br (rayLegs n r i a) (rayLegs n r i b)=
      rayLegs n r i a*rayLegs n r i b-rayLegs n r i b*rayLegs n r i a from rfl,
      map_sub,map_mul,map_mul] at hh
    change ‖_ - _‖≤_
    unfold rayFlux
    rw [hh]
    cases a <;> cases b <;> simp only [rot,map_zero,map_neg,map_smul,norm_zero,norm_neg,norm_smul,Complex.norm_I,one_mul]
    all_goals first | exact hB | exact rayFlux_norm n r i _
  · have hh := congrArg (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=SpinBasis n)) (rayLegs_commute n r i j h a b)
    simp only [map_mul] at hh
    unfold rayFlux
    rw [hh,sub_self,norm_zero]
    exact hB

def rayTriple (i:Fin 4) : Triple (Fin 4) :=
  ![(0,1,2),(0,1,3),(0,2,3),(1,2,3)] i

def axisTriple (i:Fin 6) : Axis×Axis×Axis :=
  ![(Axis.x,Axis.y,Axis.z),(Axis.y,Axis.z,Axis.x),(Axis.z,Axis.x,Axis.y),
    (Axis.x,Axis.z,Axis.y),(Axis.z,Axis.y,Axis.x),(Axis.y,Axis.x,Axis.z)] i

def wordSign (i:Fin 6) : ℝ := if i.val<3 then 1 else -1

def cubicWeight (τ:Fin 4→V) (p:Fin 4×Fin 6) : ℂ :=
  (orientation τ (rayTriple p.1)*wordSign p.2:ℝ)

def cubicWord (n:E→ℕ) (r:E→Fin 4) (p:Fin 4×Fin 6) : magnetic n→L[ℂ]magnetic n :=
  rayFlux n r (rayTriple p.1).1 (axisTriple p.2).1*
  rayFlux n r (rayTriple p.1).2.1 (axisTriple p.2).2.1*
  rayFlux n r (rayTriple p.1).2.2 (axisTriple p.2).2.2

def actualCub (n:E→ℕ) (r:E→Fin 4) (τ:Fin 4→V) : magnetic n→L[ℂ]magnetic n :=
  Matrix.toEuclideanCLM (𝕜:=ℂ) (actualQ n (τ∘r))

theorem cubicWeight_norm (τ:Fin 4→V) (p:Fin 4×Fin 6) :
    ‖cubicWeight τ p‖≤1 := by
  unfold cubicWeight wordSign orientation
  dsimp only
  split_ifs <;> norm_num

private theorem signed_six {Y:Type*} [AddCommGroup Y] [Module ℂ Y] (K:ℂ) (A B C D E F:Y) :
    K • A+K • B+K • C+(-K) • D+(-K) • E+(-K) • F = K • (A+B+C-D-E-F) := by
  simp only [smul_add,smul_sub,neg_smul]
  abel

theorem actualCub_words (n:E→ℕ) (r:E→Fin 4) (τ:Fin 4→V) :
    actualCub n r τ = ∑ p:Fin 4×Fin 6, cubicWeight τ p • cubicWord n r p := by
  have hrow (i:Fin 4) :
      (∑ j:Fin 6, cubicWeight τ (i,j) • cubicWord n r (i,j)) =
        (orientation τ (rayTriple i):ℂ) • Matrix.toEuclideanCLM (𝕜:=ℂ) (grasp (rayLegs n r) (rayTriple i)) := by
    let A : Axis→Axis→Axis→magnetic n→L[ℂ]magnetic n := fun a b c=>
      rayFlux n r (rayTriple i).1 a*rayFlux n r (rayTriple i).2.1 b*rayFlux n r (rayTriple i).2.2 c
    let K := (orientation τ (rayTriple i):ℂ)
    have hleft : (∑ j:Fin 6, cubicWeight τ (i,j) • cubicWord n r (i,j)) =
      K • A .x .y .z+K • A .y .z .x+K • A .z .x .y+(-K) • A .x .z .y+(-K) • A .z .y .x+(-K) • A .y .x .z := by
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
      simp [cubicWeight,cubicWord,wordSign,axisTriple,K,A,neg_smul]
      <;> abel
    rw [hleft]
    unfold grasp
    simp only [map_add,map_sub,map_mul]
    change K • A .x .y .z+K • A .y .z .x+K • A .z .x .y+(-K) • A .x .z .y+(-K) • A .z .y .x+(-K) • A .y .x .z =
      K • (A .x .y .z+A .y .z .x+A .z .x .y-A .x .z .y-A .z .y .x-A .y .x .z)
    exact signed_six K _ _ _ _ _ _
  rw [Fintype.sum_prod_type]
  simp only [hrow,Finset.sum_congr]
  unfold actualCub
  rw [microscopic_grouped_eq]
  simp only [groupedOrientation,map_add,map_smul,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  simp [rayTriple]
  <;> abel

theorem cubicWord_norm (n:E→ℕ) (r:E→Fin 4) (p:Fin 4×Fin 6) (J:ℝ)
    (hJ:spinBudget n≤J) (hJ₀:0≤J) : ‖cubicWord n r p‖≤J^3 := by
  unfold cubicWord
  calc
    _≤‖rayFlux n r (rayTriple p.1).1 (axisTriple p.2).1*
      rayFlux n r (rayTriple p.1).2.1 (axisTriple p.2).2.1‖ *
      ‖rayFlux n r (rayTriple p.1).2.2 (axisTriple p.2).2.2‖ := norm_mul_le _ _
    _≤(J*J)*J := by
      gcongr
      · exact (norm_mul_le _ _).trans (mul_le_mul (rayFlux_norm _ _ _ _ |>.trans hJ)
          (rayFlux_norm _ _ _ _ |>.trans hJ) (norm_nonneg _) hJ₀)
      · exact (rayFlux_norm _ _ _ _).trans hJ
    _=_ := by ring

theorem actualCub_norm (n:E→ℕ) (r:E→Fin 4) (τ:Fin 4→V) (J:ℝ)
    (hJ:spinBudget n≤J) (hJ₀:0≤J) : ‖actualCub n r τ‖≤24*J^3 := by
  rw [actualCub_words]
  calc
    _≤∑ p:Fin 4×Fin 6, ‖cubicWeight τ p • cubicWord n r p‖ := norm_sum_le _ _
    _≤∑ p:Fin 4×Fin 6, J^3 := Finset.sum_le_sum (fun p _=>by
      rw [norm_smul]
      simpa using mul_le_mul (cubicWeight_norm τ p) (cubicWord_norm n r p J hJ hJ₀)
        (norm_nonneg _) (show (0:ℝ)≤1 by norm_num))
    _=_ := by norm_num

section Ring
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem comm3_bound (A B C D:H→L[ℂ]H) (J:ℝ) (hJ:0≤J)
    (hA:‖A‖≤J) (hB:‖B‖≤J) (hC:‖C‖≤J)
    (ha:‖A*D-D*A‖≤J) (hb:‖B*D-D*B‖≤J) (hc:‖C*D-D*C‖≤J) :
    ‖A*B*C*D-D*(A*B*C)‖≤3*J^3 := by
  have he : A*B*C*D-D*(A*B*C)=(A*B*(C*D-D*C))+(A*(B*D-D*B)*C)+((A*D-D*A)*B*C) := by noncomm_ring
  rw [he]
  have hnorm (x y z:H→L[ℂ]H) (hx:‖x‖≤J) (hy:‖y‖≤J) (hz:‖z‖≤J) :
      ‖x*y*z‖≤J^3 := by
    calc
      _≤‖x*y‖*‖z‖ := norm_mul_le _ _
      _≤(J*J)*J := mul_le_mul (by exact (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) hJ))
        hz (norm_nonneg _) (by positivity)
      _=_ := by ring
  have h1 := hnorm A B (C*D-D*C) hA hB hc
  have h2 := hnorm A (B*D-D*B) C hA hb hC
  have h3 := hnorm (A*D-D*A) B C ha hB hC
  calc
    _≤‖A*B*(C*D-D*C)+A*(B*D-D*B)*C‖+‖(A*D-D*A)*B*C‖ := norm_add_le _ _
    _≤_ := by
      have h4 := norm_add_le (A*B*(C*D-D*C)) (A*(B*D-D*B)*C)
      linarith
end Ring

theorem actualCub_flux_comm_norm (n:E→ℕ) (r:E→Fin 4) (τ:Fin 4→V)
    (i:Fin 4) (a:Axis) (J:ℝ) (hJ:spinBudget n≤J) (hJ₀:0≤J) :
    ‖actualCub n r τ*rayFlux n r i a-rayFlux n r i a*actualCub n r τ‖≤72*J^3 := by
  let D:=rayFlux n r i a
  have he : actualCub n r τ*D-D*actualCub n r τ=
    ∑ p:Fin 4×Fin 6, cubicWeight τ p • (cubicWord n r p*D-D*cubicWord n r p) := by
    rw [actualCub_words]
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,smul_sub]
    apply Finset.sum_congr rfl
    intro p _
    ext x
    simp
  change ‖actualCub n r τ*D-D*actualCub n r τ‖≤_
  rw [he]
  have hw (p:Fin 4×Fin 6) : ‖cubicWord n r p*D-D*cubicWord n r p‖≤3*J^3 := by
    let i₁ := (rayTriple p.1).1
    let i₂ := (rayTriple p.1).2.1
    let i₃ := (rayTriple p.1).2.2
    let a₁ := (axisTriple p.2).1
    let a₂ := (axisTriple p.2).2.1
    let a₃ := (axisTriple p.2).2.2
    exact comm3_bound (rayFlux n r i₁ a₁) (rayFlux n r i₂ a₂) (rayFlux n r i₃ a₃) D J hJ₀
      ((rayFlux_norm n r i₁ a₁).trans hJ) ((rayFlux_norm n r i₂ a₂).trans hJ)
      ((rayFlux_norm n r i₃ a₃).trans hJ) ((rayFlux_comm_norm n r i₁ i a₁ a).trans hJ)
      ((rayFlux_comm_norm n r i₂ i a₂ a).trans hJ) ((rayFlux_comm_norm n r i₃ i a₃ a).trans hJ)
  calc
    _≤∑ p:Fin 4×Fin 6, ‖cubicWeight τ p • (cubicWord n r p*D-D*cubicWord n r p)‖ := norm_sum_le _ _
    _≤∑ p:Fin 4×Fin 6, 3*J^3 := Finset.sum_le_sum (fun p _=>by
      rw [norm_smul]
      simpa using mul_le_mul (cubicWeight_norm τ p) (hw p) (norm_nonneg _) (by norm_num : (0:ℝ)≤1))
    _=_ := by norm_num; ring

#print axioms rayFlux_norm
#print axioms rayFlux_comm_norm
#print axioms actualCub_words
#print axioms actualCub_norm
#print axioms actualCub_flux_comm_norm
end LQG.Kinematics.ALFourRay
