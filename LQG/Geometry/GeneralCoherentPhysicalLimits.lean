import LQG.Geometry.GeneralCoherentPhysicalMonomials
import LQG.Geometry.GeneralCoherentPolynomial
namespace LQG.Geometry.GeneralCoherentPhysicalLimits
noncomputable section
open Matrix Finset Complex Filter
open scoped Topology
open LQG.Kinematics.Graph
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.GeneralGraspCasimir (dot)
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.GeneralCoherentEnvelope (equalSpins normal FrameLower Closed)
open LQG.Geometry.GeneralCoherentPhysicalMonomials
open LQG.Geometry.GeneralCoherentInsertions (normalizedMonomial)
open LQG.Geometry.GeneralCoherentLocalBounds (μ)
open LQG.Geometry.GeneralCoherentCoefficientBound (classicalFactor classicalCoeff)
open LQG.Geometry.GeneralCoherentPolynomial (polynomial classical poly_limit)
open LQG.Geometry.GeneralCoherentReadout (reading)
open LQG.Geometry.CoherentGraspReadout (axisCoord)
open LQG.Geometry.FluxTetrahedron (jac)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem pairClassical (u:ι→SU2) (i j:ι) (hij:i≠j) (a b:Axis) : classicalCoeff u (pairChoice i j a b)=(μ u i a:ℂ)*(μ u j b:ℂ) := by
  unfold classicalCoeff
  have h (l:ι):classicalFactor u l (pairChoice i j a b l)=(if l=i then (μ u i a:ℂ) else 1)*(if l=j then (μ u j b:ℂ) else 1) := by
    by_cases hl:l=i
    · subst l;simp [pairChoice,classicalFactor,hij]
    · by_cases hl':l=j
      · subst l;simp [pairChoice,classicalFactor,hij.symm]
      · simp [pairChoice,classicalFactor,hl,hl']
  simp_rw [h,prod_mul_distrib]
  simp only [Fintype.prod_ite_eq']

theorem tripleClassical (u:ι→SU2) (i j k:ι) (hij:i≠j) (hik:i≠k) (hjk:j≠k) (a b c:Axis) : classicalCoeff u (tripleChoice i j k a b c)=(μ u i a:ℂ)*(μ u j b:ℂ)*(μ u k c:ℂ) := by
  unfold classicalCoeff
  have h (l:ι):classicalFactor u l (tripleChoice i j k a b c l)=(if l=i then (μ u i a:ℂ) else 1)*(if l=j then (μ u j b:ℂ) else 1)*(if l=k then (μ u k c:ℂ) else 1) := by
    by_cases hl:l=i
    · subst l;simp [tripleChoice,classicalFactor,hij,hik]
    · by_cases hl':l=j
      · subst l;simp [tripleChoice,classicalFactor,hij.symm,hjk]
      · by_cases hl'':l=k
        · subst l;simp [tripleChoice,classicalFactor,hik.symm,hjk.symm]
        · simp [tripleChoice,classicalFactor,hl,hl',hl'']
  simp_rw [h,prod_mul_distrib]
  simp only [Fintype.prod_ite_eq']

def ax : Fin 3→Axis := ![.x,.y,.z]
def dotAxes (i j:ι) (p:Fin 3) := pairChoice i j (ax p) (ax p)
def graspDirections : Fin 6→Axis×Axis×Axis := ![(.x,.y,.z),(.y,.z,.x),(.z,.x,.y),(.x,.z,.y),(.z,.y,.x),(.y,.x,.z)]
def graspAxes (i j k:ι) (p:Fin 6) := tripleChoice i j k (graspDirections p).1 (graspDirections p).2.1 (graspDirections p).2.2
def signs : Fin 6→ℂ := ![1,1,1,-1,-1,-1]

theorem dot_poly (n:ℕ) (i j:ι) (hij:i≠j) : polynomial n (dotAxes i j) (fun _=>1)=scaledDot n i j := by
  simp only [polynomial,dotAxes,Fin.sum_univ_three,one_smul,←mono_pair n i j hij,ax,scaledDot,dot,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons]

theorem grasp_poly (n:ℕ) (i j k:ι) (hij:i≠j) (hik:i≠k) (hjk:j≠k) : polynomial n (graspAxes i j k) signs=scaledGrasp n i j k := by
  rw [polynomial,Fin.sum_univ_six]
  simp [graspAxes,graspDirections,signs,←mono_triple n i j k hij hik hjk,scaledGrasp,grasp,sub_eq_add_neg]

theorem dot_classical (u:ι→SU2) (i j:ι) (hij:i≠j) : classical u (dotAxes i j) (fun _=>1)=(((normal u i ⬝ᵥnormal u j)/4:ℝ):ℂ) := by
  rw [classical,Fin.sum_univ_three]
  simp [dotAxes,ax,pairClassical u i j hij,μ,axisCoord,vec3_dotProduct]
  push_cast
  ring

theorem grasp_classical (u:ι→SU2) (i j k:ι) (hij:i≠j) (hik:i≠k) (hjk:j≠k) : classical u (graspAxes i j k) signs=(((jac (normal u i) (normal u j) (normal u k))/8:ℝ):ℂ) := by
  rw [classical,Fin.sum_univ_six]
  simp [graspAxes,graspDirections,signs,tripleClassical u i j k hij hik hjk,μ,axisCoord,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
  push_cast
  ring

theorem dot_limit (u:ι→SU2) (he:Even (Fintype.card ι)) (hc:Closed u) {γ:ℝ} (hg:0<γ) (hf:FrameLower u γ) (i j:ι) (hij:i≠j) : Tendsto (fun n:ℕ=>reading u (n+1) (scaledDot (n+1) i j)) atTop (𝓝 (((normal u i ⬝ᵥnormal u j)/4:ℝ):ℂ)) := by
  have hH(n:ℕ) (hn:0<n):(polynomial n (dotAxes i j) (fun _=>1))ᴴ=polynomial n (dotAxes i j) (fun _=>1) := by rw [dot_poly n i j hij];exact dot_herm n i j hij
  have hG(n:ℕ) (hn:0<n) (v:SpinBasis (equalSpins (ι:=ι) n)→ℂ) (hv:gauss (geomLegs (equalSpins n)) v):gauss (geomLegs (equalSpins n)) (polynomial n (dotAxes i j) (fun _=>1)*ᵥv) := by rw [dot_poly n i j hij];exact dot_closed n i j v hv
  have h:=poly_limit u he hc hg hf (dotAxes i j) (fun _=>1) hH hG
  simpa only [dot_poly _ i j hij,dot_classical u i j hij] using h

theorem grasp_limit (u:ι→SU2) (he:Even (Fintype.card ι)) (hc:Closed u) {γ:ℝ} (hg:0<γ) (hf:FrameLower u γ) (i j k:ι) (hij:i≠j) (hik:i≠k) (hjk:j≠k) : Tendsto (fun n:ℕ=>reading u (n+1) (scaledGrasp (n+1) i j k)) atTop (𝓝 (((jac (normal u i) (normal u j) (normal u k))/8:ℝ):ℂ)) := by
  have hH(n:ℕ) (hn:0<n):(polynomial n (graspAxes i j k) signs)ᴴ=polynomial n (graspAxes i j k) signs := by rw [grasp_poly n i j k hij hik hjk];exact grasp_herm n i j k hij hik hjk
  have hG(n:ℕ) (hn:0<n) (v:SpinBasis (equalSpins (ι:=ι) n)→ℂ) (hv:gauss (geomLegs (equalSpins n)) v):gauss (geomLegs (equalSpins n)) (polynomial n (graspAxes i j k) signs*ᵥv) := by rw [grasp_poly n i j k hij hik hjk];exact grasp_closed n i j k v hv
  have h:=poly_limit u he hc hg hf (graspAxes i j k) signs hH hG
  simpa only [grasp_poly _ i j k hij hik hjk,grasp_classical u i j k hij hik hjk] using h
#print axioms dot_poly
#print axioms grasp_poly
#print axioms dot_limit
#print axioms grasp_limit
end
end LQG.Geometry.GeneralCoherentPhysicalLimits
