import LQG.SpinFoam.BoundaryCoherentBasis
import LQG.SpinFoam.GeometricFace
import LQG.SpinFoam.MagneticProbes

/-! At every point of the actual four-Haar, ten-CP¹ integrand, its four
open boundary legs are precisely the four given spins. No assumed spectral
truncation or fictitious magnetic replacement of the Lorentzian kernel. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

theorem leg_index (i : Fin 4) : sideIndex (leg i)=i := by simp [leg,sideIndex]

theorem reconstruct_leg (e : Face) (he : e.val.1=0) : leg (sideIndex e)=e := by
  apply Subtype.ext;apply Prod.ext
  · exact he.symm
  · exact Fin.succ_pred _ (right_nonzero e)

theorem leg_prod (v : Fin 4→ℂ) :
    (∏ e : Face,if e.val.1=0 then v (sideIndex e) else 1)=∏ i,v i := by
  classical
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one,mul_one]
  have he : univ.filter (fun e : Face => e.val.1=0)=univ.image leg := by
    ext e
    simp only [mem_filter,mem_univ,true_and,mem_image,exists_prop]
    constructor
    · intro h;exact ⟨_,reconstruct_leg _ h⟩
    · rintro ⟨i,rfl⟩;rfl
  rw [he,Finset.prod_image]
  · simp_rw [leg_index]
  · intro x _ y _ H;simpa [leg_index] using congrArg sideIndex H

def sourceMag (n : ℕ) (z : Spinor) (hz : z≠(0,0)) (p : Fin (n+1)) : ℂ :=
  ((Real.sqrt (sizeSq z):ℂ)^n)*conj (D n (lift (unitRay z) (unitRay_norm hz)) p 0)

theorem source_expansion (n : ℕ) {z : Spinor} (hz : z≠(0,0)) (g : SU2) :
    herm z (ray g)^n=∑ p,sourceMag n z hz p * D n g p 0 := by
  have HH := spinor_overlap n (unitRay_norm hz) g
  have HP : (↑(Real.sqrt (sizeSq z)):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (sizeSq_pos hz)).ne'
  calc
    _ = (↑(Real.sqrt (sizeSq z)):ℂ)^n * herm (unitRay z) (ray g)^n := by
      simp [unitRay,herm_scale_left,mul_pow,←mul_assoc,HP]
    _ = _ := by rw [HH,Finset.mul_sum];apply Finset.sum_congr rfl;intro p _;unfold sourceMag;ring

/-- All source-spinor-independent factors, including the genuine projective
measure denominator and complex boost phase. -/
def faceRest (γ : ℝ) (D : Boundary) (G : Fin 4→Frame) (e : Face) (u : ℂ) : ℂ :=
  let n:=D.twoSpin e
  let a:=transport (fixLast G e.val.1) (chart u)
  let b:=transport (fixLast G e.val.2) (chart u)
  (coherentPhase γ*((n:ℂ)+1)) *
    (exp (↑(γ*((n:ℝ)/2)*Real.log (sizeSq b/sizeSq a))*Complex.I) *
      (herm (antipode (D.sink e)) b/(Real.sqrt (sizeSq a*sizeSq b):ℂ))^n)/
        ((sizeSq a*sizeSq b:ℝ):ℂ)

theorem factor_face (γ : ℝ) (D : Boundary) (G : Fin 4→Frame) (e : Face) (u : ℂ) :
    weightedFace γ D G e u=faceRest γ D G e u*
       herm (transport (fixLast G e.val.1) (chart u)) (D.source e)^(D.twoSpin e) := by
  unfold weightedFace chartDensity eprlIntegrand coherentKernel angular faceRest
  dsimp only
  simp_rw [div_pow,mul_pow]
  ring

theorem raw_magnetic (γ : ℝ) (D : Boundary) (G : Fin 4→Frame) (z : Face→ℂ) :
    hasMagnetic (localSpins D) (fun u => ∏ e,weightedFace γ (atJoint D u) G e (z e)) := by
  classical
  let a (e : Face) := transport (fixLast G e.val.1) (chart (z e))
  have ha (e : Face) : a e≠(0,0) := transport_ne_zero _ (chart_ne _)
  let C (e : Face) := if e.val.1=0 then faceRest γ D G e (z e) else weightedFace γ D G e (z e)
  let A (i : Fin 4) (p : Fin (localSpins D i+1)) := sourceMag _ (a (leg i)) (ha _) p
  refine ⟨fun p => (∏ e,C e) * ∏ i,A i (p i),?_⟩
  intro u
  let v (i : Fin 4) := ∑ p,A i p * LQG.Kinematics.Graph.Spin.D (localSpins D i) (u i) p 0
  have each (e : Face) : weightedFace γ (atJoint D u) G e (z e)=
      C e*(if e.val.1=0 then v (sideIndex e) else 1) := by
    by_cases h : e.val.1=0
    · obtain ⟨i,hi⟩ : ∃ i,leg i=e := ⟨_,reconstruct_leg e h⟩
      subst e
      rw [factor_face]
      simp only [C,show (leg i).val.1=0 from rfl,if_true,leg_index]
      have he := source_expansion (D.twoSpin (leg i)) (ha (leg i)) (u i)
      change faceRest γ D G (leg i) (z (leg i)) * herm (a (leg i)) ((atJoint D u).source (leg i)) ^ (D.twoSpin (leg i))=_
      have hs : (atJoint D u).source (leg i)=ray (u i) := by simp [atJoint,leg_index,leg,sideIndex]
      rw [hs,he];rfl
    · simp only [C,h,if_false,mul_one]
      rw [factor_face,factor_face γ D]
      simp [atJoint,h,faceRest]
  simp_rw [each]
  rw [Finset.prod_mul_distrib,leg_prod]
  change (∏ e,C e)*(∏ i,∑ p,A i p*LQG.Kinematics.Graph.Spin.D (localSpins D i) (u i) p 0)=_
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro p _
  rw [Finset.prod_mul_distrib]
  unfold coherentBasis
  ring

#print axioms raw_magnetic
#print axioms source_expansion
end
end LQG.SpinFoam.Edge
