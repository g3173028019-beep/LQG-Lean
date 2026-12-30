import LQG.Continuum.MatrixDistribution
import LQG.Continuum.HalfSpinRelative
/-! The literal right-convolution by a normalized physical face on the compact
matrix group acts on *all matrix entries*, not just the characters. A Haar
conjugation twirl fixes the multiplier without diagonalizing or replacing the
signed class function by a heat kernel. -/
noncomputable section
open MeasureTheory Real Filter Polynomial
open scoped Topology Matrix
namespace LQG.Continuum.MatrixClass
open LQG.Kinematics.Graph Angular CenterResidue

theorem D_inv (n:ℕ) (h:SU2) : Spin.D n h⁻¹=(Spin.D n h)ᴴ := by
  change ((Lightlike.SU2.spinRep n h⁻¹).val)=_
  rw [map_inv];rfl

theorem D_conjugate (n:ℕ) (g h:SU2) :
    Spin.D n (h*g*h⁻¹)=Spin.conjugate (Spin.D n g) h := by
  rw [Spin.Dmul,Spin.Dmul,D_inv];rfl

theorem scalar_character (n:ℕ) (g:SU2) :
    (Spin.D n g).trace/(n+1:ℂ)=(((charPoly n).eval (su2HalfTr g) : ℝ):ℂ) := by
  change Spin.character n g/(n+1:ℂ)=_
  rw [su2Spin_character_eq_U]
  simp only [charPoly,Polynomial.eval_mul,Polynomial.eval_C,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one]
  push_cast;ring

theorem orbit_mean (n:ℕ) (a g:SU2) :
    Spin.mean (fun k:SU2=>Spin.D n (a*(k*g*k⁻¹))) =
      (((charPoly n).eval (su2HalfTr g):ℝ):ℂ) • Spin.D n a := by
  have he (k:SU2) : Spin.D n (a*(k*g*k⁻¹))=Spin.D n a*Spin.conjugate (Spin.D n g) k := by
    rw [Spin.Dmul,D_conjugate]
  rw [show (fun k:SU2=>Spin.D n (a*(k*g*k⁻¹)))=(fun k:SU2=>Spin.D n a*Spin.conjugate (Spin.D n g) k) from funext he]
  rw [Spin.mean_left _ (Spin.conjugate_continuous (Spin.D n g))]
  change Spin.D n a * Spin.twirl (Spin.D n g)=_
  rw [Spin.twirl_diagonal,scalar_character,Matrix.mul_smul,Matrix.mul_one]

/-- A real-linear probe includes both matrix quadratures. -/
theorem matrix_probe_average (n:ℕ) (a g:SU2) (i j:Spin.I n) (p:ℂ→L[ℝ]ℝ) :
    classAverage (fun u=>p (Spin.D n (a*u) i j)) g =
       ((charPoly n).eval (su2HalfTr g))*p (Spin.D n a i j) := by
  let f:=fun k:SU2=>Spin.D n (a*(k*g*k⁻¹)) i j
  have ec (k:SU2) : f k=(Spin.D n a * Spin.conjugate (Spin.D n g) k) i j := by
    dsimp [f];rw [Spin.Dmul,D_conjugate]
  have hu : Continuous (fun k:SU2=>Spin.D n a * Spin.conjugate (Spin.D n g) k) :=
    continuous_const.matrix_mul (Spin.conjugate_continuous _)
  have hc:Continuous f := (hu.matrix_elem i j).congr (fun k=>(ec k).symm)
  have h:=congrArg (fun M:Matrix (Spin.I n) (Spin.I n) ℂ => M i j) (orbit_mean n a g)
  change (∫ k,f k ∂H)=(((charPoly n).eval (su2HalfTr g):ℝ):ℂ) * Spin.D n a i j at h
  change (∫ k,p (f k) ∂H)=_
  rw [p.integral_comp_comm (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),h]
  change p (((charPoly n).eval (su2HalfTr g)) • (Spin.D n a i j))=_
  rw [map_smul];rfl

theorem group_eigen (l:ℝ) (m n:ℕ) (a:SU2) (i j:Spin.I n) (p:ℂ→L[ℝ]ℝ) :
    groupExpectation l m (fun u=>p (Spin.D n (a*u) i j)) = eigen l m n*p (Spin.D n a i j) := by
  let f := fun u:SU2=>p (Spin.D n (a*u) i j)
  let c := p (Spin.D n a i j)
  have hf:Continuous f:=p.continuous.comp (((Spin.Dc n).matrix_elem i j).comp (continuous_const.mul continuous_id))
  have e : classAverage f=fun g=>((charPoly n).eval (su2HalfTr g))*c := funext fun g=>matrix_probe_average n a g i j p
  have he : response l m (fun g=>((charPoly n).eval (su2HalfTr g))*c)=c*classMean l (fun x=>(charPoly n).eval x) m := by
    have e' (g:SU2) : height l m (su2HalfTr g)*(((charPoly n).eval (su2HalfTr g))*c) =
        c*(height l m (su2HalfTr g)*(charPoly n).eval (su2HalfTr g)) := by ring
    unfold response
    simp_rw [e']; rw [integral_const_mul]
    have hr := radial_response l m (f:=fun x=>(charPoly n).eval x) (charPoly n).continuous
    unfold response at hr
    rw [hr]
  have hden := radial_response l m (f:=fun _=>1) continuous_const
  change response l m f / response l m (fun _=>1) = eigen l m n*c
  rw [←response_classAverage l m hf,e,he,hden]
  unfold eigen expectation;ring

def groupStep (l:ℝ) (m:ℕ) (f:SU2→ℝ) (a:SU2) := groupExpectation l m (fun u=>f (a*u))
def repeatStep (l:ℝ) (m:ℕ) (f:SU2→ℝ) : ℕ→SU2→ℝ
 | 0=>f
 | N+1=>groupStep l m (repeatStep l m f N)

theorem step_linear_scalar (l c:ℝ) (m:ℕ) (f:SU2→ℝ) (a:SU2) :
    groupStep l m (fun u=>c*f u) a=c*groupStep l m f a := by
  unfold groupStep groupExpectation response
  have he (g:SU2) : height l m (su2HalfTr g)*(c*f (a*g))=c*(height l m (su2HalfTr g)*f (a*g)) := by ring
  simp_rw [he]; rw [integral_const_mul];ring

theorem iterated_group_eigen (l:ℝ) (m n N:ℕ) (a:SU2) (i j:Spin.I n) (p:ℂ→L[ℝ]ℝ) :
    repeatStep l m (fun u=>p (Spin.D n u i j)) N a=(eigen l m n)^N*p (Spin.D n a i j) := by
  induction N generalizing a with
  | zero=>simp [repeatStep]
  | succ N ih=>
      change groupStep l m (repeatStep l m (fun u=>p (Spin.D n u i j)) N) a=_
      rw [funext ih,step_linear_scalar]
      change _*groupExpectation l m (fun u=>p (Spin.D n (a*u) i j))=_
      rw [group_eigen,pow_succ];ring

#print axioms orbit_mean
#print axioms group_eigen
#print axioms iterated_group_eigen
end LQG.Continuum.MatrixClass
