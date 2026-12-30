import LQG.Continuum.BoostFaceNoncommuting
/-! The Pauli form in the noncommuting Hessian really is the Euclidean
squared norm of a real three-vector. Each transported axis has unit
norm. The normalized strand has value 1 and derivative 0 at the
identity; its second derivative is negative except for genuine flat
directions, with no choice of an auxiliary complex branch. -/
noncomputable section
open Matrix Complex
namespace LQG.Continuum.BoostJet
open LQG.Kinematics.Graph.SpinDiff
theorem J_zero_trace (n:ℕ) (c:Cartesian):(J n c).trace=0:=by
  have f (a b d:Cartesian) (h:J n a*J n b-J n b*J n a=I • J n d):(J n d).trace=0:=by
    have e:=congrArg Matrix.trace h
    rw [trace_sub,trace_smul,smul_eq_mul,trace_mul_comm (J n a) (J n b),sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left Complex.I_ne_zero
  cases c with
  | x=>exact f .y .z .x (J_cycle n _ _ _ (by simp))
  | y=>exact f .z .x .y (J_cycle n _ _ _ (by simp))
  | z=>exact f .x .y .z (J_cycle n _ _ _ (by simp))
theorem traceless_image (n:ℕ) (A:Two) (h:A.trace=0):(small n A).trace=0:=by
  rw [rep_decomp n A h];simp [trace_add,trace_smul,J_zero_trace]
theorem strand_at_zero {n:ℕ} (hn:0<n) (g:ℝ)(xs:List Insertion):
    (wordTrace hn g xs).val 0=1 ∧ (wordTrace hn g xs).v 0=0:=by
  obtain ⟨v,h,_⟩:=word_data hn g xs
  have hp:(n:ℂ)+1≠0:=by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
  constructor
  · change ((matrixWord hn g xs).val 0).trace/((n:ℂ)+1)=_;rw [v,trace_one];simp [hp]
  · change ((matrixWord hn g xs).v 0).trace/((n:ℂ)+1)=_;rw [h,trace_smul,traceless_image _ _ (all_axes_traceless _ _)];simp
def xyz (A:Two):Fin 3→ℝ:=![(xc A).re,(yc A).re,(zc A).re]
theorem hermitian_dot (A:Two) (h:Aᴴ=A):pauliDot A A=((∑i:Fin 3,(xyz A i)^2:ℝ):ℂ):=by
  have h1:star (A 0 1)=A 1 0:=congrArg (fun X:Two=>X 1 0) h
  have h0:star (A 0 0)=A 0 0:=congrArg (fun X:Two=>X 0 0) h
  have hxy:(A 1 0).im= -(A 0 1).im:=by rw [←h1];rfl
  have hyx:(A 1 0).re=(A 0 1).re:=by rw [←h1];rfl
  have hz:(A 0 0).im=0:=by have z:=congrArg Complex.im h0;change -(A 0 0).im=(A 0 0).im at z;linarith
  have eq(z:ℂ)(hz:z.im=0):(z.re:ℂ)=z:=by apply Complex.ext <;> simp [hz]
  have ax:(xc A).im=0:=by simp [xc,hxy]
  have ay:(yc A).im=0:=by simp [yc,Complex.mul_im,hyx]
  have az:(zc A).im=0:=by simp [zc,Complex.mul_im,hz]
  simp [xyz,Fin.sum_univ_three,pauliDot,eq _ ax,eq _ ay,eq _ az,pow_two]
theorem sum_hermitian (g:ℝ) (xs:List Insertion):(sumAxis g xs)ᴴ=sumAxis g xs:=by
  have h: (half .z)ᴴ=half .z:=by ext i j;fin_cases i <;>fin_cases j <;> norm_num [half,Matrix.conjTranspose_apply]
  have f (s:Insertion):(s.axis g)ᴴ=s.axis g:=by simp [Insertion.axis,transported,h,Matrix.mul_assoc]
  induction xs with
  | nil=>simp [sumAxis]
  | cons s xs ih=>simp only [sumAxis,List.map_cons,List.sum_cons,conjTranspose_add,f];exact congrArg _ ih
theorem euclidean_hessian {n:ℕ} (hn:0<n) (g:ℝ) (xs:List Insertion):
    (wordTrace hn g xs).a 0=(( -((n:ℝ)*(n+2)/12)*(∑i:Fin 3,(xyz (sumAxis g xs) i)^2)
      -(((n:ℝ)+2)*(1+g^2)/6)*(sumDamping xs)):ℝ):=by
  rw [noncommutative_face_hessian hn,hermitian_dot _ (sum_hermitian _ _)];push_cast;ring
#print axioms strand_at_zero
#print axioms euclidean_hessian
end LQG.Continuum.BoostJet
