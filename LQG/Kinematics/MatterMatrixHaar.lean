import LQG.Kinematics.MatterEndpointHaar
import LQG.Kinematics.MatterGraphColorStrata
import LQG.Kinematics.HaarRefinement
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Tactic
/-! Adapter to the actual normalized matrix SU(2) graph edge law. The
four quaternion translations used to prove the polynomial quadrature
lift to actual group elements on Haar, not a finite replacement for its
support. -/
noncomputable section
namespace LQG.Kinematics.Matter.MatrixHaar
open TwoPetal MeasureTheory
def cs : Scalars ℂ where
  bar:=star
  zero:=star_zero _
  one:=star_one _
  add:=star_add
  mul:=fun a b=>by rw [star_mul,mul_comm]
  neg:=star_neg
  twice:=fun _ h=>by linear_combination h/2
  involutive:=star_star
  i:=Complex.I
  isq:=Complex.I_mul_I
  bar_i:=Complex.conj_I
theorem positive:Positive cs:=by
  intro a b eq
  have er:=congrArg Complex.re eq
  change (a*star a+b*star b).re=0 at er
  rw [Complex.star_def,Complex.star_def,Complex.mul_conj,Complex.mul_conj] at er
  simp only [Complex.add_re,Complex.ofReal_re] at er
  exact ⟨Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg a,Complex.normSq_nonneg b]),
    Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg a,Complex.normSq_nonneg b])⟩
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def pick (g:Mat):M ℂ:=⟨g 0 0,g 0 1,g 1 0,g 1 1⟩
def matrix (a:M ℂ):Mat:=!![a.a,a.b;a.c,a.d]
theorem pick_matrix (a:M ℂ):pick (matrix a)=a:=rfl
theorem matrix_pick (a:Mat):matrix (pick a)=a:=by ext i j;fin_cases i <;> fin_cases j <;> rfl
theorem pick_one:pick (1:Mat)=M.eye:=by apply M.ext <;> decide
theorem pick_det (a:Mat):(pick a).det=a.det:=by rw [Matrix.det_fin_two];rfl
theorem pick_mul (a b:Mat):pick (a*b)=(pick a).prod (pick b):=by
  apply M.ext <;> simp [pick,M.prod,Matrix.mul_apply,Fin.sum_univ_two]
theorem pick_dagger (a:Mat):pick (star a)=dagger cs (pick a):=by
  apply M.ext <;> rfl
theorem encode_mem (a:Mat):Valid cs (pick a) ↔ a∈Matrix.specialUnitaryGroup (Fin 2) ℂ:=by
  rw [special_unitary,Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff',pick_det,
    ←pick_dagger,←pick_mul,←pick_one]
  constructor
  · rintro ⟨D,e⟩;exact ⟨by simpa only [matrix_pick] using congrArg matrix e,D⟩
  · rintro ⟨u,d⟩;exact ⟨d,congrArg pick u⟩
def encodeG (g:SU2):U cs:=⟨pick g.val,(encode_mem _).mpr g.property⟩
def liftG (g:U cs):SU2:=⟨matrix g.val,(encode_mem _).mp (by simpa only [pick_matrix] using g.property)⟩
theorem readLift (g:U cs):encodeG (liftG g)=g:=Subtype.ext (pick_matrix _)
theorem liftRead (g:SU2):liftG (encodeG g)=g:=Subtype.ext (matrix_pick _)
theorem encode_mul (g h:SU2):encodeG (g*h)=encodeG g*encodeG h:=Subtype.ext (pick_mul ..)
theorem push_left (g:U cs) (x:SU2):encodeG (liftG g*x)=g*encodeG x:=by rw [encode_mul,readLift]
theorem cont {f:U cs→ℂ} (p:BoundedPolynomial cs f):Continuous fun x:SU2=>f (encodeG x):=by
  induction p with
  | constant=>exact continuous_const
  | coeff i j=>cases i <;> cases j <;> exact continuous_subtypeVal.matrix_elem _ _
  | add _ _ h g=>exact h.add g
  | mul _ _ h g=>exact h.mul g
  | bar _ h=>exact continuous_star.comp h
  | @shift f _ g h=>
    simpa only [Function.comp_apply,push_left] using h.comp (continuous_const.mul continuous_id : Continuous fun x:SU2=>liftG g*x)
def linkHaar : LinkHaar cs where
  integral f:=∫g:SU2,f (encodeG g) ∂Graph.H
  const:=fun _=>by simp
  add:=fun f g=>integral_add ((cont f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((cont g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  left {f} _ g:=by
    simpa only [push_left] using integral_mul_left_eq_self (μ:=Graph.H) (fun x:SU2=>f (encodeG x)) (liftG g)
theorem physical_density (i j k l:Bool):
    (∫g:SU2,rawEntry cs i j k l (encodeG g)/2 ∂Graph.H)=δ i k*δ j l/4:=by
  have h:=reduced_density cs linkHaar i j k l
  change 4*(∫g:SU2,rawEntry cs i j k l (encodeG g) ∂Graph.H)=_ at h
  rw [integral_div];linear_combination h/8
#print axioms encode_mem
#print axioms physical_density
end LQG.Kinematics.Matter.MatrixHaar
