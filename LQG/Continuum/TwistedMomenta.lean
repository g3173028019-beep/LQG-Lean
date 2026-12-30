import LQG.Continuum.TwistColours
/-! Exact momentum shifts for the genuine adjoint twist on a periodic
four-torus (cf. García Pérez--González-Arroyo--Okawa 1406.5655 §2,
Eqs.11–13 for a particular symmetric family). Here the SU(2) twist is
specified by its four F₂² labels, with side s in lattice units. -/
noncomputable section
open Real Complex Matrix
open scoped BigOperators
namespace LQG.Continuum.Sheet.Twist
open LQG.Kinematics.Graph LQG.Continuum.Cube
def freq (s:ℕ) (n:ℤ) (p:F):ℝ:=(2*(n:ℝ)+(p.val:ℝ))*Real.pi/(s:ℝ)
def shift (v:Dir→Plane) (c:Fin 3) (i:Dir):F:=omega (v i) (code c)
def momentum (s:ℕ) (n:Dir→ℤ) (v:Dir→Plane) (c:Fin 3):Dir→ℝ:=
  fun i=>freq s (n i) (shift v c i)
def dotPhase (k:Dir→ℝ) (x:Site):ℝ:=∑j:Dir,(x j:ℝ)*k j
def wave (k:Dir→ℝ) (x:Site):ℂ:=Complex.exp ((dotPhase k x:ℂ)*Complex.I)
def adjC (g:SU2) (X:ColourMat):ColourMat:=g.val*X*(g⁻¹).val
def field (k:Dir→ℝ) (c:Fin 3) (x:Site):ColourMat:=wave k x • matrices c

theorem adjC_colour (a:Plane) (c:Fin 3):adjC (matrixOf a) (matrices c)=
    (colourSign (omega a (code c)):ℂ) • matrices c:=by
  have he:=congrArg (fun X:Lightlike.SpinFoam.su2=>(X:ColourMat)) (adjoint_colour a c)
  change adjC (matrixOf a) (matrices c)=colourSign (omega a (code c)) • matrices c at he
  rcases binary (omega a (code c)) with h|h <;> simpa [h,colourSign] using he

theorem scalar_boundary {s:ℕ} (hs:0<s) (n:ℤ) (b:F):
    Complex.exp (((s:ℂ)*(freq s n b:ℂ))*Complex.I)=(colourSign b:ℂ):=by
  have he:(s:ℂ)*(freq s n b:ℂ)*Complex.I=(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I)+
      (b.val:ℂ)*((Real.pi:ℂ)*Complex.I):=by
    unfold freq;push_cast;field_simp [show (s:ℂ)≠0 by exact_mod_cast hs.ne'] <;> ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I]
  rcases binary b with rfl|rfl
  · norm_num [colourSign,show (0:F).val=0 from rfl]
  · norm_num [colourSign,show (1:F).val=1 from rfl,Complex.exp_pi_mul_I]

theorem dot_shift (k:Dir→ℝ) (x:Site) (i:Dir) (r:ℤ):
    dotPhase k (x+Pi.single i r)=dotPhase k x+(r:ℝ)*k i:=by
  simp only [dotPhase,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h;simp [Pi.single_eq_of_ne h]
  · simp
theorem wave_step (k:Dir→ℝ) (x:Site) (i:Dir) (r:ℤ):
    wave k (x+Pi.single i r)=wave k x*Complex.exp (((r:ℂ)*(k i:ℂ))*Complex.I):=by
  unfold wave;rw [dot_shift];push_cast;rw [add_mul,Complex.exp_add]
theorem field_boundary {s:ℕ} (hs:0<s) (n:Dir→ℤ) (v:Dir→Plane) (c:Fin 3) (x:Site) (i:Dir):
    field (momentum s n v c) c (x+Pi.single i (s:ℤ))=
      adjC (matrixOf (v i)) (field (momentum s n v c) c x):=by
  unfold field;rw [wave_step]
  simp only [Int.cast_natCast,momentum,scalar_boundary hs]
  have hh:∀(u:SU2) (r:ℂ) (X:ColourMat),adjC u (r • X)=r • adjC u X:=by
    intro u r X;unfold adjC;rw [Matrix.mul_smul,Matrix.smul_mul]
  rw [hh,adjC_colour,mul_smul];rfl
#print axioms scalar_boundary
#print axioms field_boundary
end LQG.Continuum.Sheet.Twist
