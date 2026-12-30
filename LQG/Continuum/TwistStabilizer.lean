import LQG.Continuum.TwistPfaffian
/-! The actual compact stabilizer of a projectively flat connection
with any genuinely anticommuting pair of cycle holonomies is precisely
{±I}. This statement is about all representatives, not only the explicit
quaternion seam configurations. -/
noncomputable section
open Matrix
namespace LQG.Continuum.Sheet.Twist
open LQG.Kinematics.Graph LQG.Continuum.MatrixClass
abbrev M2:=Matrix (Fin 2) (Fin 2) ℂ

theorem matrix_center {g:SU2} (h:∀w:SU2,g*w=w*g):g=1∨g=Lightlike.SU2.negOne:=by
  let D:M2:=diagonal ![Complex.I,star Complex.I]
  let J:M2:=!![0,-(1:ℂ);1,0]
  have hi:g.val*D=D*g.val:=congrArg Subtype.val (h qI)
  have hj:g.val*J=J*g.val:=by
    have he:=congrArg Subtype.val (h qJ)
    change g.val*(su2OfColumn 0 1 _).val=(su2OfColumn 0 1 _).val*g.val at he
    simpa [J,su2OfColumn_coe] using he
  have e:=congrFun (congrFun hi 0) 1
  have f:=congrFun (congrFun hi 1) 0
  simp [D,Matrix.diagonal_mul,Matrix.mul_diagonal] at e f
  have z1:g.val 0 1=0:=by
    have hh:(2*Complex.I)*g.val 0 1=0:=by linear_combination -e
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have z2:g.val 1 0=0:=by
    have hh:(2*Complex.I)*g.val 1 0=0:=by linear_combination f
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have eq:=congrFun (congrFun hj 0) 1
  have he:g.val 0 0=g.val 1 1:=by
    simpa [J,Matrix.mul_apply,Fin.sum_univ_two] using eq
  have hd: g.val.det=1:=(Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  have hs:g.val 1 1^2=1:=by simpa [Matrix.det_fin_two,z1,z2,he,pow_two] using hd
  rcases sq_eq_one_iff.mp hs with hp|hp
  · left;apply Subtype.ext
    change g.val=(1:M2)
    ext i j;fin_cases i <;> fin_cases j <;> simp [he,z1,z2,hp]
  · right;apply Subtype.ext
    rw [Lightlike.SU2.negOne_coe]
    ext i j;fin_cases i <;> fin_cases j <;> simp [he,z1,z2,hp]

theorem centralizer_pair {A B g:SU2} (hab:A*B≠B*A) (ha:g*A=A*g) (hb:g*B=B*g):g=1∨g=Lightlike.SU2.negOne:=by
  apply matrix_center;intro w;by_contra h;exact hab (commuting_centralizer g w A B h ha hb)
theorem nonzero_stabilizer {A B g:SU2} (h:Rel 1 A B):
    (g*A=A*g ∧ g*B=B*g) ↔ g=1∨g=Lightlike.SU2.negOne:=by
  constructor
  · rintro ⟨ha,hb⟩;apply centralizer_pair _ ha hb
    intro k;exact one_ne_zero (h.unique (rel_zero.mpr k))
  · rintro (rfl|rfl)
    · simp
    · simpa only [←phase_one] using And.intro (phase_comm 1 A) (phase_comm 1 B)
#print axioms matrix_center
#print axioms nonzero_stabilizer
end LQG.Continuum.Sheet.Twist
