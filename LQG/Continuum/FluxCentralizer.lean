import LQG.Continuum.TorusFlux
/-! Projectively flat SU(2) holonomies on the four-torus. This first
leaf works with the true defining complex matrices. The centralizer of
a noncentral SU(2) element is commutative; no abstract Lie-rank input. -/
noncomputable section
open Matrix
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph LQG.Continuum.Cube MatrixClass
private theorem offDiagonal {z:ℂ} (h:z≠star z) {hz:z*star z=1} (g:SU2)
    (hg:Lightlike.SU2.torus z hz*g=g*Lightlike.SU2.torus z hz):
    g.val 0 1=0 ∧ g.val 1 0=0:=by
  have he:diagonal ![z,star z]*g.val=g.val*diagonal ![z,star z]:=congrArg Subtype.val hg
  have e:=congrFun (congrFun he 0) 1
  have f:=congrFun (congrFun he 1) 0
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal] at e f
  change z*g.val 0 1=g.val 0 1*star z at e
  change star z*g.val 1 0=g.val 1 0*z at f
  exact ⟨(mul_eq_zero.mp (show (z-star z)*g.val 0 1=0 by linear_combination e)).resolve_left (sub_ne_zero.mpr h),
    (mul_eq_zero.mp (show (z-star z)*g.val 1 0=0 by linear_combination -f)).resolve_left (sub_ne_zero.mpr h)⟩

private theorem scalar_torus {z:ℂ} (hz:z*star z=1) (h:z=star z) (g:SU2):
    Lightlike.SU2.torus z hz*g=g*Lightlike.SU2.torus z hz:=by
  apply Subtype.ext
  change diagonal ![z,star z]*g.val=g.val*diagonal ![z,star z]
  rw [←h];ext i j;fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]

theorem commuting_centralizer (A B C D:SU2) (hb:A*B≠B*A) (hc:A*C=C*A)
    (hd:A*D=D*A):C*D=D*C:=by
  obtain ⟨k,z,hz,hA⟩:=exists_conj_torus A
  let e:=MulAut.conj k⁻¹
  have ha:e A=Lightlike.SU2.torus z hz:=by
    change k⁻¹*A*(k⁻¹)⁻¹=_
    rw [hA];group
  have carry (U:SU2) (h:A*U=U*A):Lightlike.SU2.torus z hz*e U=e U*Lightlike.SU2.torus z hz:=by
    simp only [←ha,←map_mul,h]
  have hneq:z≠star z:=by
    intro hh;apply hb;apply e.injective
    simpa only [map_mul,ha] using scalar_torus hz hh (e B)
  obtain ⟨c01,c10⟩:=offDiagonal hneq (e C) (carry C hc)
  obtain ⟨d01,d10⟩:=offDiagonal hneq (e D) (carry D hd)
  apply e.injective
  rw [map_mul,map_mul]
  apply Subtype.ext
  change (e C).val*(e D).val=(e D).val*(e C).val
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,c01,c10,d01,d10,mul_comm]
#print axioms commuting_centralizer
end LQG.Continuum.Sheet
