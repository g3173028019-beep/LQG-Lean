import LQG.SpinFoam.BivalentHaar
import LQG.SpinFoam.SecondIntertwiner

/-! The genuine two-leg singlet in coherent polarization, including its
1/(2j+1) normalization. SU₂ pseudoreality converts Schur's sesquilinear
integral into the invariant holomorphic determinant contraction. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph Edge Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem antipode_inner (u v:Spinor):herm (antipode u) (antipode v)=conj (herm u v):=by
  simp [herm,antipode];ring
theorem antipode_bracket (u v:Spinor):herm (antipode u) v=areaDet u v:=by
  simp [herm,antipode,areaDet];ring
theorem inner_antipode (u v:Spinor):herm u (antipode v)= -(conj (areaDet u v)):=by
  simp [herm,antipode,areaDet];ring

theorem paired_singlet (n:ℕ){a b ξ η:Spinor}(ha:sizeSq a=1)(hb:sizeSq b=1)(hx:sizeSq ξ=1)(hy:sizeSq η=1):
 ((n:ℂ)+1)*(∫g:SU2,herm a (act g.val ξ)^n*herm b (act g.val η)^n ∂H)=
      (conj (areaDet a b)*areaDet ξ η)^n:=by
  have S:=independent_spinors n ha hx ((sizeSq_antipode _).trans hb) ((sizeSq_antipode _).trans hy)
  have D(g:SU2):conj (herm (antipode b) (act g.val (antipode η))^n)=herm b (act g.val η)^n:=by
    rw [←antipode_rotates,antipode_inner,map_pow,conj_conj]
  simp_rw [D] at S
  have br:herm (antipode η) ξ= -areaDet ξ η:=by rw [antipode_bracket];simp [areaDet];ring
  rw [inner_antipode,br,←mul_pow,neg_mul_neg] at S
  exact S

theorem parallel_legs_annihilate {n:ℕ}(hn:0<n){a b ξ η:Spinor}(ha:sizeSq a=1)(hb:sizeSq b=1)(hx:sizeSq ξ=1)(hy:sizeSq η=1)
    (parallel:areaDet ξ η=0):
 (∫g:SU2,herm a (act g.val ξ)^n*herm b (act g.val η)^n ∂H)=0:=by
  have S:=paired_singlet n ha hb hx hy
  rw [parallel,mul_zero,zero_pow hn.ne'] at S
  exact (mul_eq_zero.mp S).resolve_left (by exact_mod_cast (by positivity:(n:ℝ)+1≠0))

#print axioms paired_singlet
#print axioms parallel_legs_annihilate
end
end LQG.SpinFoam.Magnetic
