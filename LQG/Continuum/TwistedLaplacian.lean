import LQG.Continuum.TwistedMomenta
/-! The *actual* nearest-neighbor adjoint Laplacian in the gauge with
constant transition matrices. The color plane waves satisfy the twisted
boundary law in TwistedMomenta. This is a kinematic eigenmode construction,
not an interacting mass gap. Lattice spacing is one. -/
noncomputable section
open Real Complex Matrix
open scoped BigOperators
namespace LQG.Continuum.Sheet.Twist
open LQG.Continuum.Cube
def laplace (ψ:Site → ColourMat) (x:Site):ColourMat:=
  ∑i:Dir,((2:ℂ) • ψ x-ψ (x+Pi.single i 1) -ψ (x+Pi.single i (-1)))
def energy (k:Dir→ℝ):ℝ:=∑i:Dir,4*(Real.sin (k i/2))^2
private theorem pair (u:ℝ):Complex.exp ((u:ℂ)*Complex.I)+Complex.exp ((-(u:ℂ))*Complex.I)=2*(Real.cos u:ℂ):=by
  rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos];ring
private theorem coeff (w:ℂ) (u:ℝ):2*w-w*Complex.exp ((u:ℂ)*Complex.I)-
    w*Complex.exp (-(u:ℂ)*Complex.I)=(4*(Real.sin (u/2):ℂ)^2)*w:=by
  have hr:2-2*Real.cos u=4*Real.sin (u/2)^2:=by
    have he:=Real.cos_two_mul_eq_one_sub (u/2)
    rw [show 2*(u/2)=u by ring] at he;linarith
  have h: (2:ℂ)-2*(Real.cos u:ℂ)=4*(Real.sin (u/2):ℂ)^2:=by exact_mod_cast hr
  calc _=(2-(Complex.exp ((u:ℂ)*Complex.I)+Complex.exp (-(u:ℂ)*Complex.I)))*w:=by ring
       _=_:=by rw [pair,h]

theorem plane_eigen (k:Dir→ℝ) (c:Fin 3) (x:Site):laplace (field k c) x=(energy k:ℂ) • field k c x:=by
  have loc (i:Dir):(2:ℂ) • field k c x -field k c (x+Pi.single i 1)-field k c (x+Pi.single i (-1))=
      (4*(Real.sin (k i/2):ℂ)^2) • field k c x:=by
    unfold field;rw [wave_step,wave_step]
    simp only [Int.cast_one,Int.cast_neg,one_mul,neg_one_mul,←mul_smul,←sub_smul,coeff]
  unfold laplace energy
  simp_rw [loc]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow,Finset.sum_smul]
theorem field_nonzero (k:Dir→ℝ) (c:Fin 3):field k c 0 ≠ 0:=by
  have hz:wave k 0=1:=by simp [wave,dotPhase]
  rw [field,hz,one_smul]
  fin_cases c
  · intro h;have he:=congrFun (congrFun h 0) 0;simp [matrices] at he
  · intro h;have he:=congrFun (congrFun h 0) 1;simp [matrices] at he
  · intro h;have he:=congrFun (congrFun h 0) 1;simp [matrices] at he
#print axioms plane_eigen
#print axioms field_nonzero
end LQG.Continuum.Sheet.Twist
