import LQG.Kinematics.UnresolvedWilsonSchurChannel
/-! Concrete matrix-Haar companion: exact compact SU(2) graph law for a
heat character cutoff on the commutator, with arbitrary class coefficients
(including a central puncture). Only intended as a bounded Mathlib target. -/
noncomputable section
namespace LQG.Kinematics.Graph.TorusFlat
open MeasureTheory Spin
open scoped Matrix
def W (x y:SU2):SU2:=x*y*x⁻¹*y⁻¹
theorem inverse_character (n:ℕ)(y:SU2):character n y⁻¹=star (character n y):=by
 simp [character,Dinv,Matrix.trace,Matrix.diag,Matrix.conjTranspose_apply]
theorem schur_handle (n:ℕ)(y:SU2):
 (∫x:SU2,character n (W x y) ∂H)=
 (character n y*star (character n y))/(n+1:ℂ):=by
 change HiddenSchur.channel y (character n) y⁻¹=_
 rw [HiddenSchur.spectral,inverse_character];ring
theorem haar_handle (n:ℕ):
 (∫y:SU2,(∫x:SU2,character n (W x y) ∂H) ∂H)=(n+1:ℂ)⁻¹:=by
 simp_rw [schur_handle,div_eq_mul_inv]
 rw [integral_mul_const,character_orthonormal];simp
def cutoff (a:ℕ→ℂ)(N:ℕ)(u:SU2):ℂ:=
 ∑n∈Finset.range N,(n+1:ℂ)*a n*character n u
theorem conditional_cutoff (a:ℕ→ℂ)(N:ℕ)(y:SU2):
 (∫x:SU2,cutoff a N (W x y) ∂H)=
 ∑n∈Finset.range N,a n*(character n y*star (character n y)):=by
 unfold cutoff
 rw [integral_finsetSum]
 · apply Finset.sum_congr rfl;intro n _
   rw [integral_const_mul,schur_handle]
   field_simp [show (n+1:ℂ)≠0 by exact_mod_cast Nat.succ_ne_zero n]
 · intro n _
   have wcont:Continuous (fun x:SU2=>W x y):=by unfold W;fun_prop
   have c:Continuous (fun x:SU2=>(n+1:ℂ)*a n*character n (W x y)) :=
    continuous_const.mul (((Dc n).matrix_trace).comp wcont)
   exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem both_cutoff (a:ℕ→ℂ)(N:ℕ):
 (∫y:SU2,(∫x:SU2,cutoff a N (W x y) ∂H) ∂H)= ∑n∈Finset.range N,a n:=by
 simp_rw [conditional_cutoff];rw [integral_finsetSum]
 · apply Finset.sum_congr rfl;intro n _
   rw [integral_const_mul,character_orthonormal];simp
 · intro n _
   have c:Continuous (character n):=by
     show Continuous (fun g:SU2=>(D n g).trace)
     exact (Dc n).matrix_trace
   exact (continuous_const.mul (c.mul c.star)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
#print axioms conditional_cutoff
#print axioms both_cutoff
end LQG.Kinematics.Graph.TorusFlat
