import LQG.Kinematics.AnalyticMeshFaceFixedBoundary
import LQG.Kinematics.UnresolvedWilsonSchurChannel
import LQG.Continuum.HandleTopology
/-! Pinned companion for the same common-chord geometry. All outer
links are genuinely held fixed. Schur gives the exact non-independent
two-face conditional character response at every equal spin. -/
noncomputable section
namespace LQG.Kinematics.Graph.FixedBoundaryFace
open MeasureTheory Spin Matrix
open scoped Matrix
open LQG.Continuum.MatrixClass (invWeight invWeight_cont traced_inverse)
theorem frozen (n:ℕ)(b:SU2):
 (∫p:SU2,Spin.character n p*Spin.character n (p⁻¹*b) ∂H)=Spin.character n b/(n+1:ℂ):=by
 let F:=fun p:SU2=>invWeight n p*Spin.D n b
 have c:Continuous F:=(invWeight_cont n).matrix_mul continuous_const
 have hn:(n+1:ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero n
 have localId (p:SU2):(F p).trace=(Spin.character n p/(n+1:ℂ))*Spin.character n (p⁻¹*b):=by
   change (((Spin.character n p/(n+1:ℂ)) • Spin.D n p⁻¹)*Spin.D n b).trace=_ * (Spin.D n (p⁻¹*b)).trace
   rw [Matrix.smul_mul,Matrix.trace_smul,Spin.Dmul] <;> rfl
 have pt (p:SU2):Spin.character n p*Spin.character n (p⁻¹*b)=(n+1:ℂ)*(F p).trace:=by rw [localId];field_simp
 simp_rw [pt];rw [integral_const_mul,←HiddenSchur.trace_mean _ c]
 change (n+1:ℂ)*(Spin.mean (fun p=>invWeight n p*Spin.D n b)).trace=_
 rw [Spin.mean_right _ (invWeight_cont n),traced_inverse,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul]
 change (n+1:ℂ)*(((n+1:ℂ)⁻¹^2)*Spin.character n b)=_;field_simp
theorem shared_chord (n:ℕ)(u v:SU2):
 (∫x:SU2,Spin.character n (u*x)*Spin.character n (x⁻¹*v) ∂H)=Spin.character n (u*v)/(n+1:ℂ):=by
 let W:=fun p:SU2=>Spin.character n p*Spin.character n (p⁻¹*(u*v))
 have f (x:SU2):Spin.character n (u*x)*Spin.character n (x⁻¹*v)=W (u*x):=by simp [W,mul_assoc]
 simp_rw [f];rw [integral_mul_left_eq_self (μ:=H) W u];exact frozen n (u*v)
#print axioms frozen
#print axioms shared_chord
end LQG.Kinematics.Graph.FixedBoundaryFace
