import LQG.Continuum.SpinHalfRadialTrace
import LQG.Continuum.BoostStackHessian
import LQG.Continuum.CenterFibres
import LQG.SpinFoam.UndampedFaceDivergence
/-! An isolated physical Han stack at γ=0 has a divergent positive
pure-Cartan radial Haar integral at EVERY finite nonempty cutoff 3m+1.
This is not a divergence theorem for a glued lattice, its full rotation
integral, or nonzero γ. It explains exactly why the critical Gaussian
and even uniform exponential-in-m off-window bounds cannot themselves
justify integration over the unbounded boost measure. -/
noncomputable section
open Finset Filter Real Set Matrix MeasureTheory
open scoped Topology ENNReal
namespace LQG.Continuum.BoostRadial
open HanFace Transfer CenterResidue BoostJet
def singleCartan:Insertion:=⟨1,1,true⟩
theorem strand_is_radial (j:ℕ)(R:ℝ):
    strandShape j 0 [singleCartan] R = (positiveTrace R (j+1):ℂ):=by
  let n:=j+1
  have base:((matrixWord (n:=n) (by dsimp [n];omega) 0 []).val R)=1:=by simp [matrixWord,MP.diag,Path.phase]
  change (((singleCartan.matrixPath (n:=n) (by dsimp [n];omega) 0).val R*(matrixWord (n:=n) (by dsimp [n];omega) 0 []).val R).trace/((n:ℂ)+1))=_
  rw [base,mul_one]
  have V:(singleCartan.matrixPath (n:=n) (by dsimp [n];omega) 0).val R=
     diagonal (fun k:Fin (n+1)=>transfer 0 R n k.val):=by
    simp [Insertion.matrixPath,MP.rotate,MP.diag,Insertion.single,singleCartan,Insertion.U,Path.scaled,corner,Lightlike.SU2.spinMat_one]
  rw [V,trace_diagonal];simp_rw [actual_gamma_zero]
  unfold positiveTrace;dsimp [n];push_cast;rfl
def radStack (A:ℕ)(l R:ℝ):ℝ:=mean l A (fun n=>∏i:Fin A,(positiveTrace R (i.val+1))^(n i).val)
theorem true_rad_stack (A:ℕ)(l R:ℝ):
   (normalized A l 0 [singleCartan]).val R=(radStack A l R:ℂ):=by
  rw [actual_normalized];unfold radStack mean HanFace.moment BoostJet.packet
  simp_rw [strand_is_radial];push_cast;congr 1;apply sum_congr rfl;intro i _;ring
theorem lone_lower {m:ℕ}(hm:1 ≤ m){l:ℝ}(hl:0<l)(R:ℝ):
    (4*l/(face l (3*m+1)).eval 1)*(1/(Real.cosh (R/2))^2)  ≤  radStack (3*m+1) l R:=by
  let a:Fin (3*m+2):=⟨1,by omega⟩
  let v:Higher (3*m):=fun _=>0
  let n:Occupation (3*m+1):=Fin.cons a v
  have E:energy n=3:=by simp [n,a,v,uncons_energy,highE]
  have W:weight l n=4*l:=by simp [n,a,v,uncons_weight,highW]
  have ok:n∈states (3*m+1):=Finset.mem_filter.mpr ⟨mem_univ _,by rw [E];omega⟩
  let f:=fun n:Occupation (3*m+1)=>∏i:Fin (3*m+1),positiveTrace R (i.val+1)^(n i).val
  have single:f n=1/(Real.cosh (R/2))^2:=by
    unfold f;rw [Fin.prod_univ_succ];simp [n,v,a,half_trace_all_rapidity]
  have nonneg(N:Occupation (3*m+1)) (_:N∈states (3*m+1)):0 ≤ f N*weight l N:=mul_nonneg (prod_nonneg (fun i _=>pow_nonneg (trace_nonneg _ _) _)) (positive_weight hl _).le
  have T:=Finset.single_le_sum nonneg ok;rw [W,single] at T
  unfold radStack mean;rw [div_mul_eq_mul_div,mul_comm (4*l)]
  exact div_le_div_of_nonneg_right T (positive_partition hl (by omega)).le
theorem isolated_radial_diverges {m:ℕ}(hm:1 ≤ m){l:ℝ}(hl:0<l):
    (∫⁻R in Ioi (0:ℝ),ENNReal.ofReal ((Real.sinh R)^2*radStack (3*m+1) l R))=⊤:=by
  let c:=4*l/(face l (3*m+1)).eval 1
  have hc:0<c:=div_pos (by positivity) (positive_partition hl (by omega))
  apply LQG.SpinFoam.Magnetic.infrared_tail hc
  filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
  have h:=mul_le_mul_of_nonneg_left (lone_lower hm hl R) (sq_nonneg (Real.sinh R))
  apply le_trans _ h
  change c ≤ Real.sinh R^2*(c*(1/Real.cosh (R/2)^2))
  have E:Real.sinh R=2*Real.sinh (R/2)*Real.cosh (R/2):=by convert Real.sinh_two_mul (R/2) using 2 <;> ring
  rw [E];field_simp [(Real.cosh_pos (R/2)).ne']
  have a:R/2 ≤ Real.sinh (R/2):=Real.self_le_sinh_iff.mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ Real.sinh (R/2)^2 by nlinarith) hc.le,mul_pos hc (sq_pos_of_pos (Real.cosh_pos (R/2)))]
#print axioms true_rad_stack
#print axioms isolated_radial_diverges
end LQG.Continuum.BoostRadial
