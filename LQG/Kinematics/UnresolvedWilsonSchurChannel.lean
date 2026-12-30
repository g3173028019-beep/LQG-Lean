import LQG.Kinematics.SpinGaugeNetwork
import LQG.Kinematics.SpinLoopCharacters
import LQG.Kinematics.UnresolvedWilsonActualHaar
/-! Integrating out a hidden fine link is a central convolution, not a
deterministic kick on a coarse link. All symmetric-power SU(2) Wilson
characters diagonalize the actual coarse operator. Successively
integrating independent hidden prefix holonomies composes the
eigenvalues, without commuting the pointwise fine kicks. -/
noncomputable section
namespace LQG.Kinematics.Graph.HiddenSchur
open MeasureTheory Spin
open scoped Matrix
theorem trace_mean {n:ℕ} (F:SU2→Matrix (I n) (I n) ℂ) (c:Continuous F):
    (mean F).trace=∫x,(F x).trace ∂H:=by
  simp only [mean,Matrix.trace,Matrix.diag,Matrix.of_apply]
  exact (integral_finsetSum _ (fun i _=>(c.matrix_elem i i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).symm
def channel (k:SU2) (f:SU2→ℂ) (m:SU2):ℂ:=∫x,f (x*k*x⁻¹*m) ∂H
theorem spectral (n:ℕ) (k m:SU2):
    channel k (character n) m=(character n k/(n+1:ℂ))*character n m:=by
  let F:SU2→Matrix (I n) (I n) ℂ:=fun x=>conjugate (D n k) x * D n m
  have cont:Continuous F:=(conjugate_continuous (D n k)).matrix_mul continuous_const
  have same (x:SU2):character n (x*k*x⁻¹*m)=(F x).trace:=by simp only [character,Dmul,Dinv,F,conjugate]
  simp only [channel,same];rw [←trace_mean _ cont,mean_right _ (conjugate_continuous (D n k))]
  change (twirl (D n k)*D n m).trace=_
  rw [twirl_diagonal,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul]
  rfl
def tower : List SU2→(SU2→ℂ)→SU2→ℂ
  | [],f,m=>f m
  | k::rest,f,m=>channel k (tower rest f) m
def coefficient (n:ℕ):List SU2→ℂ
  | []=>1
  | k::rest=>(character n k/(n+1:ℂ))*coefficient n rest
theorem multiple (n:ℕ) (ks:List SU2) (m:SU2):
    tower ks (character n) m=coefficient n ks*character n m:=by
  induction ks generalizing m with
  | nil=>simp [tower,coefficient]
  | cons k rest ih=>
    change (∫x,tower rest (character n) (x*k*x⁻¹*m) ∂H)=_
    simp_rw [ih]
    rw [integral_const_mul]
    change coefficient n rest*channel k (character n) m=_
    rw [spectral];dsimp [coefficient];ring
theorem pair_commutes (n:ℕ) (a b m:SU2):
    tower [a,b] (character n) m=tower [b,a] (character n) m:=by
  rw [multiple,multiple];simp only [coefficient];ring
theorem repeat (n count:ℕ) (k m:SU2):
    tower (List.replicate count k) (character n) m=(character n k/(n+1:ℂ))^count*character n m:=by
  rw [multiple]
  suffices coefficient n (List.replicate count k)=(character n k/(n+1:ℂ))^count by rw [this]
  induction count with
  | zero=>simp [coefficient]
  | succ l ih=>rw [List.replicate_succ,coefficient,ih,pow_succ'];rfl
#print axioms spectral
#print axioms multiple
end LQG.Kinematics.Graph.HiddenSchur
