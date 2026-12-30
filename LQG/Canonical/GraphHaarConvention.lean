import LQG.Canonical.MagneticHaarNorm
import LQG.Canonical.VarVertexNorm

/-! Source normalization (Varadarajan 2205.10779v2 (3.1)). Squared
vertex norm equals the product of the square roots of all incident
representation dimensions. Each oriented edge occurs exactly twice,
which cancels the unscaled Haar Schur factor and gives a unit graph ket. -/
namespace LQG.Canonical.MagneticHaar.Convention
noncomputable section
open Matrix Finset LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.Block LQG.Geometry.GraphVertexFlags LQG.Geometry.VertexGaugeGeometry
open LQG.Canonical.MagneticTensor LQG.Canonical.VarTetra.VertexNorm
variable {V E:Type} [Fintype V] [Fintype E]
attribute [local instance] Classical.decEq
variable (Γ:LQG.Kinematics.Graph V E) (n:E→ℕ)
def edgeDim:ℝ:=∏e,((n e:ℝ)+1)
def target (v:V):ℝ:=∏f:Flag Γ v,Real.sqrt ((labels Γ n v f:ℝ)+1)
theorem dimension_pos:0<edgeDim n:=prod_pos (fun e _=>by positivity)
theorem target_pos (v:V):0<target Γ n v:=prod_pos (fun f _=>by positivity)
theorem cancellation:(∏v,target Γ n v)=edgeDim n:=by
  unfold target
  rw [show (∏v,∏ f:Flag Γ v,Real.sqrt ((labels Γ n v f:ℝ)+1))=
    ∏ i:E⊕E,Real.sqrt ((flagSpin n i:ℝ)+1) from Fintype.prod_fiberwise (node Γ) (fun i:E⊕E=>Real.sqrt ((flagSpin n i:ℝ)+1)),
    Fintype.prod_sum_type,←prod_mul_distrib]
  apply prod_congr rfl;intro i _
  exact Real.mul_self_sqrt (by positivity:0≤(n i:ℝ)+1)
def unscaled (w:Kets Γ n):Space E:=
  ((Real.sqrt (edgeDim n))⁻¹:ℝ) •(wave Γ n (tensorKet Γ n w):Space E)
theorem unit_norm (w:Kets Γ n) (hw:∀v,EndFixed (labels Γ n v) (incoming Γ v) (w v))
    (hs:∀v,mag (w v)=target Γ n v):‖unscaled Γ n w‖=1:=by
  have N:=factor_norm Γ n w hw
  change _=∏v,mag (w v) at N
  simp_rw [hs] at N
  rw [cancellation] at N
  have P:=dimension_pos n
  have nn:‖(wave Γ n (tensorKet Γ n w):Space E)‖=Real.sqrt (edgeDim n):=by
    rw [←N,Real.sqrt_sq (norm_nonneg _)]
  rw [unscaled,norm_smul,nn,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr P).ne']
variable {I:Type} [Fintype I]
def rescale (d:ℝ) (w:I→ℂ):I→ℂ:=((Real.sqrt (d/mag w):ℝ):ℂ) •w
theorem weight_rescale {d:ℝ} (hd:0<d) {w:I→ℂ} (hw:w≠0):mag (rescale d w)=d:=by
  have hn:=positive hw
  let r:=Real.sqrt (d/mag w)
  have sq:r^2=d/mag w:=Real.sq_sqrt (div_nonneg hd.le hn.le)
  have pos:0≤r:=Real.sqrt_nonneg _
  change (∑i,‖(r:ℂ)*w i‖^2)=d
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos,mul_pow]
  rw [←Finset.mul_sum];change r^2*mag w=d;rw [sq,div_mul_cancel₀ _ hn.ne']
#print axioms cancellation
#print axioms unit_norm
#print axioms weight_rescale
end
end LQG.Canonical.MagneticHaar.Convention
