import LQG.Canonical.DipoleObservable
/-! Two independent finite gauge transformations, one at each end of
the old dipole, acting on all ten graph holonomies. The scalar parent
and the total graph-changing image are exactly invariant. -/
namespace LQG.Canonical.SpecialLoop.Dipole
noncomputable section
open Matrix Finset LQG.Kinematics.Graph
open LQG.Geometry.HalfSpinActual (B n)
open LQG.Geometry.ALFinite (gauss)
open LQG.Canonical.WedgeDynamics (leg)
open LQG.Geometry.VertexGaugeFlow (net group_fixed net_mul net_one)
open LQG.Geometry.OrientedVertex (tensor tensor_mul tensor_star)
def edgeGauge (a b:SU2) (g:G):G:=fun i=>a*g i*b⁻¹
def loopGauge (b:SU2) (h:Ω):Ω:=fun d=>b*h d*b⁻¹
theorem U_gauge (a b:SU2) (g:G):U (edgeGauge a b g)=net n a*U g*net n b⁻¹:=by
  rw [local_factors,local_factors];simp only [U,←tensor_mul];rfl
theorem net_inv (a:SU2):(net n a)ᴴ=net n a⁻¹:=by
  rw [local_factors,local_factors,tensor_star];rfl
theorem transition_sum (β κ₁ κ₂ c:ℝ) (w:B→ℂ) (hw:gauss leg w) (h:Ω):
    transition β κ₁ κ₂ c w h=(rayleigh β κ₂ c:ℂ) •w+
      ∑d:Fin 6,(2*(κ₁:ℂ)) • grow (wi d) (wj d) w (h d):=by
  funext p
  rw [transition_formula,diagonal_actual _ _ _ _ hw]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      opposite_routing _ _ (distinctEnds _)]
  apply congrArg (fun z:ℂ=>(rayleigh β κ₂ c:ℂ)*w p+z)
  apply sum_congr rfl;intro d _;ring
theorem transition_covariant (β κ₁ κ₂ c:ℝ) (w:B→ℂ) (hw:gauss leg w) (b:SU2) (h:Ω):
    net n b*ᵥtransition β κ₁ κ₂ c w h=transition β κ₁ κ₂ c w (loopGauge b h):=by
  rw [transition_sum _ _ _ _ _ hw,transition_sum _ _ _ _ _ hw]
  simp only [mulVec_add,mulVec_smul,group_fixed n w hw b,Matrix.mulVec_sum,loopGauge,
      gauge_invariant_child _ _ (distinctEnds _) _ _ _ hw]
theorem ψ_ward (z w:B→ℂ) (hz:gauss leg z) (a b:SU2) (g:G):
    ψ z (net n b*ᵥw) (edgeGauge a b g)=ψ z w g:=by
  have r:=congrArg star (group_fixed n z hz a⁻¹)
  rw [star_mulVec,net_inv,inv_inv] at r
  have ha:net n b⁻¹*net n b=1:=by rw [←net_mul,inv_mul_cancel,net_one]
  simp only [ψ,U_gauge,←mulVec_mulVec]
  have collapse:net n b⁻¹*ᵥ(net n b*ᵥw)=w:=by rw [mulVec_mulVec,ha,one_mulVec]
  rw [collapse,dotProduct_mulVec,r]
theorem parent_constant (v:B→ℂ) (h:Ω):parent v h=v:=by
  funext q;simp [parent,vertex,wave,combination,Fintype.sum_option,modes,SpecialLoop.basis]
theorem joint_ward (β κ₁ κ₂ c:ℝ) (a b:SU2) (h:Ω) (g:G):
    joint (parent witness) (loopGauge b h,edgeGauge a b g)=joint (parent witness) (h,g) ∧
    joint (transition β κ₁ κ₂ c witness) (loopGauge b h,edgeGauge a b g)=
      joint (transition β κ₁ κ₂ c witness) (h,g):=by
  obtain ⟨hw,_⟩:=valid_witness
  constructor
  · simp only [joint,parent_constant];simpa only [group_fixed n witness hw b] using ψ_ward witness witness hw a b g
  · simp only [joint];rw [←transition_covariant _ _ _ _ _ hw,ψ_ward _ _ hw]
#print axioms transition_covariant
#print axioms ψ_ward
#print axioms joint_ward
end
end LQG.Canonical.SpecialLoop.Dipole
