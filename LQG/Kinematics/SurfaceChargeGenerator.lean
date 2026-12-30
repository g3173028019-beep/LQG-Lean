import LQG.Kinematics.SurfaceChargeBasis
/-! Selfadjoint electric-flux generator of the *full spatial* surface
Weyl action on the polygonal AL representation, and the central Gauss
charge selection rule. The generator is not restricted to the Gauss space:
its arbitrary-axis one-parameter group need not preserve that space. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Charge
open SpinAxis
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable (n:Plane) (d:Point→Direction)
def generator := Diagonal.op (basis n d) (value n d)
theorem selfAdjoint : IsSelfAdjoint (generator n d) := Diagonal.selfAdjoint _ _
theorem graph_core : (Diagonal.core (basis n d) (value n d)).graph.topologicalClosure=(generator n d).graph :=
  Diagonal.core_graph_closure _ _
theorem strong (v y:GlobalH) :
    HasDerivAt (fun t=>flow n d t v) (Complex.I • y) 0 ↔ Diagonal.Matches (basis n d) (value n d) v y :=
  Spin.PW.strong_diagonal _ _ _ (coefficients n d) v y
theorem derivative_of_mem (v:(generator n d).domain) :
    HasDerivAt (fun t=>flow n d t v.val) (Complex.I • generator n d v) 0 :=
  (strong n d _ _).mpr (Diagonal.coefficients _ _ v)
theorem differentiable_iff_domain (v:GlobalH) :
    DifferentiableAt ℝ (fun t=>flow n d t v) 0 ↔ v∈(generator n d).domain := by
  constructor
  · intro h
    let y:=(-Complex.I) • deriv (fun t=>flow n d t v) 0
    have eq:Complex.I • y=deriv (fun t=>flow n d t v) 0 := by simp [y,smul_smul,Complex.I_mul_I]
    refine ⟨y,(strong n d v y).mp ?_⟩
    rw [eq]; exact h.hasDerivAt
  · intro h; exact (derivative_of_mem n d ⟨v,h⟩).differentiableAt
theorem exact_domain (v:GlobalH) :
    v∈(generator n d).domain ↔ Memℓp (fun i=>(value n d i:ℂ)*inner ℂ (basis n d i) v) 2 := by
  simpa only [generator,HilbertBasis.repr_apply_apply] using Diagonal.weighted_domain (basis n d) (value n d) v

theorem half_phase (m:ℤ) : Flux.oscillator ((m:ℝ)/2) (2*Real.pi) = (-1:ℂ)^m := by
  unfold Flux.oscillator; push_cast
  rw [show (m:ℂ)/2*(2*(Real.pi:ℂ))*Complex.I=(m:ℂ)*((Real.pi:ℂ)*Complex.I) by ring,
      Complex.exp_intCast_mul,Complex.exp_pi_mul_I]
theorem gauss_even (v:Wilson.fixedSpace) (i:Index n d) (odd:Odd i.1) :
    inner ℂ (basis n d i) v.val=0 := by
  have h:=coefficients n d i (2*Real.pi) v.val
  rw [twoPi_is_gauge,v.property,value,half_phase,odd.neg_one_zpow,neg_one_mul] at h
  linear_combination h / 2

#print axioms selfAdjoint
#print axioms graph_core
#print axioms differentiable_iff_domain
#print axioms exact_domain
#print axioms gauss_even
end LQG.Kinematics.Graph.PL.Surface.Charge
