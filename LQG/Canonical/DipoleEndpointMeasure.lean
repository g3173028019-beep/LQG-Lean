import LQG.Canonical.DipoleEndpointActions
/-! Actual joint response of both local AALM operators on one two-node
dipole. Spin-network orthogonality on the shared four edges, rather than
a postulate of independent vertices, gives the endpoint factorization.
The Haar integrals include twelve new and four original holonomies. -/
namespace LQG.Canonical.SpecialLoop.Dipole
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph
open LQG.Geometry.HalfSpinActual (B)
open LQG.Geometry.ALFinite (gauss)
open LQG.Canonical.WedgeDynamics (leg)
abbrev WF:=Ω→B→ℂ
abbrev Reg (f:WF):Prop:=∀p:B,Continuous (fun h=>f h p)
def measured (f g p q:WF):ℂ:=∫x,∫y,∫h,
    star (ψ (f x) (p y) h)*ψ (g x) (q y) h ∂ρ ∂μ ∂μ
theorem angular_integral (f g:WF)(hf:Reg f)(hg:Reg g):
    (∫h,star (f h) ⬝ᵥg h ∂μ)=graphGram f g:=by
  change (∫h,∑p,star (f h p)*g h p ∂μ)=_
  exact integral_finsetSum _ (fun p _=>((hf p).star.mul (hg p)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
theorem factor (f g p q:WF)(hf:Reg f)(hg:Reg g)(hp:Reg p)(hq:Reg q):
    measured f g p q=graphGram g f*graphGram p q:=by
  unfold measured;simp only [ψ_gram,integral_const_mul,integral_mul_const]
  rw [angular_integral _ _ hg hf,angular_integral _ _ hp hq]
theorem Rule.reg (r:Rule)(w:B→ℂ):Reg (r.col w):=vertex_cont _ _ _
def Rule.mean (r:Rule):ℝ:=rayleigh r.β r.κ₂ r.c
def Rule.second (r:Rule):ℝ:=r.mean^2+12*r.κ₁^2
theorem simultaneous (l r:Rule)(z w:B→ℂ)(hz:gauss leg z)(hw:gauss leg w)
    (uz:star z ⬝ᵥz=1)(uw:star w ⬝ᵥw=1):
    measured (l.col z) (l.col z) (r.col w) (r.col w)=(l.second:ℂ)*(r.second:ℂ):=by
  rw [factor _ _ _ _ (l.reg z) (l.reg z) (r.reg w) (r.reg w)]
  simp only [Rule.col,total_norm _ _ _ _ _ _ hz hz,total_norm _ _ _ _ _ _ hw hw,uz,uw,mul_one]
  rfl
/-- Curvature switched off gives a strict two-loop graph-change at distinct sites. -/
def onlyBirth (κ:ℝ):Rule:=⟨0,κ,0,1⟩
theorem across_shared_edges (a b:ℝ)(z w:B→ℂ)(hz:gauss leg z)(hw:gauss leg w)
    (uz:star z ⬝ᵥz=1)(uw:star w ⬝ᵥw=1):
    measured ((onlyBirth a).col z) ((onlyBirth a).col z) ((onlyBirth b).col w) ((onlyBirth b).col w)=
      ((144*a^2*b^2:ℝ):ℂ):=by
  rw [simultaneous _ _ _ _ hz hw uz uw]; simp [Rule.second,Rule.mean,onlyBirth,rayleigh,rweight];ring
#print axioms factor
#print axioms simultaneous
#print axioms across_shared_edges
end
end LQG.Canonical.SpecialLoop.Dipole
