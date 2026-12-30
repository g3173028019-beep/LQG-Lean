import LQG.Canonical.DipoleWard
import LQG.Canonical.SpecialLoopInsertionMatrix
/-! Two AALM scalar-clock vertices joined by the same four physical
edges. Multiplication on the dual/bra end is the adjoint, not a second
right action. Opposite end actions commute on the actual spin-network
transfer matrix even though they share all four middle holonomies.
This is a distinct-site statement, not undeparametrized off-shell
closure of the Lorentzian Dirac bracket. -/
namespace LQG.Canonical.SpecialLoop.Dipole
noncomputable section
open Matrix Finset LQG.Kinematics.Graph
open LQG.Geometry.HalfSpinActual (B n)
open LQG.Geometry.ALFinite (Mat gauss)
open LQG.Canonical.WedgeDynamics (leg)
open LQG.Geometry.VertexGaugeFlow (net net_one net_mul)
structure Rule where
  β:ℝ
  κ₁:ℝ
  κ₂:ℝ
  c:ℝ
namespace Rule
def col (r:Rule)(w:B→ℂ):Ω→B→ℂ:=transition r.β r.κ₁ r.κ₂ r.c w
def mat (r:Rule)(h:Ω):Mat B:=diagonalBlock r.β r.κ₂ r.c+
  ∑d:Fin 6,(2*(r.κ₁:ℂ)) •loopOp (wi d) (wj d) (h d)
theorem acts_on (r:Rule)(h:Ω)(w:B→ℂ)(hw:gauss leg w):r.mat h*ᵥw=r.col w h:=by
  have eq (d:Fin 6):loopOp (wi d) (wj d) (h d)*ᵥw=grow (wi d) (wj d) w (h d):=funext (acts _ _ _ _)
  rw [col,transition_sum _ _ _ _ _ hw,mat,add_mulVec,diagonal_actual _ _ _ _ hw]
  simp only [Matrix.sum_mulVec,smul_mulVec,eq]
def atBra (r:Rule)(h:Ω)(T:Mat B):Mat B:=(r.mat h)ᴴ*T
def atKet (r:Rule)(h:Ω)(T:Mat B):Mat B:=T*r.mat h
theorem shared_commute (l r:Rule)(x y:Ω)(T:Mat B):
    l.atBra x (r.atKet y T)=r.atKet y (l.atBra x T):=(Matrix.mul_assoc _ _ _).symm
end Rule
def two (l r:Rule)(z w:B→ℂ)(x y:Ω)(g:G):ℂ:=ψ (l.col z x) (r.col w y) g
theorem on_shared_graph (l r:Rule)(z w:B→ℂ)(hz:gauss leg z)(hw:gauss leg w)(x y:Ω)(g:G):
    two l r z w x y g=4*(star z ⬝ᵥ((l.atBra x (r.atKet y (U g)))*ᵥw)):=by
  rw [two,←l.acts_on x z hz,←r.acts_on y w hw,ψ,star_mulVec,←dotProduct_mulVec]
  simp only [Rule.atBra,Rule.atKet,←mulVec_mulVec]
theorem ward_pairs (z w:B→ℂ)(a b:SU2)(g:G):
    ψ (net n a*ᵥz) (net n b*ᵥw) (edgeGauge a b g)=ψ z w g:=by
  have ha:(net n a)ᴴ*net n a=1:=by rw [net_inv,←net_mul,inv_mul_cancel,net_one]
  have hb:net n b⁻¹*net n b=1:=by rw [←net_mul,inv_mul_cancel,net_one]
  simp only [ψ,star_mulVec,←dotProduct_mulVec,U_gauge,mulVec_mulVec]
  simp only [Matrix.mul_assoc, hb,mul_one]
  rw [←Matrix.mul_assoc,ha,one_mul]
theorem gauge_two (l r:Rule)(z w:B→ℂ)(hz:gauss leg z)(hw:gauss leg w)(a b:SU2)(x y:Ω)(g:G):
    two l r z w (loopGauge a x) (loopGauge b y) (edgeGauge a b g)=two l r z w x y g:=by
  unfold two Rule.col
  rw [←transition_covariant _ _ _ _ _ hz,←transition_covariant _ _ _ _ _ hw,ward_pairs]
#print axioms Rule.acts_on
#print axioms on_shared_graph
#print axioms gauge_two
end
end LQG.Canonical.SpecialLoop.Dipole
