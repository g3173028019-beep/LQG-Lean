import LQG.Canonical.FourEdgeDipole
import LQG.Canonical.SymmetricVertexWitness
/-! Scalar cylindrical states on the full oriented two-node dipole,
together with six independent new special loops. The magnetic moments
are realized as actual graph-Haar integrals. This leaves no free/open
magnetic boundary index in the tested states. -/
namespace LQG.Canonical.SpecialLoop.Dipole
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph
open LQG.Geometry.HalfSpinActual (B n)
open LQG.Geometry.ALFinite (gauss)
open LQG.Canonical.WedgeDynamics (leg)
open LQG.Geometry.VertexGaugeFlow (net group_fixed)
def joint (F:Ω→B→ℂ) (x:Ω×G):ℂ:=ψ witness (F x.1) x.2
def gram (F G':Ω→B→ℂ):ℂ:=∫x,star (joint F x)*joint G' x ∂μ.prod ρ
theorem joint_cont (F:Ω→B→ℂ) (hF:∀q,Continuous (fun h=>F h q)):Continuous (joint F):=by
  have eq:joint F=fun x=>∑p:Ind,coeff witness (F x.1) p*basis p x.2:=funext (fun x=>expansion _ _ _)
  rw [eq];apply continuous_finsetSum;intro p _
  exact (continuous_const.mul ((hF p.2).comp continuous_fst)).mul ((basis_cont p).comp continuous_snd)
theorem realizes (F G':Ω→B→ℂ) (hF:∀q,Continuous (fun h=>F h q))
    (hG:∀q,Continuous (fun h=>G' h q)):gram F G'=graphGram F G':=by
  have ic:=((joint_cont F hF).star.mul (joint_cont G' hG)).integrable_of_hasCompactSupport
      (μ:=μ.prod ρ) (HasCompactSupport.of_compactSpace _)
  unfold gram;rw [integral_prod (fun x:Ω×G=>star (joint F x)*joint G' x) ic]
  have inner (h:Ω):(∫g,star (joint F (h,g))*joint G' (h,g) ∂ρ)=star (F h) ⬝ᵥ G' h:=by
    change (∫g,star (ψ witness (F h) g)*ψ witness (G' h) g ∂ρ)=_
    rw [ψ_gram,valid_witness.2,one_mul]
  simp_rw [inner]
  change (∫h,∑q,star (F h q)*G' h q ∂μ)=_
  rw [integral_finsetSum (f:=fun q h=>star (F h q)*G' h q) univ (fun q _=>((hF q).star.mul (hG q)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  rfl
theorem vertex_cont (L:LQG.Geometry.ALFinite.Mat B) (e:ℂ) (w:B→ℂ) (q:B):
    Continuous (fun h=>vertex L e w h q):=by
  unfold vertex wave combination
  exact continuous_finsetSum _ (fun i _=> continuous_const.mul (SpecialLoop.basis_cont i))
theorem vacuum_dipole:
    gram (parent witness) (parent witness)=1:=by
  rw [realizes (parent witness) (parent witness) (vertex_cont _ _ _) (vertex_cont _ _ _),parent,vacuum_matrix _ _ _ _ valid_witness.1,
    one_mulVec,valid_witness.2]
theorem whole_graph_moments (β κ₁ κ₂ c:ℝ):
    gram (parent witness) (transition β κ₁ κ₂ c witness)=(rayleigh β κ₂ c:ℂ) ∧
    gram (transition β κ₁ κ₂ c witness) (transition β κ₁ κ₂ c witness)=
      ((rayleigh β κ₂ c)^2+12*κ₁^2:ℝ):=by
  obtain ⟨hg,hu⟩:=valid_witness
  constructor
  · rw [realizes (parent witness) (transition β κ₁ κ₂ c witness) (vertex_cont _ _ _) (vertex_cont _ _ _),old_matrix _ _ _ _ _ _ hg,hu,mul_one]
  · rw [realizes (transition β κ₁ κ₂ c witness) (transition β κ₁ κ₂ c witness) (vertex_cont _ _ _) (vertex_cont _ _ _),total_norm _ _ _ _ _ _ hg hg,hu,mul_one]
#print axioms realizes
#print axioms vacuum_dipole
#print axioms whole_graph_moments
end
end LQG.Canonical.SpecialLoop.Dipole
