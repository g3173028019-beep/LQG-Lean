import LQG.Kinematics.AtomicFluxDictionary
/-! The actual strong generator, not only its individual eigenvalues, is
simultaneously diagonal for arbitrary smearings with fixed local axes.
Linearity holds on the intersection of unbounded domains; equality of
that intersection with the domain of a sum is not asserted in general. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Joint
open SpinAxis Spatial
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable (n:Plane) (d:Point→Direction)
abbrev Rate (a:Point→ℝ) (i:Ind n d):ℝ:=readout i.1.val a
def graphPair (a:Point→ℝ) (v w:GlobalH):Prop:=Diagonal.Matches (basis n d) (Rate n d a) v w
theorem graph_iff (a:Point→ℝ) (v w:GlobalH) :
    graphPair n d a v w ↔ HasDerivAt (fun t=>weighted n d a t v) (Complex.I • w) 0 := by
  apply Iff.symm
  apply Spin.PW.strong_diagonal
  intro i t x
  exact Spectrum.eigen_coeff n d a (Rate n d a i) ⟨basis n d i,simultaneous n d i a⟩ t x
theorem of_domain {a:Point→ℝ} (v:(Spectrum.generator n d a).domain) :
    graphPair n d a v.val (Spectrum.generator n d a v) :=
  (graph_iff n d a ..).mpr ((Spectrum.strong n d a ..).mpr (Diagonal.coefficients _ _ v))
theorem domain_of_graph {a:Point→ℝ} {v w:GlobalH} (h:graphPair n d a v w):
    ∃mem:v∈(Spectrum.generator n d a).domain,Spectrum.generator n d a ⟨v,mem⟩=w:=by
  have H:=(Spectrum.strong n d a v w).mp ((graph_iff n d a v w).mp h)
  exact ⟨⟨w,H⟩,Diagonal.unique _ _ (Diagonal.coefficients _ _ _) H⟩
theorem read_linear (q:Labels) (a b:Point→ℝ) (r s:ℝ):
    readout q (fun p=>r*a p+s*b p)=r*readout q a+s*readout q b:=by
  unfold readout Finsupp.sum
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _=>by ring)
theorem graph_linear {a b:Point→ℝ} {v x y:GlobalH} (ha:graphPair n d a v x)
    (hb:graphPair n d b v y) (r s:ℝ):
    graphPair n d (fun p=>r*a p+s*b p) v ((r:ℂ) • x+(s:ℂ) • y):=by
  intro i;rw [inner_add_right,inner_smul_right,inner_smul_right,ha i,hb i]
  change _=(↑(readout i.1.val (fun p=>r*a p+s*b p)):ℂ)*_;rw [read_linear];push_cast;ring
#print axioms graph_iff
#print axioms graph_linear
end LQG.Kinematics.Graph.PL.Surface.Joint
