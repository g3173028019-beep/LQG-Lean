import LQG.Kinematics.VariableFluxTotal
import LQG.Kinematics.OrthogonalAssembly
import LQG.Kinematics.SmoothChargeSpectrum
/-! Diagonalization, graph core, and maximal strong-generator domain
for arbitrary real-amplitude spatial rotations. On a compact smooth
example, the selfadjoint generator has every real number as an eigenvalue,
yet is pure point (the kinematical Hilbert space is nonseparable). -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Spectrum
open SpinAxis Spatial
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable (n:Plane) (d:Point→Direction) (a:Point→ℝ)
abbrev Index:=Assembly.Index (grade n d a)
def basis:HilbertBasis (Index n d a) ℂ GlobalH:=Assembly.basis (grade n d a) (orthogonal n d a) (detects n d a)
def generator:=Diagonal.op (basis n d a) (fun i=>i.1)
theorem selfAdjoint : IsSelfAdjoint (generator n d a):=Diagonal.selfAdjoint _ _
theorem finite_core : (Diagonal.core (basis n d a) (fun i=>i.1)).graph.topologicalClosure=(generator n d a).graph :=
  Diagonal.core_graph_closure _ _
theorem basis_mem (i:Index n d a) : basis n d a i∈grade n d a i.1 := Assembly.mem_grade _ _ _ _
theorem coefficients (i:Index n d a) (t:ℝ) (v:GlobalH) :
    inner ℂ (basis n d a i) (weighted n d a t v)=Flux.oscillator i.1 t*inner ℂ (basis n d a i) v :=
  eigen_coeff n d a i.1 ⟨_,basis_mem n d a i⟩ t v
theorem strong (x y:GlobalH) :
    HasDerivAt (fun t=>weighted n d a t x) (Complex.I • y) 0 ↔ Diagonal.Matches (basis n d a) (fun i=>i.1) x y :=
  Spin.PW.strong_diagonal (basis n d a) (fun i:Index n d a=>i.1) (fun t v=>weighted n d a t v) (coefficients n d a) x y
theorem differentiable_iff (x:GlobalH) :
    DifferentiableAt ℝ (fun t=>weighted n d a t x) 0 ↔ x∈(generator n d a).domain := by
  constructor
  · intro h
    let y:=(-Complex.I) • deriv (fun t=>weighted n d a t x) 0
    have eq:Complex.I • y=deriv (fun t=>weighted n d a t x) 0 := by simp [y,smul_smul,Complex.I_mul_I]
    refine ⟨y,(strong n d a x y).mp ?_⟩
    rw [eq];exact h.hasDerivAt
  · rintro ⟨y,hy⟩;exact ((strong n d a x y).mpr hy).differentiableAt
theorem domain_exact (v:GlobalH) :
    v∈(generator n d a).domain ↔ Memℓp (fun i:Index n d a=>(i.1:ℂ)*inner ℂ (basis n d a i) v) 2 := by
  simpa only [generator,HilbertBasis.repr_apply_apply] using Diagonal.weighted_domain (basis n d a) (fun i=>i.1) v

theorem eigen_of_grade (r:ℝ) (u:grade n d a r) :
    ∃ v:(generator n d a).domain,v.val=u.val ∧ generator n d a v=(r:ℂ) • v.val := by
  have D : HasDerivAt (fun t=>weighted n d a t u.val) (Complex.I • ((r:ℂ) • u.val)) 0 := by
    have hu:∀t:ℝ,weighted n d a t u.val=Flux.oscillator r t • u.val:=u.property
    simp_rw [hu];simpa only [smul_smul,mul_comm Complex.I] using (Flux.oscillator_tangent r).smul_const u.val
  have M:=(strong n d a u.val _).mp D
  let v:(generator n d a).domain:=⟨u.val,_,M⟩
  exact ⟨v,rfl,Diagonal.unique _ _ (Diagonal.coefficients _ _ v) M⟩

theorem all_real_point_spectrum (d:Point→Direction) :
    ∃ a:Point→ℝ,ContDiff ℝ (⊤:ℕ∞) a ∧ HasCompactSupport a ∧ IsSelfAdjoint (generator Charge.planeZ d a) ∧
      ∀r:ℝ,∃ v:(generator Charge.planeZ d a).domain,v.val≠0 ∧ generator Charge.planeZ d a v=(r:ℂ) • v.val := by
  obtain ⟨f,smooth,compact,_,all⟩:=Charge.exists_smooth_all_real d
  refine ⟨f,smooth,compact,selfAdjoint _ _ _,?_⟩
  intro r;obtain ⟨x,nz,e,_⟩:=all r
  obtain ⟨v,he,eq⟩:=eigen_of_grade Charge.planeZ d f r ⟨x,e⟩
  exact ⟨v,he ▸ nz,eq⟩
#print axioms finite_core
#print axioms differentiable_iff
#print axioms domain_exact
#print axioms all_real_point_spectrum
end LQG.Kinematics.Graph.PL.Surface.Spectrum
