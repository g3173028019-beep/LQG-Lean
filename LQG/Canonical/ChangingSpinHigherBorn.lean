import LQG.Canonical.ChangingSpinHighRay
/-! Arbitrary even spectral moments of the actual finite-dimensional,
physical principal sections. For each order the moments are eventually
*exact* in depth (not merely bounded). -/
namespace LQG.Canonical.ChangingSpinTree.HighRay
noncomputable section
open MeasureTheory Filter Finset
open scoped InnerProductSpace Topology

def iterateH (g:ℝ) (s:Finset Word) (h:[]∈s) : ℕ → wordSpace s
  | 0 => bare s h
  | n+1 => restricted g s (iterateH g s h n)
theorem eig_iterate (g:ℝ) (s:Finset Word) (h:[]∈s) (n:ℕ) (i:Dim s) :
    inner (E:=wordSpace s) ℂ (eigen g s i) (iterateH g s h n) =
      (levels g s i:ℂ)^n*inner (E:=wordSpace s) ℂ (eigen g s i) (bare s h) := by
  induction n with
  | zero => simp [iterateH]
  | succ n ih => rw [iterateH,diagonal,ih,pow_succ'];ring

theorem moment_even (g:ℝ) (s:Finset Word) (h:[]∈s) (n:ℕ) :
    (∫t,t^(2*n) ∂(sectionLaw g s h:Measure ℝ))=‖iterateH g s h n‖^2 := by
  change (∫t,t^(2*n) ∂FiniteBorn.law (eigen g s) (levels g s) (bare s h))=_
  rw [FiniteBorn.observations,←(eigen g s).sum_sq_norm_inner_right (iterateH g s h n)]
  apply Finset.sum_congr rfl;intro i _
  simp only [FiniteBorn.weight,eig_iterate,norm_mul,norm_pow,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  have eq (x:ℝ) : (|x|^n)^2=x^(2*n) := by
    rw [←pow_mul,Nat.mul_comm n 2,pow_mul,sq_abs,←pow_mul]
  rw [eq];ring

theorem step_eventually (g:ℝ) (n:ℕ) :
    ∀ᶠ k:ℕ in atTop, sectionH g (depthCut k) (packet g n)=packet g (n+1) := by
  let f:Word→₀ℂ:=∑p∈depthCut n,Finsupp.single p (coeff g n p)
  have sv : synth f=packet g n := by simp [synth,f,packet]
  have cf : (synth f,vertex g f)∈G g := (G_spec g _).mpr (subset_closure ⟨f,rfl⟩)
  have vv : vertex g f=packet g (n+1) := by
    apply lp.ext;funext p;rw [closed_row g cf p,sv]
    exact (closed_row g (power_graph g n) p).symm
  have e := depth_cofinal.eventually (section_core g f)
  simpa only [sv,vv] using e

theorem power_eventually (g:ℝ) (n:ℕ) :
    ∀ᶠ k:ℕ in atTop,
      (iterateH g (depthCut k) ((cut_depth [] k).mpr (by simp)) n:H)=packet g n := by
  induction n with
  | zero => exact Eventually.of_forall fun k=>(packet_zero g).symm
  | succ n ih =>
    filter_upwards [ih,step_eventually g n] with k hk hs
    change sectionH g (depthCut k) _=packet g (n+1)
    rw [hk,hs]

theorem moment_eventually (g:ℝ) (n:ℕ) :
    ∀ᶠk:ℕ in atTop, (∫t,t^(2*n) ∂(depthLaw g k:Measure ℝ))=‖packet g n‖^2 := by
  filter_upwards [power_eventually g n] with k ek
  change (∫t,t^(2*n) ∂(sectionLaw g (depthCut k) _:Measure ℝ))=_
  rw [moment_even];exact congrArg (fun z:H=>‖z‖^2) ek
#print axioms moment_even
#print axioms moment_eventually
end
end LQG.Canonical.ChangingSpinTree.HighRay
