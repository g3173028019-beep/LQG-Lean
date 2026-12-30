import LQG.Kinematics.StarPunctureGraph
import LQG.Kinematics.VariableFluxGenerator
/-! Necessary and sufficient eigenvalue rule for an arbitrary real-amplitude
flux: exactly the finite sums of signed half-integer point charges against
the smearing on the plane. The lower bound constructs each distribution
on *one* common star graph. This is a pre-Gauss kinematical statement. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Joint
open MeasureTheory SpinAxis Spatial
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
theorem packet_action (n:Plane) (S:Finset Point) (y:Point) (onS:∀p∈S,n p=0) (hy:0<n y)
    (d:Point→Direction) (m:S→ℤ) (a:Point→ℝ) (t:ℝ) :
    weighted n d a t (packet n S y onS hy d m)=Flux.oscillator (weight a S m) t • packet n S y onS hy d m := by
  let h (p:Point):=curve (d p) (a p*t)
  let v:=packet n S y onS hy d m
  let c:=Flux.oscillator (weight a S m) t
  have prod : (∏p:S,Flux.oscillator ((m p:ℝ)/2) (a p*t))=c := by
    dsimp [c,Flux.oscillator,weight];rw [←Complex.exp_sum];congr 1;push_cast;simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl;intro p _;ring
  have ev:=packet_ae n S y onS hy d m
  have e':=(flux_haar n h).quasiMeasurePreserving.ae_eq_comp ev
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving v (flux_haar n h),e',ev,Lp.coeFn_smul c v,star_action n S y onS hy h] with b hb hr hv hc he
  change Lp.compMeasurePreserving _ _ v b=(c • v) b
  calc _=polynomial S d m (takeStar S y (rotate n h b)):=hb.trans hr
       _=c*polynomial S d m (takeStar S y b):=by
         change (∏p:S,Charge.test (d p) (m p) (rotate n h b (p.val,y)))=c*∏p:S,Charge.test (d p) (m p) (b (p.val,y))
         simp_rw [he];simp only [h,Charge.test_action,Finset.prod_mul_distrib,prod]
       _=_:=by rw [hc];exact congrArg (fun z:ℂ=>c*z) hv.symm

theorem realise (n:Plane) (d:Point→Direction) (q:Physical n) {y:Point} (hy:0<n y) :
    ∃v:jointGrade n d q, v.val≠0 := by
  let S:=q.val.support
  let m:S→ℤ:=fun p=>q.val p.val
  have onS:∀p∈S,n p=0:=q.property
  have cq:charges S m=q.val:=by
    ext p;by_cases hp:p∈S
    · rw [charges,Finsupp.indicator_of_mem hp]
    · rw [charges,Finsupp.indicator_of_notMem hp,Finsupp.notMem_support_iff.mp hp]
  refine ⟨⟨packet n S y onS hy d m,(mem_iff n d).mpr ?_⟩,packet_ne_zero n S y onS hy d m⟩
  intro a t;rw [←cq,read_charges];exact packet_action n S y onS hy d m a t

theorem nonzero_coordinate {I H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b:HilbertBasis I ℂ H) {v:H} (h:v≠0) : ∃i,inner ℂ (b i) v≠0 := by
  by_contra! zero
  apply h;apply b.repr.injective;ext i
  rw [b.repr_apply_apply,map_zero];exact zero i

theorem eigenvalue_iff (n:Plane) (d:Point→Direction) (a:Point→ℝ) {y:Point} (hy:0<n y) (r:ℝ) :
    (∃v:(Spectrum.generator n d a).domain,v.val≠0 ∧ Spectrum.generator n d a v=(r:ℂ) • v.val)
    ↔ ∃q:Physical n,readout q.val a=r := by
  constructor
  · rintro ⟨v,nz,eq⟩
    have D:HasDerivAt (fun t=>weighted n d a t v.val) (Complex.I • (Spectrum.generator n d a v)) 0 :=
      (Spectrum.strong _ _ _ _ _).mpr (Diagonal.coefficients _ _ v)
    obtain ⟨i,hi⟩:=nonzero_coordinate (basis n d) nz
    let u: Spectrum.grade n d a (readout i.1.val a):=⟨basis n d i,simultaneous n d i a⟩
    have hc:=HasDerivAt.inner ℂ (hasDerivAt_const (0:ℝ) u.val) D
    simp only [inner_zero_left,add_zero,inner_smul_right,eq,Spectrum.eigen_coeff n d a _ u] at hc
    have h':=hc.unique ((Flux.oscillator_tangent _).mul_const (inner ℂ u.val v.val))
    have H:(inner ℂ u.val v.val)≠0:=hi
    refine ⟨i.1,Complex.ofReal_injective ?_⟩
    apply mul_right_cancel₀ Complex.I_ne_zero
    apply mul_right_cancel₀ H
    rw [←h'];ring
  · rintro ⟨q,rfl⟩
    obtain ⟨u,nz⟩:=realise n d q hy
    let w:Spectrum.grade n d a (readout q.val a):=⟨u.val,(mem_iff n d).mp u.property a⟩
    obtain ⟨v,he,eq⟩:=Spectrum.eigen_of_grade _ _ _ _ w;exact ⟨v,he ▸ nz,eq⟩
#print axioms realise
#print axioms eigenvalue_iff
end LQG.Kinematics.Graph.PL.Surface.Joint
