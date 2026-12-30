import LQG.SpinFoam.MovingRegulatorSymbol
import LQG.SpinFoam.ResolvedAnnularPartition

/-! Uniform local shell estimates for a small regulator s >= 0 *and*
small radius r > 0, including the unregulated slice s=0. A finite
partition is obtained on a common neighborhood of (0,0) times the entire
compact angular test, rather than choosing constants separately for s. -/
namespace LQG.SpinFoam.KernelIBP
open Set Function MeasureTheory Filter Metric
open scoped Topology ContDiff
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
variable (μ:Measure E)[μ.IsAddHaarMeasure]
theorem smooth_inner_cut{B:Type*}[NormedAddCommGroup B][NormedSpace ℝ B][FiniteDimensional ℝ B]{d R:ℝ}(dr:d<R):
    ∃ξ:B→ℂ,ContDiff ℝ ∞ ξ ∧ HasCompactSupport ξ ∧ tsupport ξ⊆closedBall 0 R ∧
      (∀x∈closedBall 0 d,ξ x=1) ∧ ∀x,‖ξ x‖≤1:=by
  obtain ⟨f,s,rg,supp,one⟩:=exists_contDiff_support_eq_eq_one_iff (n:=(⊤:ℕ∞)) (isOpen_ball (x:=(0:B)) (ε:=R)) (isClosed_closedBall (x:=(0:B)) (ε:=d)) (closedBall_subset_ball dr)
  let ξ:=fun x:B=>(f x:ℂ)
  have sub:tsupport ξ⊆closedBall 0 R:=by
    apply (tsupport_comp_subset (g:=fun r:ℝ=>(r:ℂ)) (by simp) f).trans
    rw [tsupport,supp];exact closure_ball_subset_closedBall
  refine ⟨ξ,Complex.ofRealCLM.contDiff.comp s,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sub,sub,?_,?_⟩
  · intro x hx;simp [ξ,(one x).mp hx]
  · intro x;have h:=rg (mem_range_self x);simpa [ξ,abs_of_nonneg h.1] using h.2
theorem twin_estimate{ι:Type*}[Fintype ι](v:ι→E){h:ℝ×E→ℂ}(hs:ContDiff ℝ ∞ h)
    (zero:∀s,fderiv ℝ (fun x=>h (s,x)) 0=0)(bound:∀s,0≤s→∀x,‖h (s,x)‖≤1)(ψ:E→ℂ)
    (ps:ContDiff ℝ ∞ ψ)(pc:HasCompactSupport ψ)(nonvanish:∀y∈tsupport ψ,∃i,movingSymbol h (v i) ((0,0),y)≠0):
    ∃d:ℝ,0<d ∧ ∀N:ℕ,∀A:E→ℂ,ContDiff ℝ ∞ A→∃C:ℝ,0≤C ∧
      ∀s∈Icc 0 d,∀r∈Ioc 0 d,∀m:ℕ,((m:ℝ)*r^2)^N*‖∫y,h (s,r • y)^m*(ψ y*A (r • y)) ∂μ‖≤C:=by
  let V(i:ι):Set (Twin×E):={q | movingSymbol h (v i) q≠0}
  have op:IsOpen (⋃i,V i):=isOpen_iUnion (fun i=>isOpen_ne_fun (movingSymbol_smooth hs _).continuous continuous_const)
  have incl:({0}:Set Twin) ×ˢ tsupport ψ⊆⋃i,V i:=by
    rintro ⟨sr,y⟩ ⟨h0,hy⟩;change sr=0 at h0;subst sr;exact mem_iUnion.mpr (nonvanish y hy)
  obtain ⟨U,W,uo,_,u0,ws,inc⟩:=generalized_tube_lemma isCompact_singleton pc op incl
  obtain ⟨R,Rp,sm⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (uo.mem_nhds (u0 (mem_singleton _)))
  obtain ⟨χ,χs,χc,χsub,χone,_⟩:=smooth_inner_cut (B:=Twin) (d:=R/2) (R:=R) (by linarith)
  refine ⟨R/2,by positivity,?_⟩;intro N A as
  let Z(q:Twin×E):ℂ:=χ q.1*ψ q.2*A (q.1.2 • q.2)
  have zs:ContDiff ℝ ∞ Z:=((χs.comp contDiff_fst).mul (ps.comp contDiff_snd)).mul (as.comp ((contDiff_snd.comp contDiff_fst).smul contDiff_snd))
  have sub:tsupport Z⊆tsupport χ ×ˢ tsupport ψ:=by
    intro k hk;have hw:=tsupport_mul_subset_left (f:=fun t:Twin×E=>χ t.1*ψ t.2) (g:=fun t=>A (t.1.2 • t.2)) hk
    refine ⟨tsupport_comp_subset_preimage (f:=Prod.fst) χ continuous_fst (tsupport_mul_subset_left hw),tsupport_comp_subset_preimage (f:=Prod.snd) ψ continuous_snd (tsupport_mul_subset_right hw)⟩
  have zc:HasCompactSupport Z:=(χc.prod pc).of_isClosed_subset (isClosed_tsupport _) sub
  have ok(q:Twin×E)(hq:q∈tsupport Z):∃i,movingSymbol h (v i) q≠0:=
    mem_iUnion.mp (inc ⟨sm (χsub (sub hq).1),ws (sub hq).2⟩)
  let T:Set Twin:=Set.Ici 0 ×ˢ Set.Ioi 0
  let F(b:Twin)(y:E):ℂ:=h (b.1,b.2 • y)
  have fs(b:Twin):ContDiff ℝ ∞ (F b):=hs.comp (contDiff_const.prodMk (contDiff_const.smul contDiff_id))
  obtain ⟨C,c0,cb⟩:=parameter_partition μ (F:=F) (σ:=fun b:Twin=>b.2^2) (G:=fun i=>movingSymbol h (v i)) v T (fun b hb=>sq_pos_of_pos hb.2) (fun b _=>fs b) (fun i=>movingSymbol_smooth hs _) (fun i b _ y=>by simpa only [Complex.ofReal_pow] using moving_mass_direction hs (v i) y b.1 b.2 (zero _)) (fun b hb y=>bound _ hb.1 _) N Z zs zc ok
  refine ⟨C,c0,?_⟩;intro s hs0 r hr m
  have bχ:χ (s,r)=1:=χone _ (by change max (dist s 0) (dist r 0)≤R/2;simpa [Real.dist_eq,abs_of_nonneg hs0.1,abs_of_pos hr.1] using (max_le hs0.2 hr.2))
  simpa only [moment,F,Z,bχ,one_mul] using cb (s,r) ⟨hs0.1,hr.1⟩ m
#print axioms twin_estimate
end
end LQG.SpinFoam.KernelIBP
