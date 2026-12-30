import LQG.Kinematics.IntrinsicGaussAdjoint
import LQG.Kinematics.ProductCylinderHilbert
/-! Complete dense domain for the enlarged analytic-Diff Gauss theory:
all actual finite bipartite projected networks, including every finite
spin and every genuine spatial vertex multiplicity. Orthogonality to
the family forces a square-integrable Gauss vector to vanish. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Bipartite
open PL Set MeasureTheory Spin
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
structure Network where
  J:Finset Flag
  n:J→ℕ
  p:Spin.Indices n
def ket (q:Network):gauss:=projected q.J q.n q.p
theorem no_adjoint (v:gauss) (dark:∀q:Network,inner ℂ (ket q) v=0) (J:Finset Flag):adj J (view v.val)=0:=by
  let z:=adj J (view v.val);have inv:z∈(Γ J).gaussSpace:=finite_constraint J v
  have raw (n:J→ℕ) (p:Spin.Indices n):inner ℂ (embed (Spin.net n p)) z=0:=by
    have eq:=(Γ J).gaussSpace.inner_starProjection_left_eq_right (embed (Spin.net n p)) z
    rw [(Γ J).gauss_projector_toLp,Submodule.starProjection_eq_self_iff.mpr inv] at eq
    calc _=inner ℂ (embed ((Γ J).gaussMean (Spin.net n p))) z:=eq.symm
         _=inner ℂ (finite J (embed ((Γ J).gaussMean (Spin.net n p)))) (view v.val):=pair ..
         _=inner ℂ (view (ket ⟨J,n,p⟩).val) (view v.val):=congrArg (fun a:BankH=>inner ℂ a (view v.val)) (seen J _ ((Γ J).gaussMean_invariant (Spin.net n p))).symm
         _=0:=(view.inner_map_map _ _).trans (dark ⟨J,n,p⟩)
  have h (s:J→Label):inner ℂ (PW.state _ s) z=0:=by
    let n:J→ℕ:=fun i=>(s i).twiceJ;let p:Spin.Indices n:=fun i=>((s i).src,(s i).tgt)
    change inner ℂ (PW.scale J s • embed (Spin.net n p)) z=0
    rw [inner_smul_left,raw n p,mul_zero]
  have pp:=PW.parseval _ z;simp only [h,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,tsum_zero] at pp
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero pp.symm)
theorem exhaustive (v:gauss) (dark:∀q:Network,inner ℂ (ket q) v=0):v=0:=by
  let z:=view v.val;let L:=innerSL ℂ z
  have every (J:Finset Flag) (f:Space J):finite J f∈L.ker:=by
    change inner ℂ z (finite J f)=0;apply inner_eq_zero_symm.mp
    rw [←pair,no_adjoint v dark,inner_zero_right]
  have dense:L.ker.topologicalClosure=⊤:=by
    apply LQG.Kinematics.Cyl.total_of_cylinders;intro S hs
    obtain ⟨J,V,m,rfl⟩:=(mem_measurableCylinders S).mp hs
    let f:=indicatorConstLp 2 m (measure_ne_top (graphHaar J) _) (1:ℂ)
    have q:⇑f=ᵐ[graphHaar J] V.indicator (fun _=>(1:ℂ)):=indicatorConstLp_coeFn
    have k:⇑(indicatorConstLp 2 (m.cylinder J) (measure_ne_top framesLaw _) (1:ℂ))=ᵐ[framesLaw] (MeasureTheory.cylinder J V).indicator (fun _=>(1:ℂ)):=indicatorConstLp_coeFn
    have eq:indicatorConstLp 2 (m.cylinder J) (measure_ne_top framesLaw _) (1:ℂ)=finite J f:=by
      apply Lp.ext;filter_upwards [k,Lp.coeFn_compMeasurePreserving f (actual J),(actual J).quasiMeasurePreserving.ae_eq_comp q] with w hw a b
      refine hw.trans (Eq.trans ?_ (b.symm.trans a.symm));change (cylinder J V).indicator (fun _=>(1:ℂ)) w=V.indicator (fun _=>(1:ℂ)) (limit J w)
      by_cases yes:limit J w∈V
      · rw [Set.indicator_of_mem yes,Set.indicator_of_mem (show w∈cylinder J V from yes)]
      · rw [Set.indicator_of_notMem yes,Set.indicator_of_notMem (show w∉cylinder J V from yes)]
    rw [eq];exact every J f
  have top:L.ker=⊤:=L.isClosed_ker.submodule_topologicalClosure_eq.symm.trans dense
  have hit:z∈L.ker:=top ▸ (show z∈(⊤:Submodule ℂ BankH) from trivial)
  change inner ℂ z z=0 at hit;exact Subtype.ext (view.injective ((inner_self_eq_zero.mp hit).trans (map_zero view).symm))
theorem gauss_closed:IsClosed (gauss:Set Hilbert):=by
  have eq:(gauss:Set Hilbert)=⋂g:Point→SU2,{v:Hilbert|G g v=v}:=by ext;simp only [mem_iInter,mem_setOf_eq];rfl
  rw [eq];exact isClosed_iInter (fun g=>isClosed_eq (G g).continuous continuous_id)
theorem complete_domain:(Submodule.span ℂ (Set.range ket)).topologicalClosure=⊤:=by
  letI:CompleteSpace gauss:=gauss_closed.completeSpace_coe
  apply Submodule.topologicalClosure_eq_top_iff.mpr;apply bot_unique;intro v h
  exact exhaustive v (fun q=>((Submodule.span ℂ (Set.range ket)).mem_orthogonal v).mp h _ (Submodule.subset_span ⟨q,rfl⟩))
#print axioms exhaustive
#print axioms complete_domain
end LQG.Kinematics.Graph.AnalyticLines.Bipartite
