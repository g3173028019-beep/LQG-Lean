import LQG.SpinFoam.GramReggeExterior
import LQG.SpinFoam.GramReggePackets
import LQG.SpinFoam.FiniteSaddleAssembly
/-! Two actual full-vertex contributions for the entire physical class
of positive, node-admissible stationary Lorentzian boundary data whose
four anchored timelike-normal directions are pairwise noncollinear.
Unlike a single benchmark, arbitrary nonsymmetric positive spins and
boundary-dependent, possibly non-real coefficients are permitted. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved.GramSector
open Complex Set Filter MeasureTheory GroupHessian CriticalConfiguration Finset
open scoped Topology
noncomputable section
variable {γ:ℝ}
def original(S:GramSector γ)(m:ℕ):ℂ:=spinFactors γ S.D.twoSpin m*(∫G,bare4 S.D S.labels m G ∂haar4)
theorem regge_pair(S:GramSector γ):
    ∃a:Bool→ℂ,(∀o:Bool,a o≠0 ∧ (a o)^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix (S.config o) S.labels)).det ∧ (S.config o).fresnelWeight γ (a o)≠0) ∧
    Tendsto (fun m:ℕ=>(m:ℂ)^12*S.original m-
       16*((S.phase false)^m*(S.config false).fresnelWeight γ (a false)+(S.phase true)^m*(S.config true).fresnelWeight γ (a true))) atTop (𝓝 0):=by
  classical
  choose a an det nz P using S.signed_packets
  obtain ⟨V,nbr,dis⟩:=choose_disjoint S.injective
  choose W wm wb ws plateau L using fun t:LiftIndex=>P t.1 t.2 (V t) ((nbr t).2.mem_nhds (nbr t).1)
  obtain ⟨U,uo,geom,unit⟩:=locally_one nbr dis ws plateau
  have I(m:ℕ):Integrable (bare4 S.D S.labels m) haar4:=(env_haar4 S.D).mono' (bare_measurable _ _ _).aestronglyMeasurable (ae_of_all _ (bare_bound _ _ _))
  have R:=join_remainder I wm wb unit 22 (S.flat uo geom S.labels 22)
  have E:=(spin_ratio γ S.D.twoSpin).mul R
  have Q:=tendsto_finsetSum univ (fun (i:LiftIndex) _=>L i)
  simp only [sum_const_zero] at Q
  have T:=E.add Q;simp only [mul_zero,add_zero] at T
  refine ⟨a,fun o=>⟨an o,det o,nz o⟩,T.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have count:(∑i:LiftIndex,(S.phase i.1)^m*(S.config i.1).fresnelWeight γ (a i.1))=
      16*((S.phase false)^m*(S.config false).fresnelWeight γ (a false)+(S.phase true)^m*(S.config true).fresnelWeight γ (a true)):=by
    rw [Fintype.sum_prod_type];simp only [sum_const,card_univ,Fintype.card_pi,Fintype.card_bool,prod_const,Fintype.card_fin,nsmul_eq_mul]
    norm_num [Fintype.sum_bool];ring
  rw [sum_sub_distrib,count]
  unfold packetIntegral original
  rw [←mul_sum,←mul_sum]
  have n:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne';field_simp [n];ring
#print axioms regge_pair
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved.GramSector
