import LQG.SpinFoam.ShiftedReggeBranches
import LQG.SpinFoam.MovingLabelExterior
import LQG.SpinFoam.FiniteSaddleAssembly
/-! Pointwise in each fixed collection δₑ (not a shape or model average),
the same two nonzero Gaussian branches work simultaneously for all
principal series embeddings ρₑ(m)=mγjₑ+δₑ. The original unbounded Haar
tail and ten angular integrals are included. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved.GramSector
open Complex Set Filter MeasureTheory GroupHessian CriticalConfiguration Finset
open scoped Topology
noncomputable section
variable {γ:ℝ}
def movingOriginal(S:GramSector γ)(δ:Face→ℝ)(m:ℕ):ℂ:=spinFactors γ S.D.twoSpin m*(∫G,bare4 S.D (drifting S.labels δ m) m G ∂haar4)
lemma drift_bounded(p δ:Face→ℝ)(m:ℕ)(e:Face):drifting p δ m e∈Icc (p e-|δ e|) (p e+|δ e|):=by
  have a:|δ e/(m:ℝ)|≤|δ e|:=by
    cases m with
    | zero=>simp
    | succ m=>rw [abs_div,abs_of_nonneg (show 0≤(m.succ:ℝ) from Nat.cast_nonneg _)];exact div_le_self (abs_nonneg _) (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m)))
  obtain ⟨l,r⟩:=abs_le.mp a;constructor <;>unfold drifting <;>linarith
theorem simultaneous_pair(S:GramSector γ):
    ∃a:Bool→ℂ,(∀o:Bool,a o≠0 ∧ (a o)^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix (S.config o) S.labels)).det ∧ (S.config o).fresnelWeight γ (a o)≠0) ∧
    ∀δ:Face→ℝ,Tendsto (fun m:ℕ=>(m:ℂ)^12*S.movingOriginal δ m-
       16*((S.phase false)^m*(S.branchInsertion false δ*(S.config false).fresnelWeight γ (a false))+(S.phase true)^m*(S.branchInsertion true δ*(S.config true).fresnelWeight γ (a true)))) atTop (𝓝 0):=by
  classical
  choose a an det nz P using S.shifted_signed
  obtain ⟨V,nbr,dis⟩:=choose_disjoint S.injective
  choose W wm wb ws plateau L using fun t:LiftIndex=>P t.1 t.2 (V t) ((nbr t).2.mem_nhds (nbr t).1)
  obtain ⟨U,uo,geom,unit⟩:=locally_one nbr dis ws plateau
  refine ⟨a,fun o=>⟨an o,det o,nz o⟩,?_⟩;intro δ
  let q:=drifting S.labels δ
  have I(m:ℕ):Integrable (bare4 S.D (q m) m) haar4:=(env_haar4 S.D).mono' (bare_measurable _ _ _).aestronglyMeasurable (ae_of_all _ (bare_bound _ _ _))
  have ext:=MovingLabel.noncompact_moving S uo geom q (fun e=>Icc (S.labels e-|δ e|) (S.labels e+|δ e|)) (fun _=>isCompact_Icc) (drift_bounded S.labels δ) 22
  have R:=join_remainder I wm wb unit 22 ext
  have E:=(spin_ratio γ S.D.twoSpin).mul R
  have Q:=tendsto_finsetSum univ (fun (i:LiftIndex) _=>L i δ)
  simp only [sum_const_zero] at Q
  have T:=E.add Q;simp only [mul_zero,add_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have count:(∑i:LiftIndex,(S.phase i.1)^m*(S.branchInsertion i.1 δ*(S.config i.1).fresnelWeight γ (a i.1)))=
      16*((S.phase false)^m*(S.branchInsertion false δ*(S.config false).fresnelWeight γ (a false))+(S.phase true)^m*(S.branchInsertion true δ*(S.config true).fresnelWeight γ (a true))):=by
    rw [Fintype.sum_prod_type];simp only [sum_const,card_univ,Fintype.card_pi,Fintype.card_bool,prod_const,Fintype.card_fin,nsmul_eq_mul]
    norm_num [Fintype.sum_bool];ring
  rw [sum_sub_distrib,count]
  unfold driftingPacket movingOriginal
  change _= (m:ℂ)^12*(spinFactors γ S.D.twoSpin m*(∫G,bare4 S.D (q m) m G ∂haar4))-_
  rw [←mul_sum,←mul_sum]
  have n:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne';field_simp [n];ring
#print axioms simultaneous_pair
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved.GramSector
