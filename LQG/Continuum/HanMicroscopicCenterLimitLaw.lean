import LQG.Continuum.HanLiftedLatticeProbability
/-! Actual subsequential microscopic link laws on the countably infinite
rooted Z⁴ lattice in the ABSOLUTE Han theory. For arbitrary growing
periods, each compact weak cluster law lives almost surely on fields
flat modulo the center; the measured Z₂ flux satisfies d₂=0 in every
cube simultaneously. This is a local scale limit, not the continuum
Yang–Mills pressure, mass gap, or a macroscopic area law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.L2Operator BoundedContinuousFunction
universe u
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket MatrixClass CenterResidue LQG.Kinematics.Graph
variable (V:ℕ→Type u)[∀n,Fintype (V n)][∀n,AddCommGroup (V n)](δ:∀n,Axis→V n)(v:∀n,V n)
def seqLaw {t:ℝ}(ht:t∈band)(g:ℝ)(n:ℕ):ProbabilityMeasure Cube.GaugeField:=latticeLaw (δ n) (v n) ht g n
theorem loss_tends {t:ℝ}(ht:t∈band)(g:ℝ)(x:Cube.Site)(d:Plane):
 Tendsto (fun n:ℕ=>∫W,lossOf x d W ∂(seqLaw V δ v ht g n).toMeasure) atTop (𝓝 0):=by
  apply tendsto_order.mpr;constructor
  · intro a an;exact Eventually.of_forall (fun n=>an.trans_le (integral_nonneg (fun W=>(loss_in_unit x d W).1)))
  · intro a ap;have half:0<a/2:=by linarith
    let E:Set SU2:={U|a/2 ≤ 1-|wilson 1 U|}
    have ec:IsClosed E:=isClosed_le continuous_const (continuous_const.sub (wilson_cont 1).abs)
    have excludes (U:SU2)(h:U=1 ∨ U=Lightlike.SU2.negOne):U∉E:=by
      intro p;change a/2 ≤ 1-|wilson 1 U| at p
      have z:|wilson 1 U|=1:=(fundamental_rigid U).mpr h
      rw [z,sub_self] at p;exact half.not_ge p
    have uniform:=physical_link_center.{u} ht g ec (excludes _ (Or.inl rfl)) (excludes _ (Or.inr rfl)) half
    filter_upwards [(tendsto_add_atTop_nat 1).eventually uniform] with n U
    have P:=U (V n) (δ n) (v n+RectFlux.shift (δ n) x) d
    have F:=mean_loss (δ n) (v n) ht g n x d half
    change (∫W,lossOf x d W ∂(latticeLaw (δ n) (v n) ht g n).toMeasure)<a
    exact F.trans_lt ((add_lt_add_right P _).trans_eq (by ring))
def centralLaw (W:Cube.GaugeField):Prop:=∀x i j,∃b:Bool,Cube.squareAt W x i j=centerTag b
theorem central_of_readout (W:Cube.GaugeField)(H:∀x d,lossOf x d W=0):centralLaw W:=by
  have oriented(x:Cube.Site)(i j:Axis)(ij:i<j):∃b:Bool,Cube.squareAt W x i j=centerTag b:=by
    obtain ⟨d,rfl,rfl⟩:=RectFlux.oriented_plane i j ij
    have h:=H x d;unfold lossOf at h
    have eq:|wilson 1 (faceOf x d W)|=1:=by linarith only [h]
    rcases (fundamental_rigid _).mp eq with p|p
    · exact ⟨false,p⟩
    · exact ⟨true,p⟩
  intro x i j;rcases lt_trichotomy i j with ij|rfl|ji
  · exact oriented x i j ij
  · exact ⟨false,by simp [Cube.squareAt,Cube.square,centerTag]⟩
  · obtain ⟨b,B⟩:=oriented x j i ji;refine ⟨b,?_⟩
    rw [Cube.square_flip W x j i,B,center_inv]
theorem closed_of_central (W:Cube.GaugeField)(h:centralLaw W):∀x i j k,Cube.d2 (Cube.flux W) x i j k=0:=by
  apply Cube.vortex_sheet_closed;intro x i j;obtain ⟨z,H⟩:=h x i j;rw [H]
  cases z <;> norm_num [Cube.opdist,Cube.center,Cube.negative,centerTag,su2HalfTr,Lightlike.SU2.negOne_coe]
theorem cluster_is_central {t:ℝ}(ht:t∈band)(g:ℝ){φ:ℕ→ℕ}(inc:StrictMono φ){μ:ProbabilityMeasure Cube.GaugeField}
 (weak:Tendsto ((seqLaw V δ v ht g) ∘ φ) atTop (𝓝 μ)):
 ∀ᵐ W ∂μ.toMeasure,centralLaw W ∧ ∀x i j k,Cube.d2 (Cube.flux W) x i j k=0:=by
  have lo(x:Cube.Site)(d:Plane):∀ᵐW∂μ.toMeasure,lossOf x d W=0:=by
    let f:Cube.GaugeField →ᵇ ℝ:=BoundedContinuousFunction.mkOfCompact ⟨lossOf x d,loss_cont x d⟩
    have Q:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak f
    change Tendsto (fun k=>∫W,lossOf x d W ∂(seqLaw V δ v ht g (φ k)).toMeasure) atTop (𝓝 (∫W,lossOf x d W ∂μ.toMeasure)) at Q
    have P:=(loss_tends V δ v ht g x d).comp inc.tendsto_atTop
    have eq:(∫W,lossOf x d W ∂μ.toMeasure)=0:=tendsto_nhds_unique Q P
    have integ:Integrable (lossOf x d) μ.toMeasure:=(loss_cont x d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (integral_eq_zero_iff_of_nonneg (fun W=>(loss_in_unit x d W).1) integ).mp eq
  filter_upwards [ae_all_iff.mpr (fun x=>ae_all_iff.mpr (fun d=>lo x d))] with W H
  have c:=central_of_readout W H;exact ⟨c,closed_of_central W c⟩
theorem actual_weak_subsequence {t:ℝ}(ht:t∈band)(g:ℝ):
 ∃ μ:ProbabilityMeasure Cube.GaugeField,∃φ:ℕ→ℕ,StrictMono φ ∧ Tendsto ((seqLaw V δ v ht g) ∘ φ) atTop (𝓝 μ) ∧
 (∀ᵐ W ∂μ.toMeasure,centralLaw W ∧ ∀x i j k,Cube.d2 (Cube.flux W) x i j k=0):=by
  obtain ⟨μ,φ,inc,lim⟩:=CompactSpace.tendsto_subseq (seqLaw V δ v ht g)
  exact ⟨μ,φ,inc,lim,cluster_is_central V δ v ht g inc lim⟩
#print axioms loss_tends
#print axioms cluster_is_central
#print axioms actual_weak_subsequence
end LQG.Continuum.HanBulk
