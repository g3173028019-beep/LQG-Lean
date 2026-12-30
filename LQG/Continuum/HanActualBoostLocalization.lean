import LQG.Continuum.HanNormalizedConcentration
/-! Gauge-invariant geometric content of concentration. Every fixed
strictly positive relative rapidity is exponentially unlikely at a fixed
finite box under the normalized absolute microscopic ensemble. -/
noncomputable section
open Finset Set MeasureTheory Filter Real
open scoped Topology
namespace LQG.Continuum.Pocket
open CubeStar HanPolar BoostRadial BoostJet CenterResidue LQG.SpinFoam
theorem repel_mono {a b:ℝ}(a0:0 ≤ a)(ab:a ≤ b):repel a ≤ repel b:=by
  have hx:0 ≤ sinh a:=sinh_nonneg_iff.mpr a0
  have h:sqRap a ≤ sqRap b:=pow_le_pow_left₀ hx (sinh_le_sinh.mpr ab) 2
  unfold repel;apply (div_le_div_iff₀ (by unfold sqRap;positivity) (by unfold sqRap;positivity)).mpr;linarith
theorem cap_away {d R:ℝ}(hd:0<d)(h:d ≤ R):capR R ≤ capR d:=by
  have z:=repel_mono (a:=d/2) (b:=R/2) (by positivity) (by linarith)
  unfold capR;linarith
theorem qWord_le_one (xs:List Frame):qWord xs ≤ 1:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>exact (mul_le_of_le_one_left (word_floor xs).1 (q_range a).2).trans ih
theorem point_word_le {xs:List Frame}{G:Frame}(mem:G∈xs):qWord xs ≤ qFrame G:=by
  induction xs with
  | nil=>simp at mem
  | cons a xs ih=>
    change qFrame a*qWord xs ≤ _
    rcases List.mem_cons.mp mem with h|h
    · subst a
      have b:qWord xs ≤ 1:=qWord_le_one xs
      exact mul_le_of_le_one_right (q_range _).1 b
    · exact (mul_le_of_le_one_left (word_floor _).1 (q_range a).2).trans (ih h)
variable {V:Type*}[Fintype V][AddCommGroup V]
def awayBoost (δ:Axis→V)(p:V×Plane)(k:Fin 4)(d:ℝ):Set (CubeStar.Field V):=
 {X | d ≤ rDist (unrotated δ p.1 p.2 k X)}
theorem rapidity_forces (δ:Axis→V)(g:ℝ)(p:V×Plane)(k:Fin 4){d:ℝ}(hd:0<d):
 awayBoost δ p k d⊆offPeak δ g p (max (capR d) floorQ):=by
  intro X hx
  let G:=unrotated δ p.1 p.2 k X
  have mem:G∈rawList δ p.1 p.2 X:=List.mem_map.mpr ⟨unrotated δ p.1 p.2 k,List.mem_ofFn.mpr ⟨k,rfl⟩,rfl⟩
  change |rows δ g p.1 p.2 X 0| ≤ _
  rw [←origin_mode]
  exact (BoostRadial.half_word (-g) _).trans ((point_word_le mem).trans (max_le_max_right floorQ (cap_away hd hx)))
theorem true_boost_localization {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ)(p:V×Plane)(k:Fin 4){d:ℝ}(hd:0<d):
 ∃B r:ℝ,0 ≤ B ∧ 0<r ∧ r<1 ∧ ∀m:ℕ,1 ≤ m→absProbability δ t g m (awayBoost δ p k d) ≤ B*r^m:=by
  have c:max (capR d) floorQ<1:=max_lt (cap_strict hd.ne') (by norm_num [floorQ])
  obtain ⟨B,r,b,r0,r1,H⟩:=peaked_condensation ht δ g p c
  exact ⟨B,r,b,r0,r1,fun m hm=>(subset_probability ht δ g hm (rapidity_forces δ g p k hd)).trans (H m hm)⟩
#print axioms rapidity_forces
#print axioms true_boost_localization
end LQG.Continuum.Pocket


