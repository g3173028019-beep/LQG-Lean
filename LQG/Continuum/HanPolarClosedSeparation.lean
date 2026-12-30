import LQG.Continuum.HanPhysicalCenterSection
/-! The compact group in the effective action is the original physical
link rotation, not an auxiliary curvature defined only after peak tracing.
A true closed exceptional set in seven H³ polar draws plus all link
rotations is separated from their exact physical vacuum locus. -/
noncomputable section
open Set Finset Real
open scoped Pointwise
namespace LQG.Continuum.Pocket
open CubeStar HanPolar PolarHaar BoostRadial BoostJet LQG.Kinematics.Graph LQG.SpinFoam
variable {V:Type*}[Fintype V][AddCommGroup V]
theorem tube_ceiling:∃R:ℝ,0<R ∧ ∀G∈tube*tube,rDist G ≤ R:=by
  have non:(tube*tube:Set Frame).Nonempty:=⟨1,Set.mem_mul.mpr ⟨1,tube_unit,1,tube_unit,one_mul 1⟩⟩
  obtain ⟨G,_,mx⟩:=(tube_compact.mul tube_compact).exists_isMaxOn non group_rapidity_cont.continuousOn
  exact ⟨max 1 (rDist G),lt_of_lt_of_le zero_lt_one (le_max_left ..),fun X hx=>(mx hx).trans (le_max_right ..)⟩
def polarBox (V:Type*)(R:ℝ):Set (Both V):=
 (Set.univ.pi fun _:V=>Set.univ.pi fun _:Fin 7=>Icc (-R) R×ˢ (Set.univ:Set SU2))×ˢ (Set.univ:Set (Links V))
theorem polarBox_compact (R:ℝ):IsCompact (polarBox V R):=
 (isCompact_univ_pi (fun _:V=>isCompact_univ_pi (fun _:Fin 7=>isCompact_Icc.prod isCompact_univ))).prod isCompact_univ
theorem bounded_drawing (δ:Axis→V)(p:Both V)(R:ℝ)(ceiling:∀G∈tube*tube,rDist G ≤ R)
 (h:∀v d k,rDist (unrotated δ v d k (representative δ p)) ≤ 1):p∈polarBox V R:=by
  have b:=wedge_to_box δ _ h
  refine ⟨?_,mem_univ _⟩;intro v _ i _
  have q:=ceiling (representative δ p v i) (b v (mem_univ v) i (mem_univ i))
  change rDist (full (sect δ p v i)) ≤ R at q;rw [drawn_rapidity] at q
  exact ⟨abs_le.mp q,mem_univ _⟩
theorem physical_closed_loss {δ:Axis→V}{g:ℝ}{E:Set (Both V)}(cl:IsClosed E)(dis:Disjoint E (physicalCenters δ)):
 ∃c:ℝ,c<1 ∧ ∀Y∈E,∃p:V×Plane,|polarRows δ g p.1 p.2 Y 0| ≤ c:=by
  obtain ⟨R,_,H⟩:=tube_ceiling
  let f(p:V×Plane)(Y:Both V):ℝ:=|polarRows δ g p.1 p.2 Y 0|
  have B(p:V×Plane)(Y:Both V):f p Y ≤ 1:=by
    change |polarRows δ g p.1 p.2 Y 0| ≤ 1
    rw [←section_rows];exact rows_bound .. 
  have M(Y:Both V)(ey:Y∈polarBox V R∩E):¬∀p:V×Plane,f p Y=1:=by
    intro sat;apply Set.disjoint_left.mp dis ey.2
    apply (physical_peak_locus δ g Y).mp;intro v d
    rw [section_rows];exact sat (v,d)
  obtain ⟨c,c1,localBound⟩:=FiniteRead.compact_separates (f:=f) (fun p=>(polarRows_cont δ g p.1 p.2 0).abs) B
    ((polarBox_compact (V:=V) R).inter_right cl) M
  let w:=max (capR 1) floorQ
  have w1:w<1:=max_lt (cap_strict (by norm_num)) (by norm_num [floorQ])
  refine ⟨max c w,max_lt c1 w1,?_⟩
  intro Y hY;by_cases good:Y∈polarBox V R
  · obtain ⟨p,h⟩:=localBound Y ⟨good,hY⟩;exact ⟨p,h.trans (le_max_left ..)⟩
  · have neg:¬∀v d k,rDist (unrotated δ v d k (representative δ Y)) ≤ 1:=fun h=>good (bounded_drawing δ Y R H h)
    push_neg at neg;obtain ⟨v,d,k,h⟩:=neg
    have Q:=rapidity_forces δ g (v,d) k (by norm_num:0<(1:ℝ)) (show representative δ Y∈awayBoost δ (v,d) k 1 from h.le)
    refine ⟨(v,d),?_⟩;rw [←section_rows]
    exact (show |rows δ g v d (representative δ Y) 0| ≤ w from Q).trans (le_max_right ..)
#print axioms bounded_drawing
#print axioms physical_closed_loss
end LQG.Continuum.Pocket
