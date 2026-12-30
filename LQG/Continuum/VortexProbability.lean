import LQG.Continuum.ClosedEnsemble
import LQG.Continuum.JointCenterLimit
/-! Integrated probability of an actual open center vortex sheet. The
event is measurable: each cube's mod-two boundary depends on the signs of
six continuous matrix half traces. All integrals use the normalized
absolute microscopic density of the complete periodic link assignment. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph LQG.Continuum.Cube MatrixClass CenterResidue

def faceCount {l:ℕ} (U:Config l) (x:Lattice l) (i j:Dir):ℕ:=
  bitCount (negative (evaluate (asLinks U) x i j))
def cubeCount {l:ℕ} (U:Config l) (x:Lattice l) (i j k:Dir):ℕ:=
  faceCount U (next x i) j k+faceCount U x j k+faceCount U (next x j) i k+
  faceCount U x i k+faceCount U (next x k) i j+faceCount U x i j

theorem count_measurable {l:ℕ} (x:Lattice l) (i j:Dir):Measurable (fun U:Config l=>faceCount U x i j):=by
  let g:=fun U:Config l=>su2HalfTr (evaluate (asLinks U) x i j)
  have hv:Continuous g:=by
    apply continuous_su2HalfTr.comp
    unfold evaluate asLinks square;fun_prop
  have h:(fun U:Config l=>faceCount U x i j)=fun U=>if g U<0 then 1 else 0:=by
    funext U;by_cases hh:g U<0 <;> simp_all [faceCount,negative,g,bitCount]
  rw [h];exact measurable_const.ite (isOpen_lt hv continuous_const).measurableSet measurable_const

theorem measurable_cube {l:ℕ} (x:Lattice l) (i j k:Dir):
    MeasurableSet {U:Config l | charge U x i j k≠0}:=by
  have hc:Measurable (fun U:Config l=>cubeCount U x i j k) :=
    (((((count_measurable _ _ _).add (count_measurable _ _ _)).add (count_measurable _ _ _)).add
      (count_measurable _ _ _)).add (count_measurable _ _ _)).add (count_measurable _ _ _)
  have hcast (U:Config l):(cubeCount U x i j k:ZMod 2)=charge U x i j k:=by simp [cubeCount,charge,faceCount,measured]
  have hs:{U:Config l|charge U x i j k≠0}=(fun U=>cubeCount U x i j k) ⁻¹' {v:ℕ|¬Even v}:=by
    ext U;change charge U x i j k≠0 ↔ ¬Even (cubeCount U x i j k)
    rw [←hcast];exact not_congr ZMod.natCast_eq_zero_iff_even
  rw [hs];exact hc (Set.to_countable _).measurableSet

theorem open_measurable (l:ℕ):MeasurableSet (openSheet l):=by
  have hs:openSheet l=⋃ x:Lattice l,⋃ i:Dir,⋃ j:Dir,⋃ k:Dir,{U:Config l|charge U x i j k≠0}:=by
    ext U;simp [openSheet]
  rw [hs];exact MeasurableSet.iUnion fun x=>MeasurableSet.iUnion fun i=>MeasurableSet.iUnion fun j=>
    MeasurableSet.iUnion (fun k=>measurable_cube x i j k)

def openFraction (l:ℕ) (t:ℝ) (m:ℕ):ℝ:=
  (∫U,(openSheet l).indicator (absoluteWeight t m) U ∂linkLaw l)/totalMass l t m
theorem open_control {l m:ℕ} {t:ℝ} (hm:1 ≤ m) (ht:t∈band):
    0 ≤ openFraction l t m ∧ openFraction l t m ≤ defectFraction l (17/18) t m:=by
  have hp:0 ≤ totalMass l t m:=(floor_pos l m).le.trans (absolute_partition_lower hm ht)
  have hn:0 ≤ ∫U,(openSheet l).indicator (absoluteWeight t m) U ∂linkLaw l:=
    integral_nonneg fun U=>(indicator_nonneg fun _ _=>abs_nonneg _) U
  refine ⟨div_nonneg hn hp,div_le_div_of_nonneg_right ?_ hp⟩
  apply integral_mono ((total_integrable l t m).indicator (open_measurable l))
    ((total_integrable l t m).indicator (measurable_defect l _))
  intro U;by_cases h:U∈openSheet l
  · simp [indicator_of_mem h,indicator_of_mem (open_subset l h)]
  · rw [indicator_of_notMem h];exact (indicator_nonneg fun _ _=>abs_nonneg _) U

/-- The measure of **any** nonzero cubical center charge tends to zero, even
while the number of sites grows with V log(m)=o(m). -/
theorem joint_vortex_closure {t:ℝ} (ht:t∈band) (L:ℕ→ℕ)
    (hV:Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)*log (m:ℝ)/(m:ℝ)) atTop (𝓝 0)):
    Tendsto (fun m:ℕ=>openFraction (L m) t m) atTop (𝓝 0):=by
  exact squeeze_zero' ((eventually_ge_atTop (1:ℕ)).mono fun m hm=>(open_control (l:=L m) hm ht).1)
    ((eventually_ge_atTop (1:ℕ)).mono fun m hm=>(open_control (l:=L m) hm ht).2)
    (joint_concentration (a:=17/18) (by norm_num) ht L hV)

theorem fixed_vortex_closure {t:ℝ} (ht:t∈band) (l:ℕ):Tendsto (openFraction l t) atTop (𝓝 0):=by
  exact squeeze_zero' ((eventually_ge_atTop (1:ℕ)).mono fun m hm=>(open_control (l:=l) hm ht).1)
    ((eventually_ge_atTop (1:ℕ)).mono fun m hm=>(open_control (l:=l) hm ht).2)
    (finite_lattice_concentration (a:=17/18) (by norm_num) ht l)
#print axioms open_measurable
#print axioms joint_vortex_closure
#print axioms fixed_vortex_closure
end LQG.Continuum.Sheet
