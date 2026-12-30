import LQG.SpinFoam.CompactifiedAngularGap
import LQG.SpinFoam.PairedAngularClassification

/-! For actual gauge-fixed Lorentz frames, an arbitrarily high boost
cannot make all the independently normalized two-column incidences small.
The bound is uniform on the entire complement of a compact group region;
no angular critical point is merely hidden by a large finite cutoff. -/
namespace LQG.SpinFoam.AngularTriangle.Projective
open Complex Matrix Set GroupHessian Benchmark
noncomputable section
def entries(X:Frame):Raw:=fun r c=>X.val r c
def normalized(X:Frame):Raw:=((‖entries X‖:ℂ)⁻¹) • entries X
theorem entries_nz(X:Frame):entries X≠0:=by
  intro h
  have eq:X.val=(0:Mat2):=congrArg Matrix.of h
  have one:=X.property;rw [eq,Matrix.det_zero] at one;exact zero_ne_one one
theorem normalized_unit(X:Frame):‖normalized X‖=1:=by
  simp [normalized,norm_smul,abs_of_nonneg (norm_nonneg _),entries_nz]
theorem normalized_det(X:Frame):‖(Matrix.of (normalized X)).det‖=(‖entries X‖^2)⁻¹:=by
  have eq:Matrix.of (normalized X)=((‖entries X‖:ℂ)⁻¹) • X.val:=rfl
  rw [eq,Matrix.det_smul,X.property,mul_one,norm_pow,norm_inv]
  simp [Complex.norm_real,abs_of_nonneg (norm_nonneg _)]
def drawing(X:Tet→Frame):Pack:=fun i=>normalized (X i.succ)
theorem drawing_shell(X:Tet→Frame):drawing X∈shell:=by
  intro i _;simpa only [drawing,Metric.mem_sphere,dist_zero_right] using normalized_unit (X i.succ)
theorem physical_gap{R:Corners}{T:Tet→Frame}(M:Matched R T)(U:∀a b,CompactFrame (R a b))(C:RapidityCover T):
    ∃δ B:ℝ,0<δ ∧ 0<B ∧ ∀X:Tet→Frame,(∃i:Fin 4,B≤‖entries (X i.succ)‖)→δ≤cost R (drawing X):=by
  classical
  choose c cp lower using fun i=>uniform_cost M U C i
  let cs:=Finset.univ.image c
  have ne:cs.Nonempty:=⟨c 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  let d:=cs.min' ne
  have dp:0<d:=by obtain ⟨i,_,e⟩:=Finset.mem_image.mp (cs.min'_mem ne);change 0<cs.min' ne;rw [←e];exact cp i
  let B:=max 1 (2/d)
  have bp:0<B:=lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨d/2,B,half_pos dp,bp,?_⟩
  rintro X ⟨i,far⟩
  let v:=‖entries (X i.succ)‖
  have v1:1≤v:=(le_max_left ..).trans far
  have v2:2/d≤v:=(le_max_right ..).trans far
  have low:=lower i (drawing X) (drawing_shell X)
  change c i≤‖(Matrix.of (normalized (X i.succ))).det‖+_ at low
  rw [normalized_det] at low
  have upper:(v^2)⁻¹≤d/2:=by
    apply (inv_le_comm₀ (by positivity) (half_pos dp)).2
    have y:(d/2)⁻¹=2/d:=by field_simp
    rw [y];exact v2.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr v1) (show 0≤v by positivity)])
  have minc:d≤c i:=cs.min'_le _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  change c i≤(v^2)⁻¹+_ at low;linarith
theorem benchmark_exterior:
    ∃δ B:ℝ,0<δ ∧ 0<B ∧ ∀X:Tet→Frame,(∃i:Fin 4,B≤‖entries (X i.succ)‖)→δ≤cost (corner data) (drawing X):=
  physical_gap (all_angles_match data (fun e=>(Benchmark.wedge e).saturates) (fun e=>(Benchmark.wedge e).critical)) (compact_axes data) benchmark_cover
#print axioms physical_gap
#print axioms benchmark_exterior
end
end LQG.SpinFoam.AngularTriangle.Projective
