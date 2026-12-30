import LQG.Kinematics.JointGaussCylinderCore
import LQG.Kinematics.JointSpatialVacuum
/-! A non-normal distribution solving both constraints on the dense
Gauss cylinder core: every actual ambient shear of a triangular Wilson
loop evaluates to the SU(2) dimension. Bessel excludes any Hilbert
vector giving this functional. This is flat evaluation, not counting-
measure orbit averaging or a Hamiltonian-constraint solution. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
def triangle (z:Pin.Seed):SU2:=rel z (.X (base 0)) 0 1*rel z (.X (base 1)) 1 0*rel z closing 1 0
theorem physical_triangle (z:Pin.Seed):Shear.atParam 0 (Pin.conn z)=triangle z:=(Shear.at0 _).trans
  (face_bank (fun i=>Pin.atParam z i.1 i.2))
theorem triangle_regular:FiniteCoords triangle ∧ Continuous triangle ∧ triangle 1=1:=by
  have h (c:Track) (s t:ℝ):FiniteCoords (fun z=>rel z c s t) ∧ Continuous (fun z=>rel z c s t):=
    ⟨finite_pair (fun x y:SU2=>x⁻¹*y) (endpoint_finite c s) (endpoint_finite c t),(endpoint_cts c s).inv.mul (endpoint_cts c t)⟩
  exact ⟨finite_pair (·*·) (finite_pair (·*·) (h _ _ _).1 (h _ _ _).1) (h _ _ _).1,
    ((h _ _ _).2.mul (h _ _ _).2).mul (h _ _ _).2,by simp [triangle,rel,endpoint_flat]⟩
theorem triangle_rep (j:ℕ):HasRep (Shear.state j 0) (Spin.character j ∘ triangle):=by
  obtain ⟨I,hi⟩:=triangle_regular.1
  refine ⟨(Spin.Dc j).matrix_trace.comp triangle_regular.2.1,⟨I,fun z w eq=>congrArg (Spin.character j) (hi z w eq)⟩,?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving (Shear.state j 0) Pin.conn_law,
    Pin.conn_law.quasiMeasurePreserving.ae_eq_comp (Shear.state_eq j 0)] with z a b
  exact a.trans (b.trans (congrArg (Spin.character j) (physical_triangle z)))
def wilson (j:ℕ):gaussTests:=⟨⟨Shear.state j 0,base_gauss j⟩,_,triangle_rep j⟩
theorem character_unit (j:ℕ):Spin.character j 1=(j+1:ℂ):=by
  rw [Spin.character,show Spin.D j 1=1 from congrArg Subtype.val ((Lightlike.SU2.spinRep j).map_one)]
  simp [Matrix.trace_one,Spin.I]
theorem wilson_flat (j:ℕ):physicalFlat (wilson j)=(j+1:ℂ):=by
  change eval (unGauss (wilson j)) 1=_
  rw [rep_unique (eval_rep (unGauss (wilson j))) (triangle_rep j),Function.comp_apply,triangle_regular.2.2,character_unit]
def bend (t:ℝ):spatial:=⟨_,whole_in (Symmetry.fiber (quad t)) (spatial_analytic _).contDiff (spatial_analytic _).contDiff⟩
def bentWilson (j:ℕ) (t:ℝ):gaussTests:=spatialTest (bend t) (wilson j)
theorem physical_bend (j:ℕ) (t:ℝ):(bentWilson j t).val.val=Shear.state j t:=
  (whole_agrees (Symmetry.fiber (quad t)) (spatial_analytic _).contDiff (spatial_analytic _).contDiff _).trans
    ((Symmetry.U_fiber (quad t) _).trans (actual_orbit j t))
theorem nonnormal (u:Hilbert):¬(∀v:gaussTests,inner ℂ u v.val.val=physicalFlat v):=by
  intro rep
  have haveVal (t:ℝ):inner ℂ u (Shear.state 1 t)=2:=by
    rw [←physical_bend,rep,show physicalFlat (bentWilson 1 t)=physicalFlat (wilson 1) from flat_gauss_spatial ..,wilson_flat];norm_num
  have each (t:ℝ):‖inner ℂ (Shear.state 1 t) u‖^2=4:=by rw [norm_inner_symm,haveVal];norm_num
  have summ:Summable (fun t:ℝ=>‖inner ℂ (Shear.state 1 t) u‖^2):=(Shear.orthonormal 1 one_ne_zero).inner_products_summable u
  simp_rw [each] at summ;have impossible:(4:ℝ)=0:=(summable_const_iff _).mp summ;norm_num at impossible
#print axioms wilson_flat
#print axioms physical_bend
#print axioms nonnormal
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
