import LQG.Kinematics.CubicRefinement
import Mathlib.LinearAlgebra.Matrix.Notation
/-! A counterclockwise unit square parallel to xy in the odd transverse
z=1 plane. None of its four edges is a child of any coarser link. Its
holonomy is exactly Haar, independently of the entire coarse configuration,
and its physical side length is 2^{-level}. -/
noncomputable section
namespace LQG.Kinematics.Graph.Cubic
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open LQG.Kinematics.Graph.Infinite (edgeLaw ordered orient)
def corners : Fin 4 → Vertex := ![![0,0,1],![1,0,1],![1,1,1],![0,1,1]]
def side : Fin 4 → Edge := ![(0,corners 0),(1,corners 1),(0,corners 3),(1,corners 0)]
def reversed : Fin 4 → Bool := ![false,false,true,true]
theorem sides_inj : Function.Injective side := by intro a b; fin_cases a <;> fin_cases b <;> decide
def face (a : Edge → SU2) : SU2 := ordered 4 fun i => orient (reversed i) (a (side i))
theorem face_law : MeasurePreserving face (edgeLaw Edge) H := Infinite.signed_haar 3 ⟨side,sides_inj⟩ reversed

theorem incidence :
    lattice.target (side 0) = corners 1 ∧ lattice.target (side 1) = corners 2 ∧
    lattice.target (side 2) = corners 2 ∧ lattice.target (side 3) = corners 3 := by decide

theorem face_gauge (g : Vertex → SU2) (a : Edge → SU2) :
    face (lattice.gauge g a) = g (corners 0) * face a * (g (corners 0))⁻¹ := by
  have expansion (b : Edge → SU2) : face b = b (side 0)*(b (side 1)*((b (side 2))⁻¹*(b (side 3))⁻¹)) := by
    simp [face,Infinite.ordered,Infinite.orient,reversed]
  rw [expansion,expansion]
  simp only [Graph.gauge,incidence.1,incidence.2.1,incidence.2.2.1,incidence.2.2.2,mul_inv_rev,inv_inv]
  change _ = g (corners 0)*(_*(_*(_*_)))*(g (corners 0))⁻¹
  have h0 : lattice.source (side 0) = corners 0 := rfl
  have h1 : lattice.source (side 1) = corners 1 := rfl
  have h2 : lattice.source (side 2) = corners 3 := rfl
  have h3 : lattice.source (side 3) = corners 0 := rfl
  simp only [h0,h1,h2,h3,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]

theorem physically_shrinking (v : Vertex) : Tendsto (fun n => physical n v) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => (2:ℝ)⁻¹^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply tendsto_pi_nhds.mpr; intro k
  simpa [physical,div_eq_mul_inv,inv_pow] using lim.const_mul ((v k : ℤ):ℝ)

theorem separate : Disjoint (Set.range (fun q : Edge×Fin 2 => child q.1 q.2)) (Set.range side) := by
  rw [Set.disjoint_left]; rintro _ ⟨⟨⟨i,v⟩,b⟩,rfl⟩ ⟨k,e⟩
  have axis := congrArg Prod.fst e
  have transverse := congrArg (fun ed : Edge => ed.2 (2:Fin 3)) e
  fin_cases k <;> simp [side,corners,child] at axis transverse <;> subst i <;> norm_num at transverse <;> omega

theorem face_fresh : IndepFun coarse face (edgeLaw Edge) := by
  let S := Set.range (fun q : Edge×Fin 2 => child q.1 q.2)
  let T := Set.range side
  let co (u : S → SU2) (e : Edge) := u ⟨child e 0,⟨(e,0),rfl⟩⟩ * u ⟨child e 1,⟨(e,1),rfl⟩⟩
  let sq (v : T → SU2) := ordered 4 fun i => orient (reversed i) (v ⟨side i,⟨i,rfl⟩⟩)
  have hh := iIndepFun_infinitePi (P := fun _ : Edge => H) (X := fun _ (u:SU2) => u) (fun _ => measurable_id)
  have ind := hh.indepFun_set S T separate (fun i => measurable_pi_apply i)
  have mco : Measurable co := measurable_pi_iff.mpr fun e => (measurable_pi_apply _).mul (measurable_pi_apply _)
  have msq : Measurable sq := by
    refine (Infinite.ordered_Haar 3).measurable.comp (measurable_pi_iff.mpr ?_)
    intro i; cases h : reversed i <;> simp [orient] <;> fun_prop
  exact ind.comp mco msq

#print axioms face_law
#print axioms face_gauge
#print axioms physically_shrinking
#print axioms face_fresh
end LQG.Kinematics.Graph.Cubic
