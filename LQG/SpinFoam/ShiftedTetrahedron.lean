import LQG.SpinFoam.BoostClosure

/-! Explicit four positive quantum spins 3,2,2,2 at one node. Its area
vectors close exactly but the four *unit* normals do not. Thus a stationary
boost of the original EPRL face labels becomes nonstationary at the same
finite-spin local data for ρ=γ(j+1). The other four nodes are not asserted
critical, and this is not a new global saddle or a failure of the Regge limit. -/
namespace LQG.SpinFoam.ShiftedExample
open Complex Finset
open scoped BigOperators ComplexConjugate
noncomputable section

def ray : Tet→Spinor
  | 0 | 1 => (1,0)
  | 2 => (1/2,(Real.sqrt 3:ℂ)/2)
  | 3 => (1/2,-(Real.sqrt 3:ℂ)/4+3*I/4)
  | 4 => (1/2,-(Real.sqrt 3:ℂ)/4-3*I/4)

theorem ray_unit (i : Tet) : sizeSq (ray i)=1 := by
  fin_cases i <;> norm_num [ray,sizeSq,normSq_apply,mul_re,mul_im,div_eq_mul_inv] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

def dualRay (z : Spinor) : Spinor := (conj z.2,-conj z.1)
theorem dual_antipode (z : Spinor) : antipode (dualRay z)=z := by simp [dualRay,antipode]
theorem dual_size (z : Spinor) : sizeSq (dualRay z)=sizeSq z := by simp [dualRay,sizeSq,add_comm]

def label (e : Face) : ℕ := if e.val.1=0 ∧ e.val.2=1 then 6 else 4

def data : VertexDatum where
  frame := fun _ => 1
  z := fun e => ray e.val.2
  nonzero := fun e h => by have H := ray_unit e.val.2; rw [h] at H; simp [sizeSq] at H
  front := fun e => ray e.val.2
  back := fun e => dualRay (ray e.val.2)
  unitFront := fun e => ray_unit e.val.2
  unitBack := fun e => (dual_size _).trans (ray_unit _)
  twoSpin := label

theorem data_positive (e : Face) : data.twoSpin e≠0 := by simp [data,label];split <;> decide

theorem data_max : rate data=1 := by
  apply (rate_eq_one _).mpr
  intro e _
  constructor
  · exact ⟨1, by simp [data,scale,transport]⟩
  · exact ⟨1, by simp [data,scale,transport,dual_antipode]⟩

def e01 : Face := ⟨(0,1),by decide⟩
def e02 : Face := ⟨(0,2),by decide⟩
def e03 : Face := ⟨(0,3),by decide⟩
def e04 : Face := ⟨(0,4),by decide⟩

theorem zero_node_sum (f : Face→ℝ) (h : ∀ e,e.val.1≠0→f e=0) :
    ∑ e,f e=f e01+f e02+f e03+f e04 := by
  let U : Finset Face := {e01,e02,e03,e04}
  have eq : univ.filter (fun e : Face => e.val.1=0)=U := by decide
  rw [←Finset.sum_subset (s₁:=U) (Finset.subset_univ _) (by
    intro e _ he;apply h; rw [←eq] at he; simpa using he)]
  simp [U,e01,e02,e03,e04]
  ring

theorem missing_sink (e : Face) : e.val.2 ≠ 0 := by
  intro hz
  have hh := e.property
  rw [hz] at hh
  exact (not_lt_of_ge (Fin.zero_le _)) hh

theorem closure_three : ∀ k,nodeClosure data 0 k=0 := by
  intro k
  unfold nodeClosure
  rw [zero_node_sum _ (fun e h => by simp [nodeComponent,h,missing_sink])]
  fin_cases k <;> norm_num [nodeComponent,data,label,e01,e02,e03,e04,ray,boundaryAxis,
    axisSpin,act,LightlikePort.pauli,herm,mul_re,mul_im,div_eq_mul_inv] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem unit_normals_fail : (∑ e,nodeComponent data 0 2 e)= -1/2 := by
  rw [zero_node_sum _ (fun e h => by simp [nodeComponent,h,missing_sink])]
  norm_num [nodeComponent,data,e01,e02,e03,e04,ray,boundaryAxis,axisSpin,act,LightlikePort.pauli,
    herm,mul_re,mul_im,div_eq_mul_inv]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem shifted_boost_witness (γ : ℝ) (hg : γ≠0) :
    (∀ k,deriv (fun t => labelledVertex (shiftLabel γ 0 data) (boostFrameAt data 0 k t)) 0=0) ∧
    deriv (fun t => labelledVertex (shiftLabel γ 1 data) (boostFrameAt data 0 2 t)) 0≠0 := by
  constructor
  · exact redundant_original_boost γ data 0 data_max data_positive
      ((stationary_rotations_iff_closure γ data 0 data_max).mpr closure_three)
  · rw [(boost_vertex_first _ data 0 2 data_max data_positive).deriv,
      boost_shift_decomposition,closure_three,unit_normals_fail]
    have hn : labelledVertex (shiftLabel γ 1 data) data≠0 := by
      intro h; have hh := labelled_vertex_modulus (shiftLabel γ 1 data) data
      simp [h,data_max] at hh
    push_cast
    exact mul_ne_zero hn (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (by simp [hg]))

#print axioms closure_three
#print axioms shifted_boost_witness
end
end LQG.SpinFoam.ShiftedExample
