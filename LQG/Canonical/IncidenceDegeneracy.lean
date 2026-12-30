import LQG.Canonical.VariableIncidenceSpectrum
/-! Transparent degeneracy criterion: the sums of inverse cell counts
in the three complementary-pair classes must agree. This is weaker than
all six counts being equal. Changing just one symmetric wedge generally
splits the doublet. -/
namespace LQG.Canonical.WedgeDynamics
noncomputable section
open Matrix Finset
def classA (f:Counts):ℝ:=f 0 1+f 1 0+f 2 3+f 3 2
def classB (f:Counts):ℝ:=f 0 2+f 2 0+f 1 3+f 3 1
def classC (f:Counts):ℝ:=f 0 3+f 3 0+f 1 2+f 2 1
def reciprocal (c:Counts):Counts:=fun i j=>(c i j)⁻¹
def slope:ℝ:=Real.pi*(1-Real.sqrt 3)/2
def angleOffset:ℝ:=(Real.arccos (1/3)-Real.pi)/4
theorem contrast_parts (c:ℝ):contrast c=slope*c⁻¹+angleOffset:=by
  unfold contrast slope angleOffset antisym symmVal;ring
theorem erase_compl (f:Counts) (i:Fin 4):∑j∈univ.erase i,f i j=(∑j,f i j)-f i i:=
  eq_sub_of_add_eq (Finset.sum_erase_add (univ:Finset (Fin 4)) (f i) (mem_univ i))
theorem contrast_sums (c:Counts):
    ra c=slope*(classA (reciprocal c)-classC (reciprocal c)) ∧
    rb c=slope*(classB (reciprocal c)-classC (reciprocal c)):=by
  constructor <;> simp only [ra,rb,orderedSum,erase_compl,Fin.sum_univ_four,contrast_parts]
  all_goals simp [rowA,rowB,classA,classB,classC,reciprocal,Fin.sum_univ_four] <;> ring
theorem slope_nonzero:slope≠0:=by
  have h:1<Real.sqrt 3:=by nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤3),Real.sqrt_nonneg 3]
  unfold slope;exact div_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr h.ne)) (by norm_num)
theorem doublet_criterion (c:Counts):
    centre c-Real.sqrt (disc (ra c) (rb c))=centre c+Real.sqrt (disc (ra c) (rb c)) ↔
    classA (reciprocal c)=classC (reciprocal c) ∧ classB (reciprocal c)=classC (reciprocal c):=by
  have d:=disc_norm (ra c) (rb c)
  have h:centre c-Real.sqrt (disc (ra c) (rb c))=centre c+Real.sqrt (disc (ra c) (rb c)) ↔
      disc (ra c) (rb c)=0:=by
    constructor
    · intro e;have hz:Real.sqrt (disc (ra c) (rb c))=0:=by linarith
      exact (Real.sqrt_eq_zero d.1).mp hz
    · intro e;rw [e];simp
  rw [h,d.2,(contrast_sums c).1,(contrast_sums c).2]
  simp only [mul_eq_zero,slope_nonzero,false_or,sub_eq_zero]
/-- All cells have incidence 3 except the distinguished unordered wedge,
whose two orientations both have incidence 4. -/
def markedCounts (i j:Fin 4):ℝ:=if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then 4 else 3
theorem marked_split:
    centre markedCounts-Real.sqrt (disc (ra markedCounts) (rb markedCounts))≠
      centre markedCounts+Real.sqrt (disc (ra markedCounts) (rb markedCounts)):=by
  rw [ne_eq,doublet_criterion]
  norm_num [classA,classB,classC,markedCounts,reciprocal]
#print axioms contrast_sums
#print axioms doublet_criterion
#print axioms marked_split
end
end LQG.Canonical.WedgeDynamics
