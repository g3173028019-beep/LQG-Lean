import LQG.SpinFoam.BenchmarkAction

/-! Test of the alternative principal label at the *same* exact geometric
saddles. The base tetrahedron still closes unweighted; every side tetrahedron
has a nonzero unweighted imbalance of magnitude 3/2. This distinguishes the
full finite-label action from its homogeneous large-spin part. -/
namespace LQG.SpinFoam.Benchmark
open Finset Complex
open scoped BigOperators
noncomputable section

def baseIncident (a : Tet) (ha : a≠0) : Face := ⟨(0,a),Fin.pos_iff_ne_zero.mpr ha⟩

theorem side_imbalance (a : Tet) (ha : a≠0) (k : Fin 3) :
    ∑ e,nodeComponent data a k e= -(3/2:ℝ)*boundaryAxis k (data.back (baseIncident a ha)) := by
  let b := baseIncident a ha
  have hb : nodeComponent data a k b=boundaryAxis k (data.back b) := by simp [b,baseIncident,nodeComponent,ha.symm]
  have each (e : Face) : ((data.twoSpin e:ℝ)/2)*nodeComponent data a k e=
     2*nodeComponent data a k e + if e=b then 3*nodeComponent data a k e else 0 := by
    rw [data_j]
    by_cases h : e=b
    · subst e
      simp only [spinUnits,show baseClass b from rfl,if_true]
      ring
    · rw [if_neg h]
      by_cases hf : baseClass e
      · have h0 : e.val.1=0 := hf
        have ht : e.val.2≠a := by
          intro ht;apply h;apply Subtype.ext;apply Prod.ext <;> assumption
        simp [nodeComponent,h0,ha.symm,ht]
      · simp [spinUnits,hf]
  have z := balance a k
  unfold nodeClosure at z
  simp_rw [each] at z
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at z
  simp [hb] at z
  linarith

theorem imbalance_norm (a : Tet) (ha : a≠0) :
    (∑ e,nodeComponent data a 0 e)^2+(∑ e,nodeComponent data a 1 e)^2+(∑ e,nodeComponent data a 2 e)^2=9/4 := by
  simp_rw [side_imbalance a ha]
  have h := pauli_coordinate_norm (data.back (baseIncident a ha))
  rw [data.unitBack] at h
  linear_combination (9/4:ℝ)*h

theorem base_imbalance (k : Fin 3) : (∑ e,nodeComponent data 0 k e)=0 := by
  have h := balance 0 k
  unfold nodeClosure at h
  have hh (e:Face) : ((data.twoSpin e:ℝ)/2)*nodeComponent data 0 k e=5*nodeComponent data 0 k e := by
    rw [data_j];by_cases f : baseClass e
    · simp [spinUnits,f]
    · have hb : e.val.2≠0 := by intro hz;have hlt:=e.property;rw [hz] at hlt;exact Fin.not_lt_zero _ hlt
      have ha : e.val.1≠0 := f
      simp [nodeComponent,ha,hb]
  simp_rw [hh] at h
  rw [←Finset.mul_sum] at h
  linarith

theorem shifted_saddles_not_stationary (γ η : ℝ) (hγ : γ≠0) (hη : η≠0) (a : Tet) (ha : a≠0) :
   ∃ k,deriv (fun t => labelledVertex (shiftLabel γ η data) (boostFrameAt data a k t)) 0≠0 := by
  by_contra! hall
  have hn (e : Face) : data.twoSpin e≠0 := by
    change spins e≠0
    unfold spins;split <;> decide
  have hz := (boosts_stationary_iff _ data a data_maximal hn).mp hall
  have h0 (k : Fin 3) : (∑ e,nodeComponent data a k e)=0 := by
    have hk := hz k
    rw [boost_shift_decomposition,balance, mul_zero,zero_add] at hk
    exact (mul_eq_zero.mp hk).resolve_left (mul_ne_zero hγ hη)
  have hh := imbalance_norm a ha
  simp_rw [h0] at hh
  norm_num at hh

#print axioms imbalance_norm
#print axioms shifted_saddles_not_stationary
end
end LQG.SpinFoam.Benchmark
