import LQG.SpinFoam.RepairActualCompactBoostNeighbor
import LQG.SpinFoam.HilbertFace

/-! Original generator has a finite expansion in precisely the adjacent
actual compact charge columns. This is the finite K core needed for the
second derivative of the original boost in the Green trace. -/
noncomputable section
namespace LQG.SpinFoam.CompactBoostDerivative
open Complex Matrix Finset MeasureTheory Filter
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam.CompactCarrier LQG.SpinFoam.CompactChartMeasure
open LQG.SpinFoam LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort
open scoped Matrix ComplexConjugate InnerProductSpace Topology
set_option maxHeartbeats 250000

theorem compactVelocity_mem_charge (n:ℕ)(p:ℝ)(s:Selected (n:ℤ)):
    compactVelocity n p s∈chargeSpace (n:ℤ):=by
  apply (chargeSpace_closed (n:ℤ)).mem_of_tendsto
    (actual_compact_unitary_derivative n p s).tendsto_slope_zero
  apply Eventually.of_forall
  intro t
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  exact (chargeSpace (n:ℤ)).smul_mem _ ((chargeSpace (n:ℤ)).sub_mem
    (actual_plane_charge n p _) (actual_plane_charge n p _))

def adjacentLabels (n:ℕ)(s:Selected (n:ℤ)):Finset Label :=
  (((Finset.range (s.val.tgt.val+2)).biUnion fun k=>
     (Finset.univ :Finset (I (n+2*k))).image (typeColumn n k))).filter
        (fun r=>s.val.twiceJ≤r.twiceJ+2)

lemma adjacentLabels_charge (n:ℕ)(s:Selected (n:ℤ))(r:Label)(hr:r∈adjacentLabels n s):
    charge r=(n:ℤ):=by
  obtain ⟨k,_,hk⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp hr).1
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hk
  exact typeColumn_charge n k i

lemma adjacentLabels_contains (n:ℕ)(s r:Selected (n:ℤ))
    (h1:r.val.twiceJ≤s.val.twiceJ+2)(h2:s.val.twiceJ≤r.val.twiceJ+2):
    r.val∈adjacentLabels n s:=by
  have hs:=actual_type_index n s
  have hr:=actual_type_index n r
  have hk:r.val.tgt.val<s.val.tgt.val+2:=by omega
  obtain ⟨i,hi⟩:=fixed_type_column_complete n r.val.tgt.val r.val hr r.property
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨r.val.tgt.val,Finset.mem_range.mpr hk,?_⟩,h2⟩
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.symm⟩

theorem actual_velocity_outside (n:ℕ)(p:ℝ)(s:Selected (n:ℤ))(r:Label)
    (hr:r∉adjacentLabels n s):⟪CompactCarrier.state r,compactVelocity n p s⟫_ℂ=0:=by
  by_cases hc:charge r=(n:ℤ)
  · let rr:Selected (n:ℤ):=⟨r,hc⟩
    apply actual_compact_pair_neighbor n p rr s
    by_contra nh
    push_neg at nh
    exact hr (adjacentLabels_contains n s rr nh.1 nh.2)
  · exact wrong_charge_coeff n r _ (compactVelocity_mem_charge n p s) hc

/-- Actual finite expansion, not an arbitrary truncated matrix. -/
theorem actual_compact_velocity_expansion (n:ℕ)(p:ℝ)(s:Selected (n:ℤ)):
    compactVelocity n p s=∑r∈adjacentLabels n s,
      ⟪CompactCarrier.state r,compactVelocity n p s⟫_ℂ • CompactCarrier.state r:=by
  have h:HasSum (fun r=>⟪CompactCarrier.state r,compactVelocity n p s⟫_ℂ •
      CompactCarrier.state r) (compactVelocity n p s):=by
    simpa only [pwBasis.repr_apply_apply,pwBasis_apply] using pwBasis.hasSum_repr (compactVelocity n p s)
  calc
    _=∑' r,⟪CompactCarrier.state r,compactVelocity n p s⟫_ℂ • CompactCarrier.state r:=h.tsum_eq.symm
    _=_:=tsum_eq_sum (s:=adjacentLabels n s) (fun r hr=>by rw [actual_velocity_outside n p s r hr,zero_smul])

#print axioms compactVelocity_mem_charge
#print axioms actual_compact_velocity_expansion
end LQG.SpinFoam.CompactBoostDerivative
