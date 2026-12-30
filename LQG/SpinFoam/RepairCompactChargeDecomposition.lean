import LQG.SpinFoam.RepairCompactCarrierColumns

/-! Exact fixed-charge compact Hilbert carrier. Peter–Weyl completeness
and the genuine right-translation eigenweights give the complete
higher K column decomposition (all n+2k, one column at each type),
not an assumed spectral decomposition. -/
noncomputable section
namespace LQG.SpinFoam.CompactCarrier
open MeasureTheory Matrix Complex
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open scoped Matrix InnerProductSpace

def chargeSpace (n:ℤ) : Submodule ℂ Hilbert where
  carrier := {x|∀ θ:ℝ,rightT θ x=phase n θ • x}
  zero_mem' θ := by rw [map_zero,smul_zero]
  add_mem' hx hy θ := by rw [map_add,hx θ,hy θ,smul_add]
  smul_mem' c x hx θ := by rw [map_smul,hx θ,smul_comm]

theorem chargeSpace_closed (n:ℤ) : IsClosed (chargeSpace n:Set Hilbert) := by
  change IsClosed {x|∀ θ:ℝ,rightT θ x=phase n θ • x}
  have he : {x:Hilbert|∀ θ:ℝ,rightT θ x=phase n θ • x} =
      ⋂ θ:ℝ,{x:Hilbert|rightT θ x=phase n θ • x} := by ext x; simp
  rw [he]
  apply isClosed_iInter
  intro θ
  apply isClosed_eq (rightT θ).continuous
  change Continuous (fun x:Hilbert=>phase n θ • x)
  fun_prop

instance chargeComplete (n:ℤ) : CompleteSpace (chargeSpace n) := (chargeSpace_closed n).completeSpace_coe

/-- The actual Fourier coefficient in any wrong magnetic column
vanishes on a true right-equivariant L² class. -/
theorem wrong_charge_coeff (n:ℤ) (s:Label) (x:Hilbert) (hx:x∈chargeSpace n)
    (hs:charge s≠n) : inner ℂ (state s) x=0 := by
  by_contra hn
  apply hs
  apply charge_phase_injective
  intro θ
  have hxθ : rightT θ x=phase n θ•x := hx θ
  have hh := (rightT θ).inner_map_map (state s) x
  rw [actual_right_state,hxθ,inner_smul_left,inner_smul_right] at hh
  have hp : star (phase (charge s) θ)*phase n θ=1 := by
    apply mul_right_cancel₀ hn
    calc
      _=inner ℂ (state s) x := by
        rw [mul_assoc]
        exact hh
      _=_ := (one_mul _).symm
  have hne : star (phase (charge s) θ)≠0 := by
    unfold phase
    exact star_ne_zero.mpr (Complex.exp_ne_zero _)
  exact mul_left_cancel₀ hne ((phase_unit (charge s) θ).trans hp.symm)

abbrev Selected (n:ℤ) := {s:Label // charge s=n}
def selectedState (n:ℤ) (s:Selected n) : Hilbert := state s.val

theorem selected_orthonormal (n:ℤ) : Orthonormal ℂ (selectedState n) :=
  state_orthonormal.comp Subtype.val Subtype.val_injective

/-- All charge-n L² carrier vectors, and only those vectors, are norm
limits of the actual selected magnetic columns. -/
theorem exact_charge_decomposition (n:ℤ) :
    (Submodule.span ℂ (Set.range (selectedState n))).topologicalClosure=chargeSpace n := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _ (chargeSpace_closed n)
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩ θ
    change rightT θ (state s.val)=phase n θ•state s.val
    rw [actual_right_state,s.property]
  · intro x hx
    let K:=Submodule.span ℂ (Set.range (selectedState n))
    refine mem_closure_of_tendsto (pwBasis.hasSum_repr x) (Filter.Eventually.of_forall ?_)
    intro A
    change (∑ s∈A,pwBasis.repr x s • pwBasis s)∈K
    apply K.sum_mem
    intro s _
    by_cases hs:charge s=n
    · exact K.smul_mem _ (Submodule.subset_span ⟨⟨s,hs⟩,(pwBasis_apply s).symm⟩)
    · rw [pwBasis.repr_apply_apply,pwBasis_apply,wrong_charge_coeff n s x hx hs,zero_smul]
      exact K.zero_mem

/-- The actual nonnegative principal charge n has precisely the
columns of spin n/2+k. Each type is present and its chosen magnetic
column is unique. -/
def typeColumn (n k:ℕ) (i:I (n+2*k)) : Label :=
  ⟨n+2*k,i,⟨k,by omega⟩⟩
theorem typeColumn_charge (n k:ℕ) (i:I (n+2*k)) : charge (typeColumn n k i)=(n:ℤ) := by
  simp [charge,typeColumn]

theorem actual_type_index (n:ℕ) (s:Selected (n:ℤ)) :
    s.val.twiceJ=n+2*s.val.tgt.val := by
  have h:=s.property
  unfold charge at h
  omega

theorem actual_unique_column (l:ℕ) (i j k r:I l)
    (h:charge ⟨l,i,j⟩=charge ⟨l,k,r⟩) : j=r := by
  apply Fin.ext
  change (l:ℤ)-2*(j.val:ℤ)=(l:ℤ)-2*(r.val:ℤ) at h
  omega

/-- The finite dimensional type carries exactly its full (l+1) row
basis, rather than l+1 copies of the type. -/
theorem fixed_type_column_complete (n k:ℕ) (s:Label) (hs:s.twiceJ=n+2*k)
    (hc:charge s=(n:ℤ)) :
    ∃ i:I (n+2*k),s=typeColumn n k i := by
  obtain ⟨l,i,j⟩:=s
  change l=n+2*k at hs
  subst l
  refine ⟨i,?_⟩
  congr 1
  apply Fin.ext
  change (n:ℤ)+2*(k:ℤ)-2*(j.val:ℤ)=(n:ℤ) at hc
  change j.val=k
  omega

#print axioms wrong_charge_coeff
#print axioms exact_charge_decomposition
#print axioms fixed_type_column_complete
end LQG.SpinFoam.CompactCarrier
