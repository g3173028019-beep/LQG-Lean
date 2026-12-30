import LQG.Canonical.HLLActualCutScalarBounds
import LQG.Canonical.HLLActualAngularCommutator
import LQG.Canonical.HLLActualCubicGrowth

/-! The original bounded angular commutator is now compressed between
the true rectangular input/output Haar cuts, with all output channels
retained. Combine with the actual six-term AL grasp on these Hilbert
spaces and the normal spectral integral. -/
namespace LQG.Canonical.HLLActualCutHolonomyDelta
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume LQG.Geometry.PauliGrasp LQG.Geometry.ALFinite
open HLLActualSourceAngular HLLActualAngularCommutator HLLActualHaarHolonomyWord
open HLLActualHaarHolonomyNorm HLLActualGaussSpinCore HLLActualHolonomyBandGrowth
open HLLActualRawMagneticAlgebra HLLActualFullCutMaps HLLActualCutScalarBounds
open HLLActualSpinCutProjection HLLClosedGraphCutLimit HLLActualCubicGrowth HLLGaplessVolumeCommutator
open HLLActualALVolumeWord
open ContinuousLinearMap
open scoped InnerProductSpace Matrix
noncomputable section
variable {E : Type} [Fintype E] [LinearOrder E]

-- Reuse the just-proved actual normalized raw column, not an assumed
-- identification of the physical derivative with the AL matrices.
theorem fluxMap_eq_mMap (e : E) (axis : Axis) :
    fluxMap e axis=mMap (fun n=>geomLegs n e axis) := by
  apply mMap_ext
  intro n t a
  change fluxMap e axis (rawCore n t a)=_
  rw [fluxMap_raw]
  change _=mMap (fun n=>geomLegs n e axis) (rawCore' n t a)
  rw [mMap_raw]
  rfl
def entryCut (J : ℕ) (f : E) (i j : Fin 2) : Cut E J→L[ℂ] Cut E (J+1) :=
  cutLift J (J+1) (entryWord f i j).forward (fun x hx=>(entry_cut f i j J x hx).1)

theorem entryCut_norm (J : ℕ) (f : E) (i j : Fin 2) : ‖entryCut J f i j‖≤1 := by
  refine opNorm_le_bound (f:=entryCut J f i j) zero_le_one ?_
  intro x
  change ‖((entryWord f i j).forward (cutInclusion (basis E) rawCap J x)).val‖≤1*‖x.val‖
  have he := entry_norm f i j (cutInclusion (basis E) rawCap J x)
  change ‖((entryWord f i j).forward (cutInclusion (basis E) rawCap J x)).val‖≤‖x.val‖ at he
  simpa only [one_mul] using he

theorem cutInclusion_entryCut (J : ℕ) (f : E) (i j : Fin 2) (x : Cut E J) :
    cutInclusion (basis E) rawCap (J+1) (entryCut J f i j x)=
      (entryWord f i j).forward (cutInclusion (basis E) rawCap J x) :=
  Subtype.ext rfl

theorem rectangular_flux_delta (J : ℕ) (e f : E) (axis : Axis) (i j : Fin 2) :
    ‖delta (entryCut J f i j) (fluxCut (J+1) e axis) (fluxCut J e axis)‖ ≤ insertionConstant axis := by
  refine opNorm_le_bound (f:=delta (entryCut J f i j) (fluxCut (J+1) e axis) (fluxCut J e axis))
    (by unfold insertionConstant;positivity) ?_
  intro x
  change ‖((mCut (J+1) (fun n=>geomLegs n e axis) (entryCut J f i j x):Cut E (J+1)):Space E)-
    ((entryCut J f i j (mCut J (fun n=>geomLegs n e axis) x):Cut E (J+1)):Space E)‖≤
    insertionConstant axis*‖x.val‖
  rw [mCut_apply,cutInclusion_entryCut]
  change ‖(mMap (fun n=>geomLegs n e axis) ((entryWord f i j).forward (cutInclusion (basis E) rawCap J x)):Space E)-
    ((entryWord f i j).forward (cutInclusion (basis E) rawCap J (mCut J (fun n=>geomLegs n e axis) x)):Space E)‖≤_
  rw [cutInclusion_mCut,←fluxMap_eq_mMap]
  exact actual_flux_comm_norm e f axis i j (cutInclusion (basis E) rawCap J x)

def cutGrasp (J : ℕ) (t : Triple E) : Cut E J→L[ℂ] Cut E J :=
  fluxCut J t.1 .x * fluxCut J t.2.1 .y * fluxCut J t.2.2 .z +
  fluxCut J t.1 .y * fluxCut J t.2.1 .z * fluxCut J t.2.2 .x +
  fluxCut J t.1 .z * fluxCut J t.2.1 .x * fluxCut J t.2.2 .y -
  fluxCut J t.1 .x * fluxCut J t.2.1 .z * fluxCut J t.2.2 .y -
  fluxCut J t.1 .z * fluxCut J t.2.1 .y * fluxCut J t.2.2 .x -
  fluxCut J t.1 .y * fluxCut J t.2.1 .x * fluxCut J t.2.2 .z

theorem qCut_expand (J : ℕ) (T : E→LQG.Geometry.FluxTetrahedron.V) :
    qCut J T=∑ t∈triples (ι:=E),((orientation T t:ℝ):ℂ) • cutGrasp J t := by
  simp only [qCut,actualQ,LQG.Geometry.ALFinite.raw,mCut_sum,mCut_smul,cutGrasp,fluxCut,grasp,mCut_mul,mCut_add,mCut_sub]

def dBound : ℝ := insertionConstant .x+insertionConstant .y+insertionConstant .z

theorem insertion_nonnegative (a : Axis) : 0 ≤ insertionConstant a := by
  unfold insertionConstant
  positivity

theorem dBound_nonneg : 0≤dBound := by
  unfold dBound
  exact add_nonneg (add_nonneg (insertion_nonnegative _) (insertion_nonnegative _)) (insertion_nonnegative _)

theorem rect_flux_bound (J : ℕ) (e f : E) (axis : Axis) (i j : Fin 2) :
    ‖delta (entryCut J f i j) (fluxCut (J+1) e axis) (fluxCut J e axis)‖ ≤ dBound := by
  refine (rectangular_flux_delta J e f axis i j).trans ?_
  unfold dBound
  cases axis <;> linarith [insertion_nonnegative .x,insertion_nonnegative .y,insertion_nonnegative .z]

theorem cutGrasp_delta (J : ℕ) (t : Triple E) (f : E) (i j : Fin 2) :
    ‖delta (entryCut J f i j) (cutGrasp (J+1) t) (cutGrasp J t)‖≤18*((J:ℝ)+2)^2*dBound := by
  let l := (J:ℝ)+2
  have hn (e : E) (a : Axis) : ‖fluxCut (J+1) e a‖≤l := by simpa only [l,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using cut_flux_norm (J+1) e a
  have hm (e : E) (a : Axis) : ‖fluxCut J e a‖≤l :=
    (cut_flux_norm J e a).trans (by dsimp [l];linarith)
  have hp (a b c : Axis) :
      ‖delta (entryCut J f i j) (fluxCut (J+1) t.1 a * fluxCut (J+1) t.2.1 b * fluxCut (J+1) t.2.2 c)
        (fluxCut J t.1 a * fluxCut J t.2.1 b * fluxCut J t.2.2 c)‖≤3*l^2*dBound :=
    delta_mul3 _ _ _ _ _ _ _ l dBound (by dsimp [l];positivity) dBound_nonneg (hn _ _) (hn _ _) (hm _ _) (hm _ _)
      (rect_flux_bound J _ f _ i j) (rect_flux_bound J _ f _ i j) (rect_flux_bound J _ f _ i j)
  unfold cutGrasp
  rw [delta_sub,delta_sub,delta_sub,delta_add,delta_add]
  change _≤18*l^2*dBound
  rw [show (18:ℝ)*l^2*dBound=(3*l^2*dBound+3*l^2*dBound+3*l^2*dBound)+3*l^2*dBound+3*l^2*dBound+3*l^2*dBound by ring]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hp .y .x .z))
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hp .z .y .x))
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hp .x .z .y))
  refine (norm_add_le _ _).trans (add_le_add ?_ (hp .z .x .y))
  exact (norm_add_le _ _).trans (add_le_add (hp .x .y .z) (hp .y .z .x))

theorem rectangular_qCut_delta (J : ℕ) (T : E→LQG.Geometry.FluxTetrahedron.V) (f : E) (i j : Fin 2) :
    ‖delta (entryCut J f i j) (qCut (J+1) T) (qCut J T)‖ ≤
      (triples (ι:=E)).card*(18*((J:ℝ)+2)^2*dBound) := by
  rw [qCut_expand,qCut_expand,delta_sum]
  calc
    _≤∑ t∈triples (ι:=E),‖delta (entryCut J f i j) (((orientation T t:ℝ):ℂ) • cutGrasp (J+1) t)
        (((orientation T t:ℝ):ℂ) • cutGrasp J t)‖ := norm_sum_le _ _
    _≤∑ _t∈triples (ι:=E),18*((J:ℝ)+2)^2*dBound := by
      apply Finset.sum_le_sum
      intro t _
      rw [delta_smul,norm_smul]
      exact (mul_le_mul (orientation_bound T t) (cutGrasp_delta J t f i j)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _=_ := by simp

/-- Universal finite-dimensional spectral theorem: the nonnegative
quartic root of the squared Hermitian matrix has the scalar spectral
integral representation. Its use does NOT assume the rectangular
volume commutator estimate, whose proof is above. -/
def FiniteRootIntegral (κ c : ℝ) : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [FiniteDimensional ℂ K] (Q V : K→L[ℂ] K),
    (∀ x y,inner ℂ (Q x) y=inner ℂ x (Q y)) →
    (∀ x,0≤(inner ℂ x (V x)).re) →
    (V*V)*(V*V)=((HLLActualVolumeScale.scale κ)^2:ℝ) • (Q*Q) →
    Nonempty (IntegralRepresentation Q V c)

theorem actual_full_cut_volume_linear (κ c : ℝ) (hκ : 0≤κ) (hc : 0≤c)
    (spectral : FiniteRootIntegral κ c) (J : ℕ) (T : E→LQG.Geometry.FluxTetrahedron.V)
    (f : E) (i j : Fin 2) :
    ‖delta (entryCut J f i j) (vCut (J+1) κ T) (vCut J κ T)‖ ≤
      (6*c*Real.sqrt ((triples (ι:=E)).card*18*dBound))*((J:ℝ)+2) := by
  obtain ⟨a⟩ := spectral (Cut E (J+1)) _ _ (qCut_symmetric (J+1) T)
    (vCut_positive (J+1) κ T) (vCut_fourth (J+1) κ hκ T)
  obtain ⟨b⟩ := spectral (Cut E J) _ _ (qCut_symmetric J T)
    (vCut_positive J κ T) (vCut_fourth J κ hκ T)
  have hg := gapless _ _ _ _ (entryCut J f i j) c hc a b
  change ‖delta (entryCut J f i j) (vCut (J+1) κ T) (vCut J κ T)‖≤
    6*c*Real.sqrt (‖entryCut J f i j‖*‖delta (entryCut J f i j) (qCut (J+1) T) (qCut J T)‖) at hg
  calc
    _≤_ := hg
    _≤6*c*Real.sqrt (1*((triples (ι:=E)).card*(18*((J:ℝ)+2)^2*dBound))) := by
      gcongr
      · exact entryCut_norm J f i j
      · exact rectangular_qCut_delta J T f i j
    _=_ := by
      rw [show (1:ℝ)*((triples (ι:=E)).card*(18*((J:ℝ)+2)^2*dBound))=
        ((triples (ι:=E)).card*18*dBound)*((J:ℝ)+2)^2 by ring,
        Real.sqrt_mul (mul_nonneg (by positivity) dBound_nonneg),Real.sqrt_sq (by positivity)]
      ring

#print axioms rectangular_flux_delta
#print axioms rectangular_qCut_delta
#print axioms actual_full_cut_volume_linear
end
end LQG.Canonical.HLLActualCutHolonomyDelta
