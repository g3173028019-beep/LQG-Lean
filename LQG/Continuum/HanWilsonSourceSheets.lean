import LQG.Continuum.HanClosedElectricSheets
/-! Exact Wilson-source version of electric center Gauss law: occupied
plaquettes have a mod-two boundary equal to the doubly-spin-charged path.
Reversed edges get the same Z₂ sign but the actual nonabelian transports
are inverted in their true order. No assumption that a parity-admissible
intertwiner or a nonzero gravitational amplitude must exist. -/
noncomputable section
open Matrix Finset MeasureTheory
namespace LQG.Continuum.HanPolar
open CubeStar LQG.Kinematics.Graph
variable {V:Type*}[Fintype V][AddCommGroup V]
abbrev SourceEdge (V:Type*):=(V×Axis)×Bool
def edgeRead (e:SourceEdge V)(U:Links V):SU2:=if e.2 then (U e.1)⁻¹ else U e.1
def sourceHol (P:List (SourceEdge V))(U:Links V):SU2:=(P.map (fun e=>edgeRead e U)).prod
def crossings (P:List (SourceEdge V))(q:V×Axis→Bool):ℕ:=(P.map (fun e=>bitN (q e.1))).sum
def sourceChar (P:List (SourceEdge V))(n:ℕ)(U:Links V):ℂ:=(Spin.D n (sourceHol P U)).trace/((n:ℂ)+1)
theorem source_charge (P:List (SourceEdge V))(j:ℕ)(q:V×Axis→Bool)(U:Links V):
 Spin.D j (sourceHol P (tagged q U))=(-1:ℂ)^(j*crossings P q) • Spin.D j (sourceHol P U):=by
  induction P with
  | nil=>simp [sourceHol,crossings]
  | cons e xs ih=>
    have c:Spin.D j (edgeRead e (tagged q U))=(-1:ℂ)^(j*bitN (q e.1)) •Spin.D j (edgeRead e U):=by
      rcases e with ⟨b,s⟩;cases s
      · simpa only [edgeRead,tagged,Bool.false_eq_true,↓reduceIte,power_parity] using tag_fwd j (q b) (U b)
      · simpa only [edgeRead,tagged,↓reduceIte,power_parity] using tag_bwd j (q b) (U b)
    change Spin.D j (edgeRead e (tagged q U)*sourceHol xs (tagged q U))=(-1:ℂ)^(j*(bitN (q e.1)+crossings xs q)) • Spin.D j (edgeRead e U*sourceHol xs U)
    rw [Spin.Dmul,Spin.Dmul,c,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    congr 1;rw [Nat.mul_add,pow_add,mul_comm]
theorem source_phase (P:List (SourceEdge V))(j:ℕ)(q:V×Axis→Bool)(U:Links V):
 sourceChar P j (tagged q U)=(-1:ℂ)^(j*crossings P q)*sourceChar P j U:=by
  unfold sourceChar;rw [source_charge,trace_smul,smul_eq_mul,mul_div_assoc]
theorem source_cont (P:List (SourceEdge V))(j:ℕ):Continuous (sourceChar P j):=by
  have e(u:SourceEdge V):Continuous (edgeRead u):=by unfold edgeRead;split <;> first|exact (continuous_apply _).inv|exact continuous_apply _
  exact ((Spin.Dc j).comp (continuous_list_prod P fun u _=>e u)).matrix_trace.div_const _
theorem source_bound (P:List (SourceEdge V))(j:ℕ)(U:Links V):‖sourceChar P j U‖≤1:=
 BoostJet.normalized_trace_le _ (BoostJet.unitary_contract _ (Spin.Dstar j _))
theorem source_odd (δ:Axis→V)(g l:ℝ){A:ℕ}(N:Occupied V A)(X:Fld V)(P:List (SourceEdge V))(j:ℕ)(q:V×Axis→Bool)
 (h:Odd (j*crossings P q+fullFlow δ q N)):
 (∫U,sourceChar P j U*monoLattice δ g l N X U ∂linkRotations V)=0:=by
  let f(U:Links V):=sourceChar P j U*monoLattice δ g l N X U
  let T:Links V≃ᵐLinks V:=MeasurableEquiv.mulLeft (fun e=>centerTag (q e))
  have H:MeasurePreserving T (linkRotations V) (linkRotations V):=link_left _
  have shift(U:Links V):f (T U)= -f U:=by
    change sourceChar P j (tagged q U)*monoLattice δ g l N X (tagged q U)= - (sourceChar P j U*monoLattice δ g l N X U)
    rw [source_phase,charged_lattice,mul_mul_mul_comm,←pow_add,h.neg_one_pow,neg_one_mul]
  have Z:(∫U,f U ∂linkRotations V)= -(∫U,f U ∂linkRotations V):=by
    rw [←integral_neg];exact (H.integral_comp' f).symm.trans (integral_congr_ae (Filter.Eventually.of_forall shift))
  change (∫U,f U ∂linkRotations V)=0;linear_combination Z/2
def sourceAdmits [DecidableEq V](δ:Axis→V){A:ℕ}(P:List (SourceEdge V))(j:ℕ)(N:Occupied V A):Prop:=
 ∀e:V×Axis,Even (j*crossings P (singleEdge e)+fullFlow δ (singleEdge e) N)
def surfaceStates [DecidableEq V](δ:Axis→V)(A:ℕ)(P:List (SourceEdge V))(j:ℕ):Finset (Occupied V A):=by
  classical
  exact (assignments V A).filter (sourceAdmits δ P j)
theorem source_projection [DecidableEq V](δ:Axis→V)(A:ℕ)(l g:ℝ)(Y:BField V)(P:List (SourceEdge V))(j:ℕ):
 (∫U,sourceChar P j U*model δ A l g (Y,U) ∂linkRotations V)=
 ∑N∈surfaceStates δ A P j,∫U,sourceChar P j U*monoLattice δ g l N (fieldOf Y) U ∂linkRotations V:=by
  classical
  simp_rw [←original_global,lattice_sum,Finset.mul_sum]
  rw [integral_finsetSum _ (fun N _=>(mono_integrable δ g l N (fieldOf Y)).bdd_mul
    (source_cont P j).aestronglyMeasurable (Filter.Eventually.of_forall fun U=>source_bound P j U)),
    surfaceStates,Finset.sum_filter]
  apply sum_congr rfl;intro N _
  by_cases h:sourceAdmits δ P j N
  · simp [h]
  · simp only [if_neg h];unfold sourceAdmits at h;push_neg at h
    obtain ⟨e,he⟩:=h;exact source_odd δ g l N (fieldOf Y) P j (singleEdge e) he
#print axioms source_charge
#print axioms source_projection
end LQG.Continuum.HanPolar
