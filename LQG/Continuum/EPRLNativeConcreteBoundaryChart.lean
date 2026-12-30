import LQG.Continuum.EPRLNativeFullChartBase
import LQG.Continuum.EPRLNativeFiveGramChart
import LQG.Continuum.EPRLNativeCommonCoherentLift
import LQG.Continuum.EPRLNativeTetraSeam

/-! Concrete original native boundary normal chart. All four faces of
one actual tetrahedron use one common five-Gram shape variable and
one reference rest-frame chart, with their literal native incidence. -/
namespace LQG.Continuum.EPRLNativeConcreteBoundaryChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeFullChart
open LQG.Continuum.EPRLNativeFiveGramChart
open LQG.Continuum.EPRLNativeFluxGramReadout
open LQG.Continuum.EPRLNativeCommonCoherentLift
open Filter Matrix
open scoped Topology BigOperators Matrix
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

/-- Exact inverse finite incidence of one face in the native four
opposite-vertex slots (same order as the actual six-rod proof). -/
def tetraSlot (a:Tet) (e:Face):Fin 4 :=
  Fin.ofNat 4 ((List.ofFn (tetFace a)).idxOf e)

theorem tetra_slot_inv (a:Tet) (i:Fin 4):
    tetraSlot a (tetFace a i)=i := by
  have H:∀ a:Tet,∀ i:Fin 4,tetraSlot a (tetFace a i)=i:=by decide +kernel
  exact H a i

theorem tetra_slot_front (e:Face):
    tetFace e.val.1 (tetraSlot e.val.1 e)=e := by
  have H:∀ e:Face,tetFace e.val.1 (tetraSlot e.val.1 e)=e:=by decide +kernel
  exact H e

theorem tetra_slot_back (e:Face):
    tetFace e.val.2 (tetraSlot e.val.2 e)=e := by
  have H:∀ e:Face,tetFace e.val.2 (tetraSlot e.val.2 e)=e:=by decide +kernel
  exact H e

theorem tetra_face_contains (a:Tet) (i:Fin 4):
    (tetFace a i).val.1=a ∨ (tetFace a i).val.2=a := by
  have H:∀ a:Tet,∀ i:Fin 4,(tetFace a i).val.1=a ∨ (tetFace a i).val.2=a:=by decide +kernel
  exact H a i

/-- The actual outward coherent reference is the original front or
back of the literal incident face, as in the original node closure. -/
def nativeTetraSpin (S:CriticalConfiguration) (a:Tet) (i:Fin 4):Spinor:=
  if (tetFace a i).val.1=a then S.D.front (tetFace a i) else S.D.back (tetFace a i)
def nativeTetraNormal (S:CriticalConfiguration) (a:Tet) (i:Fin 4) (k:Fin 3):ℝ:=
  boundaryAxis k (nativeTetraSpin S a i)

theorem native_tetra_spin_unit (S:CriticalConfiguration) (a:Tet) (i:Fin 4):
    sizeSq (nativeTetraSpin S a i)=1 := by
  unfold nativeTetraSpin
  split <;> first | exact S.D.unitFront _ | exact S.D.unitBack _

theorem native_tetra_normal_unit (S:CriticalConfiguration) (a:Tet) (i:Fin 4):
    d (nativeTetraNormal S a i) (nativeTetraNormal S a i)=1 := by
  have h:=pauli_coordinate_norm (nativeTetraSpin S a i)
  rw [native_tetra_spin_unit,one_pow] at h
  simpa [d,vec3_dotProduct,nativeTetraNormal,pow_two] using h

theorem native_tetra_spin_front (S:CriticalConfiguration) (e:Face):
    nativeTetraSpin S e.val.1 (tetraSlot e.val.1 e)=S.D.front e := by
  unfold nativeTetraSpin
  rw [tetra_slot_front]
  simp

theorem native_tetra_spin_back (S:CriticalConfiguration) (e:Face):
    nativeTetraSpin S e.val.2 (tetraSlot e.val.2 e)=S.D.back e := by
  unfold nativeTetraSpin
  rw [tetra_slot_back]
  simp [ne_of_lt e.property]

def chartTetraSpin {S:CriticalConfiguration} (B:NativeBoundaryChart S)
    (a:Tet) (i:Fin 4) (x:TetraDomain):Spinor :=
  if (tetFace a i).val.1=a then B.front (tetFace a i) x else B.back (tetFace a i) x

def chartTetraNormal {S:CriticalConfiguration} (B:NativeBoundaryChart S)
    (a:Tet) (x:TetraDomain) (i:Fin 4) (k:Fin 3):ℝ :=
  boundaryAxis k (chartTetraSpin B a i x)

def nativeTetraRegular (S:CriticalConfiguration) : Prop :=
  ∀ a,let n:=nativeTetraNormal S a
    0<1-(fiveGram n 0)^2 ∧
    toCoord n (n 2) 2≠0 ∧ toCoord n (n 3) 2≠0

/-- The actual five-Gram physical chart at each regular native
reference gives a concrete chart of the FULL original coherent
boundary. Its same five variables enter all four original normals.
The exact nonlinear five-Gram readback is the original reference
value plus the chart increment, not a chosen linear shape matrix. -/
theorem concrete_native_boundary_chart (S:CriticalConfiguration)
    (hreg:nativeTetraRegular S) :
    ∃ B:NativeBoundaryChart S, ∀ a,∀ᶠ x in 𝓝 (0:TetraDomain),
      (∀ i,sizeSq (chartTetraSpin B a i x)=1) ∧
      fiveGram (chartTetraNormal B a x)=fiveGram (nativeTetraNormal S a)+x := by
  let n:=nativeTetraNormal S
  have hn (a:Tet) : ∃ N:Fin 4→G5→V3,(∀ i,N i 0=n a i) ∧
      (∀ i,ContDiffAt ℝ 2 (N i) 0) ∧
      ∀ᶠ x in 𝓝 (0:G5),(∀ i,d (N i x) (N i x)=1) ∧
        fiveGram (fun i=>N i x)=fiveGram (n a)+x :=
    actual_five_gram_local_chart (n a) (native_tetra_normal_unit S a)
      (hreg a).1 (hreg a).2.1 (hreg a).2.2
  let N (a:Tet):Fin 4→G5→V3:=Classical.choose (hn a)
  have hN (a:Tet) := Classical.choose_spec (hn a)
  let U (a:Tet) (i:Fin 4) (x:G5):Spinor:=
    commonCoherentLift (N a i x) (nativeTetraSpin S a i)
  have hU (a:Tet) (i:Fin 4) :
      U a i 0=nativeTetraSpin S a i ∧
      ContDiffAt ℝ 2 (U a i) 0 ∧
      ∀ᶠ x in 𝓝 (0:G5),sizeSq (U a i x)=1 ∧
        ∀ k,boundaryAxis k (U a i x)=N a i x k := by
    have hs (k:Fin 3):ContDiffAt ℝ 2 (fun x=>N a i x k) 0 :=
      (contDiff_apply ℝ _ k).contDiffAt.comp 0 ((hN a).2.1 i)
    have hu:∀ᶠ x in 𝓝 (0:G5),∑ k:Fin 3,(N a i x k)^2=1 := (hN a).2.2.mono
      (fun x hx=>by
        have hx' : d (N a i x) (N a i x)=1 := hx.1 i
        simpa [d,vec3_dotProduct,Fin.sum_univ_three,pow_two] using hx')
    have hbase (k:Fin 3):N a i 0 k=boundaryAxis k (nativeTetraSpin S a i) :=
      congrFun ((hN a).1 i) k
    exact actual_common_coherent_lift_chart hs hu _ (native_tetra_spin_unit S a i) hbase
  let B:NativeBoundaryChart S:= {
    front := fun e=>U e.val.1 (tetraSlot e.val.1 e)
    back := fun e=>U e.val.2 (tetraSlot e.val.2 e)
    front0 := fun e=>((hU e.val.1 (tetraSlot e.val.1 e)).1).trans (native_tetra_spin_front S e)
    back0 := fun e=>((hU e.val.2 (tetraSlot e.val.2 e)).1).trans (native_tetra_spin_back S e)
    frontSmooth := fun e=>(hU e.val.1 (tetraSlot e.val.1 e)).2.1
    backSmooth := fun e=>(hU e.val.2 (tetraSlot e.val.2 e)).2.1
    frontUnit := fun e=>(hU e.val.1 (tetraSlot e.val.1 e)).2.2.mono (fun x hx=>hx.1)
    backUnit := fun e=>(hU e.val.2 (tetraSlot e.val.2 e)).2.2.mono (fun x hx=>hx.1) }
  have hactual (a:Tet) (i:Fin 4) (x:G5):chartTetraSpin B a i x=U a i x := by
    unfold chartTetraSpin
    split
    · rename_i h
      change U (tetFace a i).val.1 (tetraSlot (tetFace a i).val.1 (tetFace a i)) x=_
      rw [h,tetra_slot_inv]
    · rename_i h
      have hb := (tetra_face_contains a i).resolve_left h
      change U (tetFace a i).val.2 (tetraSlot (tetFace a i).val.2 (tetFace a i)) x=_
      rw [hb,tetra_slot_inv]
  refine ⟨B,?_⟩
  intro a
  have hall:∀ᶠ x in 𝓝 (0:G5),∀ i:Fin 4,sizeSq (U a i x)=1 ∧
      ∀ k,boundaryAxis k (U a i x)=N a i x k :=
    Filter.eventually_all.mpr (fun i=>(hU a i).2.2)
  filter_upwards [hall,(hN a).2.2] with x hx hNx
  constructor
  · intro i;rw [hactual];exact (hx i).1
  · have he:chartTetraNormal B a x=(fun i=>N a i x) := by
      funext i k
      unfold chartTetraNormal
      rw [hactual]
      exact (hx i).2 k
    rw [he]
    exact hNx.2

#print axioms tetra_slot_inv
#print axioms concrete_native_boundary_chart
end
end LQG.Continuum.EPRLNativeConcreteBoundaryChart
