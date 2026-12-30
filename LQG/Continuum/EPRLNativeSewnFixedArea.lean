import LQG.Continuum.EPRLNativeSewnSeam

/-! Assemble the actual global sewn metric coordinates in the
chosen pinned-flag/optical-rod splitting. The selected-row map is the
literal local Heron differential with its physical basepoint phases,
not an additional global pin identity. -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLNativeAreaJacobian EPRLFixedAreaComplement Matrix
open scoped Matrix BigOperators ComplexConjugate Matrix.Norms.Operator
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

def chosenRodIdx (i:Fin 10) : RodType:=Fin.ofNat 15 (selectedMask i-1)
def opticalRodIdx (i:Fin 5) : RodType:=Fin.ofNat 15 (otherRods[i.val]!-1)
def rodSplit (i:RodType) : Fin 10⊕Fin 5 :=
  let n:=i.val+1
  let js:=(List.finRange 10).map selectedMask
  if h:js.idxOf n<10 then .inl ⟨js.idxOf n,h⟩ else .inr (Fin.ofNat 5 (otherRods.idxOf n))

theorem actual_rod_split_left : ∀ i:Fin 10,rodSplit (chosenRodIdx i)=.inl i := by decide +kernel
theorem actual_rod_split_right : ∀ i:Fin 5,rodSplit (opticalRodIdx i)=.inr i := by decide +kernel
theorem actual_rod_split_full : ∀ i:RodType,
    (match rodSplit i with | .inl j=>chosenRodIdx j | .inr j=>opticalRodIdx j)=i := by decide +kernel

def assembleRods (p:Selected) (x:Rods) : RodType→ℂ := fun i=>Sum.elim p x (rodSplit i)
def selectRods (y:RodType→ℂ) : Selected := fun i=>y (chosenRodIdx i)
def opticalRods (y:RodType→ℂ) : Rods := fun i=>y (opticalRodIdx i)

theorem assemble_all_rods (y:RodType→ℂ) : assembleRods (selectRods y) (opticalRods y)=y := by
  funext i
  have hh:=actual_rod_split_full i
  unfold assembleRods selectRods opticalRods
  cases he:rodSplit i with
  | inl j=> rw [he] at hh; change chosenRodIdx j=i at hh; change y (chosenRodIdx j)=y i; rw [hh]
  | inr j=> rw [he] at hh; change opticalRodIdx j=i at hh; change y (opticalRodIdx j)=y i; rw [hh]

def actualSewnMetric (q:Torus) (L:Fin 24→Selected→LocalVector) (p:Selected) (x:Rods) : FullVector :=
  actualGlobalMetric q L (assembleRods p x)

theorem chosen_flag_slot_rep : ∀ i:Fin 10,slotRep (.inl i)=(0,.inl i) := by decide +kernel
theorem chosen_flag_rod_base : ∀ i:Fin 10,
    rodMask (rodInc 0 i)=selectedMask i ∧ rodBase (rodInc 0 i)=selectedBase i := by decide +kernel
theorem chosen_flag_pin_base : ∀ i:Fin 10,localBase 0 (.inl i)=pinnedBase i := by decide +kernel

/-- Literal original local Heron row in the chosen native flag,
complexified at the fixed real reference. -/
def chosenHeronLocal (p:Selected) (i:Fin 10) : ℂ :=
  ((areaMatrixR pinnedOrder).map Complex.ofReal *ᵥ p) i/(pinnedAreaDenom i:ℂ)

/-- The full metric's own ten selected area readouts equal the actual
previous pin matrix. The only model input is the true local Heron
derivative in the chosen flag; all global incidence and character
factors are proved here. -/
theorem actual_sewn_pin_readout (q:Torus) (L:Fin 24→Selected→LocalVector)
    (hHeron:∀ p i,L 0 p (.inl i)=chosenHeronLocal p i)
    (p:Selected) (x:Rods) :
    pin (actualSewnMetric q L p x)=actualPinnedReadout q p := by
  have hLocal : (fun i:Fin 10=>localRodArray q (assembleRods p x) (rodInc 0 i))=selectedLocal q p := by
    funext i
    unfold localRodArray selectedLocal assembleRods
    rw [(chosen_flag_rod_base i).1,(chosen_flag_rod_base i).2]
    change basePhase q (selectedBase i)*Sum.elim p x (rodSplit (chosenRodIdx i))=_
    rw [actual_rod_split_left]
    rfl
  funext i
  change actualGlobalMetric q L (assembleRods p x) (.inl i)=actualPinnedReadout q p i
  unfold actualGlobalMetric
  rw [chosen_flag_slot_rep]
  change localReadoutArray L (localRodArray q (assembleRods p x)) 0 (.inl i)/basePhase q (localBase 0 (.inl i))=_
  rw [localReadoutArray,hLocal,hHeron,chosen_flag_pin_base]
  unfold chosenHeronLocal actualPinnedReadout
  rw [div_div]

theorem actual_sewn_metric_zero (q:Torus) (L:Fin 24→Selected→LocalVector) (hL:∀ f,L f 0=0) :
    actualSewnMetric q L 0 0=0 := by
  have ha:assembleRods 0 0=0 := by funext i;unfold assembleRods;cases rodSplit i <;> rfl
  have hr:localRodArray q (0:RodType→ℂ)=0 := by funext i;simp [localRodArray]
  funext s
  unfold actualSewnMetric actualGlobalMetric
  rw [ha,hr]
  change (L (slotRep s).1 (0:Selected)) (slotRep s).2 / basePhase q (localBase (slotRep s).1 (slotRep s).2)=0
  rw [hL]
  simp

/-- Actual 350-slot loss gives precisely a global 15-rod metric
parametrization split into the selected and unpinned true rod types. -/
theorem actual_sewn_full_loss (q:Torus) (Q:Fin 24→LocalQ)
    (L:Fin 24→Selected→LocalVector) (z:FullVector)
    (localNonnegative:∀ f u,0≤localLoss (Q f) u)
    (localKernel:∀ f u,localLoss (Q f) u=0→∃ x,u=L f x)
    (tetraInjective:∀ x:RodInc→ℂ,∀ i j t u,sharedRod i j t u→
      tetraLocalReadout q (localReadoutArray L x) t=tetraLocalReadout q (localReadoutArray L x) u→
      x i/basePhase q (tetBase t)=x j/basePhase q (tetBase u))
    (hz:fullNegativeHermitian (sewnHessian q Q) z=0) :
    ∃ p x,z=actualSewnMetric q L p x := by
  obtain ⟨y,hy⟩:=actual_global_metric_nullspace_from_tetra q Q L z localNonnegative localKernel tetraInjective hz
  refine ⟨selectRods y,opticalRods y,?_⟩
  unfold actualSewnMetric
  rw [assemble_all_rods]
  exact hy

#print axioms actual_rod_split_full
#print axioms actual_sewn_pin_readout
#print axioms actual_sewn_full_loss
end
end LQG.Continuum.EPRLNativeSewnIncidence
