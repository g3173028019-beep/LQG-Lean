import LQG.Continuum.HanEvenSignPatch
import LQG.Continuum.HanPhysicalPhaseChoice
import LQG.Continuum.FluxPeriodSign
/-! In genuine polar variables, keep the *same measured* SU₂ link plaquette
as the projected Lorentz CP¹ spin. On a fixed open neighborhood of all
vacua their center signs agree at every face, and all six based periods
are defined by the actual links. Positive-boost axes remain unrestricted. -/
noncomputable section
open Set Finset Filter MeasureTheory
open scoped Topology
namespace LQG.Continuum.Pocket
open Angular Transfer HanFace CenterResidue CubeStar HanPolar MatrixClass
def localTrace {l:ℕ}(p:Sheet.FaceIdx l)(Y:Both (NBox l)):ℝ:=su2HalfTr (Sheet.faceAt Y.2 p)
theorem localTrace_cont {l:ℕ}(p:Sheet.FaceIdx l):Continuous (@localTrace l p):=by
  apply continuous_su2HalfTr.comp;unfold Sheet.faceAt Sheet.evaluate Sheet.asLinks Cube.square;fun_prop
def fluxTube (l L:ℕ)(g b:ℝ):Set (Both (NBox l)):=
 ⋂p:Sheet.FaceIdx l,⋃sg:Bool,{Y|17/18<orient sg 1*localTrace p Y} ∩
  ⋂i:Fin (3*L+2),{Y| b<Pocket.marked sg (polarRows (CubeStar.step (l+1)) g p.1 p.2 Y) i.val}
theorem fluxTube_open (l L:ℕ)(g b:ℝ):IsOpen (fluxTube l L g b):=by
  apply isOpen_iInter_of_finite;intro p;apply isOpen_iUnion;intro s
  apply IsOpen.inter (isOpen_lt continuous_const (continuous_const.mul (localTrace_cont p)))
  exact isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (continuous_const.mul (polarRows_cont _ _ p.1 p.2 i.val)))
private theorem sign_from_trace {x:ℝ}(s:Bool)(h:17/18<orient s 1*x):
 decide (x<0)=s ∧ 17/18< |x|:=by
  cases s with
  | false=>
    change 17/18<1*x at h;have p:0<x:=by linarith
    simp [p.not_gt,abs_of_pos p];linarith
  | true=>
    change 17/18<(-1)*x at h;have p:x<0:=by linarith
    simp [p,abs_of_neg p];linarith
theorem tube_readout {l L:ℕ}{g b:ℝ}{Y:Both (NBox l)}(inU:Y∈fluxTube l L g b)(p:Sheet.FaceIdx l):
 17/18< |localTrace p Y| ∧ ∀i:ℕ,i≤3*L+1→b≤ Pocket.marked (Cube.negative (Sheet.faceAt Y.2 p)) (polarRows (CubeStar.step (l+1)) g p.1 p.2 Y) i:=by
  obtain ⟨s,A,B⟩:=Set.mem_iUnion.mp (Set.mem_iInter.mp inU p)
  have h:=sign_from_trace s (x:=localTrace p Y) A
  refine ⟨h.2,?_⟩
  intro i hi;change b≤ Pocket.marked (decide (localTrace p Y<0)) _ i
  rw [h.1];exact (show b<Pocket.marked s _ i from Set.mem_iInter.mp B (⟨i,by omega⟩:Fin (3*L+2))).le
theorem fluxTube_contains (l L:ℕ)(g:ℝ){b:ℝ}(b1:b<1):physicalCenters (CubeStar.step (l+1))⊆fluxTube l L g b:=by
  intro Y P
  let δ:=CubeStar.step (l+1)
  let W:=incomingShift δ Y.2
  have ef:effective δ W=Y.2:=shifted_unit ..
  have C:effective δ W∈centeredLinks δ:=ef ▸ P.2
  have rep:representative δ Y=asFrame W:=by funext v i;exact zero_embed _ _ (P.1 v i)
  have K:asFrame W∈compactCenters δ:=⟨W,rfl,C⟩
  apply Set.mem_iInter.mpr;intro p;let s:=Cube.negative (Sheet.faceAt Y.2 p)
  apply Set.mem_iUnion.mpr;refine ⟨s,?_,Set.mem_iInter.mpr ?_⟩
  · change 17/18<orient (Cube.negative (Sheet.faceAt Y.2 p)) 1*su2HalfTr (Sheet.faceAt Y.2 p)
    obtain ⟨v,d⟩:=p;rw [physical_square];rcases P.2 v d with k|k <;>
      rw [k] <;> norm_num [orient,Cube.negative,su2HalfTr,Lightlike.SU2.negOne_coe]
  · intro i;change b<stamp s i.val*polarRows δ g p.1 p.2 Y i.val
    rw [←section_rows,rep,peak_spin_row K]
    have h:=center_measured_row l g W C p
    rw [ef] at h
    rw [h];change b<stamp s i.val*stamp s i.val;rwa [stamp_sq]
theorem tube_closed_cochain {l L:ℕ}{g b:ℝ}{Y:Both (NBox l)}(h:Y∈fluxTube l L g b):Y.2∉Sheet.openSheet l:=by
  intro E;obtain ⟨p,q⟩:=Set.mem_iUnion.mp (Sheet.open_subset l E)
  exact (tube_readout h p).1.not_ge q
theorem section_value {V:Type*}[Fintype V][AddCommGroup V](δ:Axis→V)(A:ℕ)(a g:ℝ)(Y:Both V):
 fullModel δ A a g (representative δ Y)=model δ A a g Y:=by
  have h:=point_compare δ A a g (sect δ Y)
  change fullModel δ A a g (representative δ Y)=model δ A a g (toPolar δ (sect δ Y)) at h
  rwa [section_right] at h
#print axioms fluxTube_contains
#print axioms tube_closed_cochain
#print axioms section_value
end LQG.Continuum.Pocket
