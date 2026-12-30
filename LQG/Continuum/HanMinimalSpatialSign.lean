import LQG.Continuum.HanOneStepSpatialForm
import LQG.Continuum.HanHigherSpinLock
import LQG.Continuum.FirstCapCenter
import LQG.Continuum.TorusFlux
/-! A single periodic spatial cell still has all three oriented spatial
plaquettes. Its true A=4 spatial potential is negative on an open set
of the full half-frame Haar measure, not merely at a compact point.
This does not, by itself, say that its transfer operator is nonpositive. -/
noncomputable section
open Complex Finset MeasureTheory Matrix
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar Pocket LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.LightlikePort
def minimalD:Fin 3→ZMod 1:=fun _=>0
def minimumLinks:Links (ZMod 1):=fun e=>![Sheet.qI,Sheet.qJ,1,1] e.2
def minimumFrame:Layer (ZMod 1):=asFrame (incomingShift (base minimalD) minimumLinks)
theorem three_commutators (a:ZMod 1)(j:Fin 3):
 squareHol (base minimalD) a (sx j) minimumLinks=centerTag (decide (j=0)):=by
  fin_cases j
  · change Sheet.qI*(Sheet.qJ*(Sheet.qI⁻¹*Sheet.qJ⁻¹))=Lightlike.SU2.negOne
    simpa only [Cube.square,_root_.mul_inv_rev,mul_assoc] using Sheet.quaternion_square
  · change Sheet.qI*(1*(Sheet.qI⁻¹*1⁻¹))=1;simp
  · change Sheet.qJ*(1*(Sheet.qJ⁻¹*1⁻¹))=1;simp
theorem minimum_weight {l:ℝ}(p:0<l)(g:ℝ):spatial minimalD 4 l g minimumFrame= -1:=by
  have E (a:ZMod 1)(j:Fin 3):
   microFace (base minimalD) 4 l g a (sx j) (pinned minimumFrame) 1=parity 1 (decide (j=0)):=by
    rw [first_cap _ p]
    rw [←rows_real (base minimalD) g a (sx j) minimumFrame 0]
    unfold minimumFrame;rw [all_compact_rows,shifted_unit,three_commutators,center_character]
    cases h:decide (j=0) <;>simp [parity]
  unfold spatial;simp_rw [E];simp [Fin.prod_univ_succ,parity]
private theorem negative_set_positive {X:Type*}[TopologicalSpace X][MeasurableSpace X]{μ:Measure X}[μ.IsOpenPosMeasure]
 (f:X→ℝ)(fc:Continuous f){z:X}(hz:f z<0):0<μ {x|f x<0}:=by
  have op:IsOpen {x|f x<0}:=isOpen_lt fc continuous_const
  exact op.measure_pos _ ⟨z,hz⟩
theorem negative_spatial_support {S:Type*}[Fintype S][AddCommGroup S](D:Fin 3→S)(A:ℕ)(l g:ℝ)
 {z:Layer S}(neg:(spatial D A l g z).re<0):0<siteMeasure S {x:Layer S|(spatial D A l g x).re<0}:=by
  letI : Measure.IsOpenPosMeasure starHaar:=by unfold starHaar;infer_instance
  letI : Measure.IsOpenPosMeasure (siteMeasure S):=by unfold siteMeasure;infer_instance
  exact negative_set_positive (μ:=siteMeasure S) (z:=z) (fun x:Layer S=>(spatial D A l g x).re) (Complex.continuous_re.comp (spatial_cont D A l g)) neg
#print axioms minimum_weight
#print axioms negative_spatial_support
end LQG.Continuum.HanReflect
