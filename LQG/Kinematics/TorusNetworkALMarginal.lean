import LQG.Kinematics.ClosedAnalyticCircleHaar
/-! AL on two whole closed carriers sharing finitely many true marks.
The 2 coarse monodromies and all n non-base mixed lenses have an actual
product matrix Haar distribution, not only a joint support theorem.
The base is v(0); reordering or returning along a chosen second
carrier never promotes a shared vertex to two independent spatial
gauge rotations. Frames and loop seeds are grouped in the product
space solely to expose Haar disintegration without conditioning on
a single measure-zero value. -/
noncomputable section
namespace LQG.Kinematics.Graph.SharedKnotHaar
open MeasureTheory MeasureTheory.Measure ClosedCircle
abbrev Frames:=Phase→SU2
abbrev Input:=(Frames×Frames)×(SU2×SU2)
abbrev Legs (m:ℕ):=Fin m→SU2
def law:Measure Input:=((Interval.framesLaw Phase).prod (Interval.framesLaw Phase)).prod (H.prod H)
def star {m:ℕ} (v:Cut m) (u:Frames) (i:Fin m):SU2:=(u (v 0))⁻¹*u (v i.succ)
theorem star_law {m:ℕ} (v:Cut m):
    MeasurePreserving (star v) (Interval.framesLaw Phase) (graphHaar (Fin m)):=by
  let split:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1)=>SU2) 0
  have sep:MeasurePreserving split (graphHaar (Fin (m+1))) (H.prod (graphHaar (Fin m))):=
    measurePreserving_piFinSuccAbove (fun _=>H) 0
  let ren (s:SU2) (a:Legs m) : Legs m:=fun i=>s⁻¹*a i
  have rot (s:SU2):MeasurePreserving (ren s) (graphHaar (Fin m)) (graphHaar (Fin m)):=
    measurePreserving_pi _ _ (fun _=>measurePreserving_mul_left H s⁻¹)
  have mr:Measurable (Function.uncurry ren):=by unfold ren;fun_prop
  have pivot:MeasurePreserving (fun w:SU2×Legs m=>(w.1,ren w.1 w.2)) (H.prod (graphHaar (Fin m)))
      (H.prod (graphHaar (Fin m))):=(MeasurePreserving.id H).skew_product mr
        (Filter.Eventually.of_forall fun s=>(rot s).map_eq)
  have push:=measurePreserving_snd.comp (pivot.comp (sep.comp (Interval.distinct_frames v)))
  suffices eq:(fun u:Frames=>ren (split (fun i=>u (v i))).1 (split (fun i=>u (v i))).2)=star v by
    exact eq ▸ push
  funext u i
  change _*u (v ((0:Fin (m+1)).succAbove i))=_
  rw [Fin.zero_succAbove];rfl

def mixed {m:ℕ} (v w:Cut m) (u:Frames×Frames) (i:Fin m):SU2:=star v u.1 i*(star w u.2 i)⁻¹
theorem lens_law {m:ℕ} (v w:Cut m):
    MeasurePreserving (mixed v w) ((Interval.framesLaw Phase).prod (Interval.framesLaw Phase)) (graphHaar (Fin m)):=by
  let shift (f:Frames) (b:Legs m):Legs m:=fun i=>star v f i*(b i)⁻¹
  have sm (f:Frames):MeasurePreserving (shift f) (graphHaar (Fin m)) (graphHaar (Fin m)):=
    measurePreserving_pi _ _ (fun i=>(measurePreserving_mul_left H (star v f i)).comp reverse_haar)
  let lens (f g:Frames):Legs m:=shift f (star w g)
  have slide (f:Frames):MeasurePreserving (lens f) (Interval.framesLaw Phase) (graphHaar (Fin m)):=
    (sm f).comp (star_law w)
  have jm:Measurable (Function.uncurry lens):=by unfold lens shift star;fun_prop
  exact measurePreserving_snd.comp <| (MeasurePreserving.id (Interval.framesLaw Phase)).skew_product jm
    (Filter.Eventually.of_forall fun f=>(slide f).map_eq)

def based (a m:SU2):SU2:=a⁻¹*m*a
theorem based_law (a:SU2):MeasurePreserving (based a) H H:=
  (measurePreserving_mul_right H a).comp (measurePreserving_mul_left H a⁻¹)
def readings {m:ℕ} (v w:Cut m) (z:Input):Legs m×(SU2×SU2):=
  (mixed v w z.1,based (z.1.1 (v 0)) z.2.1,based (z.1.2 (w 0)) z.2.2)
theorem full_cycle_law {m:ℕ} (v w:Cut m):
    MeasurePreserving (readings v w) law ((graphHaar (Fin m)).prod (H.prod H)):=by
  let rotate (u:Frames×Frames) (loops:SU2×SU2):SU2×SU2:=
    (based (u.1 (v 0)) loops.1,based (u.2 (w 0)) loops.2)
  have rot (u:Frames×Frames):MeasurePreserving (rotate u) (H.prod H) (H.prod H):=
    (based_law _).prod (based_law _)
  have jm:Measurable (Function.uncurry rotate):=by unfold rotate based;fun_prop
  exact (lens_law v w).skew_product jm (Filter.Eventually.of_forall fun u=>(rot u).map_eq)

/-- Tie the first and second outputs to winding transports on the
original whole curves, not to artificial random cycle coordinates. -/
theorem physical_coordinates {m:ℕ} (v w:Cut m) (z:Input):
    let a:Sample:=(z.1.1,z.2.1)
    let b:Sample:=(z.1.2,z.2.2)
    (∀j,(readings v w z).1 j=transport a (v 0).val (v j.succ).val*
      (transport b (w 0).val (w j.succ).val)⁻¹) ∧
    (readings v w z).2=(transport a (v 0).val ((v 0).val+1),transport b (w 0).val ((w 0).val+1)):=by
  dsimp only
  constructor
  · intro j;simp only [within];rfl
  · simp only [closing];rfl
#print axioms full_cycle_law
#print axioms physical_coordinates
end LQG.Kinematics.Graph.SharedKnotHaar
