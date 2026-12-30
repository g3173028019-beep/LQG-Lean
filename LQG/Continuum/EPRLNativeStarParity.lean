import LQG.Continuum.EPRLNativeMetricDifferential
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases

namespace LQG.Continuum.EPRLNativeStarParity
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeMetricDifferential (M castPoint edgePerturb dotV nOne nTwo)
open scoped BigOperators Matrix

deriving instance DecidableEq for LQG.Continuum.EPRLNativeWedgeDerivative.Flag
abbrev RV := EPRLNativeMetricDifferential.V
abbrev Row := Nat×Nat
def rowChunk0:List Row := [(1,2),(1,4),(1,6),(1,8),(1,10),(1,12),(1,14),(2,1),(2,4),(2,5)]
def rowChunk1:List Row := [(2,8),(2,9),(2,12),(2,13),(3,4),(3,8),(3,12),(4,1),(4,2),(4,3)]
def rowChunk2:List Row := [(4,8),(4,9),(4,10),(4,11),(5,2),(5,8),(5,10),(6,1),(6,8),(6,9)]
def rowChunk3:List Row := [(7,8),(8,1),(8,2),(8,3),(8,4),(8,5),(8,6),(8,7),(9,2),(9,4)]
def rowChunk4:List Row := [(9,6),(10,1),(10,4),(10,5),(11,4),(12,1),(12,2),(12,3),(13,2),(14,1)]
def triangleTypes : List Row := rowChunk0++rowChunk1++rowChunk2++rowChunk3++rowChunk4
def opposite (r:Row) : Row := (r.2,r.1)
def reflectFlag (r:Row) (f:Flag) : Flag :=
  flag (psub (maskPoint (r.1+r.2)) f.vs.getLast!) f.order.reverse
def rel3 (r:Row) (f:Flag) (i:Nat) : Point :=
  let p:=pointChartI f.vs[i]!
  let u:=pointChartI (maskPoint r.1)
  let v:=pointChartI (maskPoint (r.1+r.2))
  psub (padd (padd p p) p) (padd u v)
def offset (r:Row) (f:Flag) (i:Fin 5) : RV :=
  fun k=>castPoint (rel3 r f i.val) k/3

/-- Every one of the fifty native physical triangle types is paired
with its genuinely inverted star. The exact centroid offsets, native
barycentric gradients, ordered extra conormals, and transverse signed
determinants all transform in the same actual geometry. -/
def reversalCheck (r:Row) : Bool :=
  let rr:=opposite r
  decide (((faceFlags r.1 r.2).map (reflectFlag r)).Perm (faceFlags rr.1 rr.2)) &&
  decide (hingeGramI r.1 r.2=hingeGramI rr.1 rr.2) &&
  decide (pointChartI (maskPoint rr.1)=
    psub (pointChartI (maskPoint (r.1+r.2))) (pointChartI (maskPoint r.1))) &&
  (faceFlags r.1 r.2).all fun f=>
    let g:=reflectFlag r f
    let w:=wedgeDataI r.1 r.2 f
    let W:=wedgeDataI rr.1 rr.2 g
    decide (W.den=w.den ∧ W.K=w.K ∧ W.A1=w.A2 ∧ W.A2=w.A1 ∧
      nOne rr.1 rr.2 g=pneg (nTwo r.1 r.2 f) ∧
      nTwo rr.1 rr.2 g=pneg (nOne r.1 r.2 f)) &&
    (List.range 5).all fun i=>
      decide (baryI g.order i=pneg (baryI f.order (4-i)) ∧
        rel3 rr g i=pneg (rel3 r f (4-i)))

theorem reversal_chunk0 : rowChunk0.all reversalCheck=true := by decide +kernel
theorem reversal_chunk1 : rowChunk1.all reversalCheck=true := by decide +kernel
theorem reversal_chunk2 : rowChunk2.all reversalCheck=true := by decide +kernel
theorem reversal_chunk3 : rowChunk3.all reversalCheck=true := by decide +kernel
theorem reversal_chunk4 : rowChunk4.all reversalCheck=true := by decide +kernel

theorem all_native_reversal :
    triangleTypes.length=50 ∧
    (triangleTypes.map opposite).Perm triangleTypes ∧
    triangleTypes.all reversalCheck=true := by
  refine ⟨by decide,by decide,?_⟩
  simp only [triangleTypes,List.all_append,reversal_chunk0,reversal_chunk1,reversal_chunk2,
    reversal_chunk3,reversal_chunk4,Bool.true_and]

theorem actual_star_perm (r:Row) (hr:r∈triangleTypes) :
    ((faceFlags r.1 r.2).map (reflectFlag r)).Perm (faceFlags (opposite r).1 (opposite r).2) := by
  have h:=List.all_eq_true.mp all_native_reversal.2.2 r hr
  unfold reversalCheck at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1

theorem actual_reflected_wedge (r:Row) (hr:r∈triangleTypes)
    (f:Flag) (hf:f∈faceFlags r.1 r.2) :
    let rr:=opposite r
    let g:=reflectFlag r f
    let w:=wedgeDataI r.1 r.2 f
    let W:=wedgeDataI rr.1 rr.2 g
    W.den=w.den ∧ W.K=w.K ∧ W.A1=w.A2 ∧ W.A2=w.A1 ∧
      nOne rr.1 rr.2 g=pneg (nTwo r.1 r.2 f) ∧
      nTwo rr.1 rr.2 g=pneg (nOne r.1 r.2 f) := by
  have h:=List.all_eq_true.mp all_native_reversal.2.2 r hr
  unfold reversalCheck at h
  simp only [Bool.and_eq_true] at h
  have hh:=List.all_eq_true.mp h.2 f hf
  simp only [Bool.and_eq_true] at hh
  exact of_decide_eq_true hh.1

theorem actual_reflected_vertex (r:Row) (hr:r∈triangleTypes)
    (f:Flag) (hf:f∈faceFlags r.1 r.2) (i:Fin 5) :
    baryI (reflectFlag r f).order i.val=pneg (baryI f.order i.rev.val) ∧
    rel3 (opposite r) (reflectFlag r f) i.val=pneg (rel3 r f i.rev.val) := by
  have h:=List.all_eq_true.mp all_native_reversal.2.2 r hr
  unfold reversalCheck at h
  simp only [Bool.and_eq_true] at h
  have hh:=List.all_eq_true.mp h.2 f hf
  simp only [Bool.and_eq_true] at hh
  have ht:=of_decide_eq_true (List.all_eq_true.mp hh.2 i.val (List.mem_range.mpr i.isLt))
  have e : i.rev.val=4-i.val := by
    have h := Fin.add_rev_cast i
    omega
  simpa only [e] using ht

theorem cast_neg (p:Point) : castPoint (pneg p) = -(castPoint p) := by
  funext k
  fin_cases k <;>simp [castPoint,pneg]

theorem actual_centered_offset_inversion (r:Row) (hr:r∈triangleTypes)
    (f:Flag) (hf:f∈faceFlags r.1 r.2) (i:Fin 5) :
    offset (opposite r) (reflectFlag r f) i= -offset r f i.rev := by
  unfold offset
  rw [(actual_reflected_vertex r hr f hf i).2,cast_neg]
  funext k
  simp [Pi.neg_apply,neg_div]

/-- The sampled rods are the actual centered physical endpoints of the
true star, divided by h². Any world-function square assignment (in
particular the original local analytic geodesic family) obeys the same
exact inversion, not a postulated parity of the action. -/
def rodSample (world:RV→RV→ℝ) (x:RV) (h:ℝ) (r:Row) (f:Flag) (i j:Fin 5) : ℝ :=
  world (x+h•offset r f i) (x+h•offset r f j)/h^2

theorem actual_reflected_rod_samples (world:RV→RV→ℝ) (x:RV) (h:ℝ)
    (r:Row) (hr:r∈triangleTypes) (f:Flag) (hf:f∈faceFlags r.1 r.2) (i j:Fin 5) :
    rodSample world x h (opposite r) (reflectFlag r f) i j=
      rodSample world x (-h) r f i.rev j.rev := by
  unfold rodSample
  rw [actual_centered_offset_inversion r hr f hf i,actual_centered_offset_inversion r hr f hf j]
  simp [smul_neg,neg_smul,neg_sq]

#print axioms all_native_reversal
#print axioms actual_star_perm
#print axioms actual_reflected_rod_samples
end
end LQG.Continuum.EPRLNativeStarParity
