import LQG.Kinematics.LocalFluxOrbit
import LQG.Geometry.AxisSurjective
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
/-! Compact, smooth ordinary Lie-algebra smearings on a separating plane
can replace the point-supported flux exactly on the full space of any
finite family of chosen cylinders. One smooth extension off the plane is
constructed; only its restriction at actual punctures enters the Weyl action. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open MeasureTheory SpinAxis
open scoped Topology
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
structure SmoothSmear where
  axis : Direction
  amplitude : Point→ℝ
  smooth : ContDiff ℝ (⊤:ℕ∞) amplitude
  compact : HasCompactSupport amplitude
def SmoothSmear.field (h:SmoothSmear) (q:Point) := curve h.axis (h.amplitude q)

theorem interpolate (A:Finset Point) (p:Point) (u:SU2) :
    ∃ h:SmoothSmear, ∀ q∈A,h.field q=spike p u q := by
  obtain ⟨d,t,eq⟩:=LQG.Geometry.AxisSurjective.exists_axis_curve u
  let W: Set Point:=(↑(A.erase p):Set Point)ᶜ
  have nh : W∈𝓝 p := (A.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [W])
  obtain ⟨f,subset,compact,smooth,_,one⟩:=exists_contDiff_tsupport_subset (n:=⊤) nh
  let h:SmoothSmear:=⟨d,fun q=>t*f q,contDiff_const.mul smooth,compact.mul_left (f:=fun _=>t)⟩
  refine ⟨h,?_⟩; intro q hq; by_cases qp:q=p
  · subst q; simp [h,SmoothSmear.field,spike,one,eq]
  · have away:q∉tsupport f := fun mem=>(subset mem) (Finset.mem_erase.mpr ⟨qp,hq⟩)
    have zero:f q=0 := image_eq_zero_of_notMem_tsupport away
    simp [h,SmoothSmear.field,spike,qp,zero,curve_zero]

def active (n:Plane) (J:Finset Segment) : Finset Point :=
  Finset.univ.image fun t:Atoms J=>hit n (loc J t).1 (loc J t).2

theorem agrees_on_chart {J:Finset Segment} {n:Plane} {h k:Point→SU2} (v:Space (Atoms J))
    (eq:∀q∈active n J,h q=k q) : U n h (finitePull J v)=U n k (finitePull J v) := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)=
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)
  simp only [←Lp.compMeasurePreserving_comp_apply]
  have e : (canonicalGrid J).flat ∘ rotate n h=(canonicalGrid J).flat ∘ rotate n k := by
    funext a j
    have q:=eq (hit n (loc J j).1 (loc J j).2) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    change rotate n h a (loc J j)=rotate n k a (loc J j)
    simp only [rotate,q]
  have repl {f g:(Segment→SU2)→Atoms J→SU2} (hf:MeasurePreserving f law (graphHaar _))
      (hg:MeasurePreserving g law (graphHaar _)) (e:f=g) :
      Lp.compMeasurePreserving f hf v=Lp.compMeasurePreserving g hg v := by subst g; rfl
  exact repl _ _ e

def finiteAction (n:Plane) : Submodule ℂ GlobalH where
  carrier := {v | ∃ A:Finset Point,∀ h k:Point→SU2,(∀q∈A,h q=k q)→U n h v=U n k v}
  zero_mem' := ⟨∅,by simp⟩
  add_mem' := by
    rintro x y ⟨A,hA⟩ ⟨B,hB⟩; refine ⟨A∪B,?_⟩; intro h k agree
    rw [map_add,map_add,hA h k (fun q hq=>agree q (Finset.mem_union_left _ hq)),
      hB h k (fun q hq=>agree q (Finset.mem_union_right _ hq))]
  smul_mem' := by
    rintro c x ⟨A,hA⟩; exact ⟨A,fun h k eq=>by rw [map_smul,map_smul,hA h k eq]⟩
theorem finite_action_dense (n:Plane) : (finiteAction n).topologicalClosure=⊤ := by
  have inp : waves≤finiteAction n := by
    apply Submodule.span_le.mpr; rintro _ ⟨⟨J,s⟩,rfl⟩
    exact ⟨active n J,fun _ _ e=>agrees_on_chart _ e⟩
  exact top_unique (packets_total ▸ Submodule.topologicalClosure_mono inp)

#print axioms interpolate
#print axioms finite_action_dense
end LQG.Kinematics.Graph.PL.Surface
