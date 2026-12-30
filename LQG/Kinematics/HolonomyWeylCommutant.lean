import LQG.Kinematics.FluxVacuum
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.Mul
/-! The concrete bounded-operator commutant of polymer holonomies and
surface Weyl rotations is scalar on the full polygonal AL Hilbert space.
Finite continuous holonomy functions act as authentic L∞ multipliers;
their stepped-up vacuum vectors are total. No uniqueness assertion for
other representations (LOST/Fleischhack) or Hamiltonian closure is used. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open MeasureTheory Spin Spin.PW Wilson
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

def symbol (J:Finset Segment) (f:C(Atoms J→SU2,ℂ)) : Lp ℂ ⊤ law :=
  Lp.compMeasurePreserving _ (finiteMP J) (ContinuousMap.toLp ⊤ (graphHaar _) ℂ f)
def holMul (J:Finset Segment) (f:C(Atoms J→SU2,ℂ)) : GlobalH→L[ℂ]GlobalH :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL law ⊤ 2 2 (symbol J f)

theorem vacuum_cyclic_chart (J:Finset Segment) (f:C(Atoms J→SU2,ℂ)) :
    holMul J f (vacuum 1)=finitePull J (embed f) := by
  apply Lp.ext
  have m:=finiteMP J
  have P:=(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r:=2) (symbol J f) (vacuum 1)
  have S:= Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp ⊤ (graphHaar _) ℂ f) m
  have Sr:=m.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=⊤) (𝕜:=ℂ) (graphHaar _) f)
  have R:=Lp.coeFn_compMeasurePreserving (embed f) m
  have Rr:=m.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar _) f)
  filter_upwards [P,S,Sr,R,Rr,Lp.coeFn_const 2 law (1:ℂ)] with a hP hS hSr hR hRr h1
  change holMul J f (vacuum 1) a=Lp.compMeasurePreserving _ m (embed f) a
  change holMul J f (vacuum 1) a=symbol J f a * vacuum 1 a at hP
  change symbol J f a=_ at hS
  change vacuum 1 a=1 at h1
  rw [hP,hS,hSr,h1,mul_one,hR,hRr]

theorem vacuum_scale (c:ℂ) : vacuum c=c • vacuum 1 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_const 2 law c,Lp.coeFn_const 2 law (1:ℂ),Lp.coeFn_smul c (vacuum 1)] with a h j k
  change vacuum c a=c at h
  rw [h,k]; change c=c*(vacuum 1 a); rw [show vacuum 1 a=1 from j,mul_one]

theorem scalar_commutant (T:GlobalH→L[ℂ]GlobalH)
    (hol : ∀ J f v,T (holMul J f v)=holMul J f (T v))
    (weyl : ∀ n p g v,T (U n (spike p g) v)=U n (spike p g) (T v)) :
    T=(Wilson.mean (T (vacuum 1))) • ContinuousLinearMap.id ℂ GlobalH := by
  let c:=Wilson.mean (T (vacuum 1))
  have fixed : FluxFixed (T (vacuum 1)) := by
    intro n p g; rw [←weyl,preserves_vacuum]
  have vac : T (vacuum 1)=c • vacuum 1 := (vacuum_only.mp fixed).trans (vacuum_scale c)
  have chart (J:Finset Segment) (f:C(Atoms J→SU2,ℂ)) :
      T (finitePull J (embed f))=c • finitePull J (embed f) := by
    rw [←vacuum_cyclic_chart,hol,vac,map_smul]
  let D:=T-c • ContinuousLinearMap.id ℂ GlobalH
  have zero : waves≤D.ker := by
    apply Submodule.span_le.mpr; rintro _ ⟨⟨J,s⟩,rfl⟩
    change T (finitePull J (scale _ s • embed (graphCoefficient _ s))) - c • finitePull J (scale _ s • embed _) = 0
    rw [map_smul,map_smul,chart,smul_comm,sub_self]
  have all:=waves.topologicalClosure_minimal zero D.isClosed_ker
  rw [packets_total] at all
  apply ContinuousLinearMap.ext; intro v
  exact sub_eq_zero.mp (all (show v∈(⊤:Submodule ℂ GlobalH) from trivial))

#print axioms vacuum_cyclic_chart
#print axioms scalar_commutant
end LQG.Kinematics.Graph.PL.Surface
