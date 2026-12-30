import LQG.Kinematics.EquatorialMeridianContacts
import LQG.Kinematics.FluxSelectedPrivateHaar
import LQG.Kinematics.SmoothFluxSampling
import Mathlib.Algebra.Ring.GrindInstances
/-! Real smooth compact Lie-algebra smearings on the equatorial plane
can address each of the four distinct crossings of the meridian graph.
No single fixed axis is asked to realize four unrelated SU(2) values:
four legal smooth kicks suffice. A candidate probability invariant under
these actual restrictions and local cut-point Gauss has precisely the
eight-independent-half-link AL marginal. -/
noncomputable section
namespace LQG.Kinematics.Graph.MeridianFlux
open MeasureTheory MeasureTheory.Measure
open LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
open PL.Surface PrivateHaar
attribute [local instance] Classical.decEq
abbrev BankG:=Arm→SU2
def asPL (p:Point ℝ):PL.Point:=![p.1,p.2.1,p.2.2]
theorem asPL_inj:Function.Injective asPL:=by
  intro p q h
  have a:=congrFun h 0;have b:=congrFun h 1;have c:=congrFun h 2
  exact Prod.ext a (Prod.ext b c)
def mark (i:Arm):PL.Point:=asPL (path i 0)
theorem mark_inj:Function.Injective mark:=fun _ _ e=>separate_midpoints (asPL_inj e)
def bank (h:SmoothSmear):BankG:=fun j=>h.field (mark j)
def single (i:Arm) (k:SU2):BankG:=fun j=>if j=i then k else 1
theorem smooth_single (i:Arm) (k:SU2):∃h:SmoothSmear,bank h=single i k:=by
  let A:=Finset.univ.image mark
  obtain ⟨h,e⟩:=interpolate A (mark i) k
  refine ⟨h,funext fun j=>?_⟩
  have v:=e (mark j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  simpa only [bank,single,spike,mark_inj.eq_iff] using v

theorem decompose (k:BankG):
    single (false,false) (k (false,false))*single (false,true) (k (false,true))*
    single (true,false) (k (true,false))*single (true,true) (k (true,true))=k:=by
  funext j;rcases j with ⟨a,b⟩;cases a <;> cases b <;> simp [single]

theorem equatorial_AL (ν:Measure (BankG×BankG)) [IsProbabilityMeasure ν]
    (gauge:∀g:BankG,MeasurePreserving (gauss g) ν ν)
    (flux:∀h:SmoothSmear,∃a b:BankG,a*b=bank h ∧ MeasurePreserving (both a b) ν ν):
    ν=(graphHaar Arm).prod (graphHaar Arm):=by
  haveI:IsMulLeftInvariant (graphHaar Arm):=by unfold graphHaar;infer_instance
  haveI:IsMulRightInvariant (graphHaar Arm):=by unfold graphHaar;infer_instance
  have sr (i:Arm) (v:SU2):MeasurePreserving (right (single i v)) ν ν:=by
    obtain ⟨h,e⟩:=smooth_single i v
    obtain ⟨a,b,net,m⟩:=flux h
    have f:right (S:=BankG) (single i v)=gauss b⁻¹ ∘ both a b:=by
      rw [←e,←net];funext p;apply Prod.ext <;> dsimp [right,gauss,both] <;> group
    rw [f];exact (gauge b⁻¹).comp m
  have mult {x y:BankG} (hx:MeasurePreserving (right x) ν ν) (hy:MeasurePreserving (right y) ν ν):
      MeasurePreserving (right (x*y)) ν ν:=by
    have e:right (S:=BankG) (x*y)=right y ∘ right x:=by funext p;ext1 <;> simp [right,mul_assoc]
    rw [e];exact hy.comp hx
  apply unique_split (graphHaar Arm) ν gauge
  intro k
  have rk:MeasurePreserving (right k) ν ν:=by
    rw [←decompose k]
    exact mult (mult (mult (sr _ _) (sr _ _)) (sr _ _)) (sr _ _)
  refine ⟨k,1,mul_one _,?_⟩
  have e:both k 1=right (S:=BankG) k:=by funext p;simp [both,right]
  rw [e];exact rk
#print axioms smooth_single
#print axioms equatorial_AL
end LQG.Kinematics.Graph.MeridianFlux
