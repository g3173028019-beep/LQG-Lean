import LQG.Kinematics.PunctureFourier
import Mathlib.Data.Finsupp.Indicator
/-! Only physical points on the flux plane are observable by the action.
Finite Abelian character labels can be represented canonically by a
finitely supported integer charge on these points. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Joint
open SpinAxis Spatial MeasureTheory
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def mask (n:Plane) (h:Fields) (p:Point):=if n p=0 then h p else 1
theorem masks_outside (n:Plane) (h:Fields) (c:Segment→SU2) : rotate n (mask n h) c=rotate n h c := by
  funext s;rcases s with ⟨x,y⟩
  by_cases l:0<n x <;> by_cases r:0<n y
  · simp [rotate,l,r]
  · have zero:=hit_zero (n:=n) (x:=x) (y:=y) (show n y≠n x by linarith)
    simp [rotate,l,r,mask,zero]
  · have zero:=hit_zero (n:=n) (x:=x) (y:=y) (show n y≠n x by linarith)
    simp [rotate,l,r,mask,zero]
  · simp [rotate,l,r]
theorem masked (n:Plane) (h:Fields) (v:GlobalH) : U n (mask n h) v=U n h v := by
  have eq:rotate n (mask n h)=rotate n h:=funext (masks_outside n h)
  have repl {f g:(Segment→SU2)→Segment→SU2} (mf:MeasurePreserving f law law) (mg:MeasurePreserving g law law) (e:f=g) :
      Lp.compMeasurePreserving f mf v=Lp.compMeasurePreserving g mg v := by subst g;rfl
  exact repl _ _ eq
theorem on_surface (n:Plane) {S:Finset Point} {v:GlobalH} (hv:sees n S v) :
    sees n (S.filter fun p=>n p=0) v := by
  intro h k eq;rw [←masked n h,←masked n k];apply hv;intro p hp
  by_cases hx:n p=0
  · simpa [mask,hx] using eq p (Finset.mem_filter.mpr ⟨hp,hx⟩)
  · simp [mask,hx]

abbrev Labels:=Point→₀ℤ
def charges (S:Finset Point) (m:S→ℤ) : Labels := Finsupp.indicator S (fun p hp=>m ⟨p,hp⟩)
def readout (q:Labels) (a:Point→ℝ) : ℝ := q.sum (fun p k=>(k:ℝ)/2*a p)
def physical (n:Plane) (q:Labels) := ∀p∈q.support,n p=0
theorem charges_physical (n:Plane) {S:Finset Point} (h:∀p∈S,n p=0) (m:S→ℤ) : physical n (charges S m) :=
  fun p hp=>h p (Finsupp.support_indicator_subset _ _ hp)
theorem read_charges (S:Finset Point) (m:S→ℤ) (a:Point→ℝ) : readout (charges S m) a=weight a S m := by
  rw [readout,charges,Finsupp.sum_of_support_subset _ (Finsupp.support_indicator_subset _ _) _ (by simp),←Finset.sum_attach]
  apply Finset.sum_congr rfl;intro p _
  rw [Finsupp.indicator_of_mem p.property]

theorem read_point (q:Labels) (p:Point) : readout q (fun x=>if x=p then 1 else 0)=(q p:ℝ)/2 := by
  classical
  by_cases hp:p∈q.support
  · simp [readout,Finsupp.sum,mul_ite,hp]
  · have hz:=Finsupp.notMem_support_iff.mp hp;simp [readout,Finsupp.sum,mul_ite,hp,hz]
#print axioms masked
#print axioms read_charges
#print axioms read_point
end LQG.Kinematics.Graph.PL.Surface.Joint
