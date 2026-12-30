import LQG.Kinematics.IsolatingPlane
/-! A surface rotation localized to an isolated puncture reshuffles exactly
one atom of the chart between its two independently measured subedge
holonomies. Right- and left-side subedges are retained individually; the
action is not incorrectly replaced by translation of a coarse holonomy. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def spike (p:Point) (u:SU2) (q:Point) := if q=p then u else 1

private theorem missed (n:Plane) (p:Point) (u:SU2) (a:Frames) (s:Segment) (h:hit n s.1 s.2≠p) :
    rotate n (spike p u) (field a) s=field a s := by
  rcases s with ⟨x,y⟩
  by_cases l:0<n x <;> by_cases r:0<n y <;>
    simp [rotate,insert,spike,l,r,h,join _ _ _ _ (hit_mem n x y)]

def replaceOne {J:Finset Segment} (i:Atoms J) (z:SU2×Triple J) : Atoms J→SU2 :=
  Function.update z.2.1 i (z.2.2.1 i*z.1*z.2.2.2 i)
theorem replace_cont {J:Finset Segment} (i:Atoms J) : Continuous (replaceOne i) := by
  apply continuous_pi; intro j; by_cases eq:j=i
  · subst j; simp only [replaceOne,Function.update_self]; fun_prop
  · simp only [replaceOne,Function.update_of_ne eq]; fun_prop

theorem one_edge {J:Finset Segment} {i:Atoms J} {n:Plane} {p:Point} (pick:Isolates J i n p)
    (u:SU2) (a:Frames) :
    (canonicalGrid J).flat (rotate n (spike p u) (field a))=replaceOne i (u,readings n J (field a)) := by
  funext j; by_cases eq:j=i
  · subst j
    change rotate _ _ _ (loc J i)=_
    rw [positive_crossing pick.left.le pick.right]
    simp only [replaceOne,Function.update_self,readings,loc,spike,pick.marked]
    simp only [ite_eq_left (show hit n ((canonicalGrid J).segment i).1 ((canonicalGrid J).segment i).2=p from pick.marked)]
  · rw [replaceOne,Function.update_of_ne eq]
    change rotate _ _ _ (loc J j)=field a (loc J j)
    rcases pick.alone j eq with side|away
    · exact same_side side _ _
    · exact missed _ _ _ _ _ away

theorem almost_one {J:Finset Segment} {i:Atoms J} {n:Plane} {p:Point} (pick:Isolates J i n p) (u:SU2) :
    ∀ᵐ a ∂law,(canonicalGrid J).flat (rotate n (spike p u) a)=replaceOne i (u,readings n J a) := by
  have rp : Measurable (fun a=>replaceOne i (u,readings n J a)) := by
    apply measurable_pi_iff.mpr; intro j; by_cases eq:j=i
    · subst j; simp only [replaceOne,Function.update_self,readings]; fun_prop
    · simp only [replaceOne,Function.update_of_ne eq,readings,LineGrid.flat]; fun_prop
  have m := measurableSet_eq_fun ((finiteMP J).measurable.comp (rotate_meas n (spike p u))) rp
  exact (ae_map_iff measurable_field.aemeasurable m).mpr (Filter.Eventually.of_forall (one_edge pick u))

def currOne {J:Finset Segment} (i:Atoms J) (f:C(Atoms J→SU2,ℂ)) : C(SU2,C(Triple J,ℂ)) :=
  (f.comp ⟨replaceOne i,replace_cont i⟩).curry
def fromJoint (n:Plane) (J:Finset Segment) : C(Triple J,ℂ) →L[ℂ] GlobalH :=
  (cuspPull n J).toContinuousLinearMap.comp (ContinuousMap.toLp 2 (jointLaw n J) ℂ)

theorem orbitOne {J:Finset Segment} {i:Atoms J} {n:Plane} {p:Point} (pick:Isolates J i n p)
    (f:C(Atoms J→SU2,ℂ)) (u:SU2) :
    U n (spike p u) (finitePull J (embed f))=fromJoint n J (currOne i f u) := by
  let joint:=jointMP n J; let move:=flux_haar n (spike p u)
  have X := ((finiteMP J).comp move).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar _) f)
  have Y := joint.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (jointLaw n J) (currOne i f u))
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (embed f))=Lp.compMeasurePreserving _ _ _
  rw [←Lp.compMeasurePreserving_comp_apply]; apply Lp.ext
  have L:=Lp.coeFn_compMeasurePreserving (embed f) ((finiteMP J).comp move)
  have R:=Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 (jointLaw n J) ℂ (currOne i f u)) joint
  filter_upwards [L,R,X,Y,almost_one pick u] with a ha hb hc hd he
  exact ha.trans (hc.trans ((congrArg f he).trans (hd.symm.trans hb.symm)))

#print axioms one_edge
#print axioms orbitOne
end LQG.Kinematics.Graph.PL.Surface
