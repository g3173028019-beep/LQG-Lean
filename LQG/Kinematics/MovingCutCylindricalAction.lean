import LQG.Kinematics.MovingCutDecomposition
/-! With moving seams the full germ spatial group preserves the true
finite continuous cylinder algebra, not merely its L² completion.
Its action is a homeomorphism of the compact generalized-connection
seed space and fixes the actual flat connection. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter MeasureTheory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
def FiniteCoords {α:Type*} (f:Pin.Seed→α):Prop:=∃J:Finset Pin.Flag,∀z w:Pin.Seed,(∀i∈J,z i=w i)→f z=f w
theorem finite_const {α:Type*} (v:α):FiniteCoords (fun _:Pin.Seed=>v):=⟨∅,fun _ _ _=>rfl⟩
theorem finite_pair {α β γ:Type*} {f:Pin.Seed→α} {g:Pin.Seed→β} (k:α→β→γ) (h:FiniteCoords f) (j:FiniteCoords g):
    FiniteCoords (fun z=>k (f z) (g z)):=by
  obtain ⟨A,ha⟩:=h;obtain ⟨B,hb⟩:=j;refine ⟨A∪B,?_⟩;intro z w eq
  exact congrArg₂ k (ha z w (fun i hi=>eq i (Finset.mem_union_left _ hi))) (hb z w (fun i hi=>eq i (Finset.mem_union_right _ hi)))
theorem endpoint_finite (c:Track) (t:ℝ):FiniteCoords (fun z=>Pin.atParam z c t):=by
  by_cases e:t=0
  · subst t;simpa only [Pin.at_zero] using finite_const (1:SU2)
  · refine ⟨{(c,⟨t,e⟩)},fun z w eq=>?_⟩;simp only [Pin.atParam,dite_eq_right e];exact eq _ (Finset.mem_singleton_self _)
theorem endpoint_cts (c:Track) (t:ℝ):Continuous (fun z=>Pin.atParam z c t):=by
  by_cases e:t=0
  · subst t;simpa only [Pin.at_zero] using (continuous_const:Continuous (fun _:Pin.Seed=>(1:SU2)))
  · simp only [Pin.atParam,dite_eq_right e];exact continuous_apply _
theorem endpoint_flat (c:Track) (t:ℝ):Pin.atParam 1 c t=1:=by by_cases e:t=0 <;> simp [Pin.atParam,e]
theorem Chain.regular {F:Point→Point} {c:Track} {s t:ℝ} (p:Chain F c s t):
    FiniteCoords p.hol ∧ Continuous p.hol ∧ p.hol 1=1:=by
  induction p with
  | nil=>exact ⟨finite_const _,continuous_const,rfl⟩
  | arc d im=>
    exact ⟨finite_pair (fun x y:SU2=>x⁻¹*y) (endpoint_finite d _) (endpoint_finite d _),
      (endpoint_cts d _).inv.mul (endpoint_cts d _),by simp [Chain.hol,rel,endpoint_flat]⟩
  | join l r hl hr=>exact ⟨finite_pair (·*·) hl.1 hr.1,hl.2.1.mul hr.2.1,by simp [Chain.hol,hl.2.2,hr.2.2]⟩
  | reverse p hp=>
    obtain ⟨A,hA⟩:=hp.1
    exact ⟨⟨A,fun z w eq=>congrArg Inv.inv (hA z w eq)⟩,hp.2.1.inv,by simp [Chain.hol,hp.2.2]⟩
theorem site_route (F:spatial) (i:Pin.Flag):(fun z=>T F z i)=(route F i.1 0 i.2.val).hol:=by
  funext z;have h:=(route F i.1 0 i.2.val).exact_hol F.val (T F) (local_T F) z
  simpa only [rel,Pin.at_zero,Pin.at_ne,inv_one,one_mul] using h.symm
theorem finite_pullback {α:Type*} (F:spatial) {f:Pin.Seed→α} (h:FiniteCoords f):FiniteCoords (f ∘ T F):=by
  obtain ⟨I,hI⟩:=h
  have h (i:Pin.Flag):FiniteCoords (fun z=>T F z i):=by rw [site_route];exact (Chain.regular _).1
  choose D hd using h
  refine ⟨I.biUnion D,?_⟩;intro z w eq;apply hI;intro i hi;apply hd i z w;intro j hj;exact eq j (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)
theorem continuous_T (F:spatial):Continuous (T F):=by
  apply continuous_pi;intro i;rw [site_route];exact (Chain.regular _).2.1
theorem flat_fixed (F:spatial):T F 1=1:=by
  funext i;exact (congrFun (site_route F i) 1).trans (Chain.regular _).2.2
theorem flat_gauge (F:spatial) (g:Point→SU2):T F (ArcDiff.localGauge g 1)=ArcDiff.localGauge (g ∘ F.val) 1:=by rw [spatial_gauge,flat_fixed]
def connectionHomeo (F:spatial):Pin.Seed≃ₜPin.Seed where
  toFun:=T F
  invFun:=T F⁻¹
  left_inv z:=by rw [T_mul,mul_inv_cancel,T_one]
  right_inv z:=by rw [T_mul,inv_mul_cancel,T_one]
  continuous_toFun:=continuous_T F
  continuous_invFun:=continuous_T F⁻¹
#print axioms finite_pullback
#print axioms connectionHomeo
#print axioms flat_gauge
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
