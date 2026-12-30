import LQG.Kinematics.MovingCutCylindricalAction
/-! Actual finite continuous cylinder vectors admit a unique continuous
representative on the independently normalized compact pin coordinates.
This defines evaluation at flat holonomy on honest AL equivalence classes,
without ever evaluating an arbitrary L² representative at one point. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter MeasureTheory MeasureTheory.Measure
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
instance pin_full_support:IsOpenPosMeasure Pin.NZLaw where
  open_pos S isOpen ne:=by
    obtain ⟨p,hp⟩:=ne;obtain ⟨I,v,open_at,sub⟩:=isOpen_pi_iff.mp isOpen p hp
    have h:0<Pin.NZLaw ((I:Set Pin.Flag).pi v):=by
      rw [show Pin.NZLaw ((I:Set Pin.Flag).pi v)=∏i∈I,H (v i) from
        infinitePi_pi (fun _:Pin.Flag=>H) (fun i hi=>(open_at i hi).1.measurableSet)]
      exact (Finset.prod_ne_zero_iff.mpr (fun i hi=>(open_at i hi).1.measure_ne_zero H ⟨p i,(open_at i hi).2⟩)).bot_lt
    exact (lt_of_lt_of_le h (measure_mono sub)).ne'
def HasRep (u:Hilbert) (f:Pin.Seed→ℂ):Prop:=Continuous f ∧ FiniteCoords f ∧ ⇑(Pin.view u)=ᵐ[Pin.NZLaw] f
theorem rep_unique {u:Hilbert} {f g:Pin.Seed→ℂ} (a:HasRep u f) (b:HasRep u g):f=g:=
  eq_of_ae_eq (μ:=Pin.NZLaw) (a.2.2.symm.trans b.2.2) a.1 b.1
theorem rep_zero:HasRep 0 0:=by
  refine ⟨continuous_const,finite_const _,?_⟩;rw [map_zero];exact Lp.coeFn_zero ℂ 2 Pin.NZLaw
theorem rep_add {u v:Hilbert} {f g:Pin.Seed→ℂ} (a:HasRep u f) (b:HasRep v g):HasRep (u+v) (f+g):=by
  refine ⟨a.1.add b.1,finite_pair (·+·) a.2.1 b.2.1,?_⟩
  rw [map_add];filter_upwards [Lp.coeFn_add (Pin.view u) (Pin.view v),a.2.2,b.2.2] with z h h₁ h₂
  exact h.trans (congrArg₂ (·+·) h₁ h₂)
theorem rep_smul {u:Hilbert} {f:Pin.Seed→ℂ} (a:HasRep u f) (c:ℂ):HasRep (c•u) (c•f):=by
  obtain ⟨I,hi⟩:=a.2.1;refine ⟨continuous_const.smul a.1,⟨I,fun z w eq=>congrArg (c • ·) (hi z w eq)⟩,?_⟩
  rw [map_smul];filter_upwards [Lp.coeFn_smul c (Pin.view u),a.2.2] with z h k;exact h.trans (congrArg (c • ·) k)
def tests:Submodule ℂ Hilbert where
  carrier:={u|∃f,HasRep u f}
  zero_mem':=⟨_,rep_zero⟩
  add_mem' a b:=⟨_,rep_add a.choose_spec b.choose_spec⟩
  smul_mem' c _ a:=⟨_,rep_smul a.choose_spec c⟩
def eval (u:tests):Pin.Seed→ℂ:=u.property.choose
theorem eval_rep (u:tests):HasRep u.val (eval u):=u.property.choose_spec
def flat:tests→ₗ[ℂ]ℂ where
  toFun v:=eval v 1
  map_add' a b:=congrFun (rep_unique (eval_rep (a+b)) (rep_add (eval_rep a) (eval_rep b))) 1
  map_smul' c a:=congrFun (rep_unique (eval_rep (c•a)) (rep_smul (eval_rep a) c)) 1
theorem rep_pull (F:spatial) {u:Hilbert} {f:Pin.Seed→ℂ} (h:HasRep u f):HasRep (U F u) (f ∘ T F):=by
  refine ⟨h.1.comp (continuous_T F),finite_pullback F h.2.1,?_⟩;rw [natural]
  exact (Lp.coeFn_compMeasurePreserving (Pin.view u) (seedLaw F)).trans ((seedLaw F).quasiMeasurePreserving.ae_eq_comp h.2.2)
def testUnit (F:spatial):tests→ₗ[ℂ]tests where
  toFun a:=⟨U F a.val,_,rep_pull F (eval_rep a)⟩
  map_add' a b:=Subtype.ext (map_add (U F) a.val b.val)
  map_smul' c a:=Subtype.ext (map_smul (U F) c a.val)
theorem flat_invariant (F:spatial) (v:tests):flat (testUnit F v)=flat v:=by
  change eval (testUnit F v) 1=eval v 1
  rw [rep_unique (eval_rep (testUnit F v)) (rep_pull F (eval_rep v))];simp only [Function.comp_apply,flat_fixed]
#print axioms pin_full_support
#print axioms flat
#print axioms flat_invariant
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
