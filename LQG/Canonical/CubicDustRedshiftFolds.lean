import Std

namespace LQG.Canonical.CubicDustRedshiftFolds

/-- A real-parameter light readout which has the intermediate-value property
and n disjoint strict sign brackets has n ORDERED, hence distinct, source
locations. This form does not postulate differentiability or simple zeros;
X and Y can be the actual reals without importing a separate topology stack. -/
theorem orderedEmitters {X Y : Type} {n : Nat} (before : X → X → Prop)
    (below : Y → Y → Prop) (trans : ∀ {a b c}, before a b → before b c → before a c)
    (readout : X → Y) (target : Y)
    (cross : ∀ a b, before a b → below (readout a) target → below target (readout b) →
      ∃ x, before a x ∧ before x b ∧ readout x=target)
    (left right : Fin n → X)
    (br : ∀ i, before (left i) (right i) ∧
      below (readout (left i)) target ∧ below target (readout (right i)))
    (apart : ∀ i j : Fin n, i.val<j.val → before (right i) (left j)) :
    ∃ g : Fin n → X, (∀ i, readout (g i)=target) ∧
      (∀ i j : Fin n, i.val<j.val → before (g i) (g j)) := by
  classical
  have h : ∀ i : Fin n, ∃ x, before (left i) x ∧ before x (right i) ∧ readout x=target :=
    fun i => cross _ _ (br i).1 (br i).2.1 (br i).2.2
  let g : Fin n → X := fun i => Classical.choose (h i)
  have hp (i : Fin n) : before (left i) (g i) ∧ before (g i) (right i) ∧ readout (g i)=target :=
    Classical.choose_spec (h i)
  exact ⟨g,fun i => (hp i).2.2,fun i j hij => trans (hp i).2.1 (trans (apart i j hij) (hp j).1)⟩

/-- A bound on the normal variation and residual controls the sign at
the actual alternating Doppler extrema; no bound on a derivative of the
small residual is needed to count source depths. -/
theorem robustBrackets (d a e r : Rat) (ha : 0<a)
    (dlo : -a/4<d) (dhi : d<a/4) (elo : -a/4<e) (ehi : e<a/4) :
    r+d-a+e<r ∧ r<r+d+a+e := by grind

/-- Proper-number flux across a null cone per normal flight-time
interval: the affine tangent normalization E drops out exactly. -/
theorem affineFreeCount (rho W E dotv areaSq : Rat) (he : E≠0) :
    rho*areaSq*(W*E*(1-dotv))/E=rho*W*areaSq*(1-dotv) := by grind

/-- A regular homogeneous comparison with a strictly increasing optical
readout cannot have two ordered events at the same spectroscopic redshift. -/
theorem homogeneousUnique (a b : Rat) (readout : Rat → Rat)
    (hm : ∀ x y, x<y → readout x<readout y) (h : readout a=readout b) : a=b := by
  have h1 : ¬a<b := fun l => (by have := hm _ _ l; grind)
  have h2 : ¬b<a := fun l => (by have := hm _ _ l; grind)
  grind

/-- The conditional linearized distance S at a vanishing spectroscopic
bin obeys D*S=-A*sin(theta); the uniform phase variance is one half. -/
theorem distanceVariance (D A moment scaledVariance : Rat)
    (hs : 2*moment=1) (hv : D^2*scaledVariance=A^2*moment) :
    2*D^2*scaledVariance=A^2 := by
  calc
    _=2*(D^2*scaledVariance) := by grind
    _=A^2*(2*moment) := by rw [hv]; grind
    _=_ := by rw [hs]; grind

end LQG.Canonical.CubicDustRedshiftFolds
