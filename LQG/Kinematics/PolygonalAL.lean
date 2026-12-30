import LQG.Kinematics.PolygonalSubdivision
/-! The polygonal AL cylindrical law in R³ is fixed by Haar on elementary
independent spatial intervals plus composition on collinear segments. Each
finite query is reconstructed from a *proved existing* ordered common
refinement; overlap and reversed paths cause no exceptional assumptions.
All local equalities for a competing law need only hold a.s. separately. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL
open MeasureTheory MeasureTheory.Measure
open LQG.Kinematics.Graph.Infinite (edgeLaw)
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false

def accumulate : (n:ℕ) → (Fin n→SU2) → Fin (n+1) → SU2
 | 0,_,_ => 1
 | n+1,u,i => Fin.cases 1 (fun j => u 0 * accumulate n (fun k=>u k.succ) j) i

theorem prefix_quotient (n:ℕ) (f:Fin (n+1)→SU2) (i:Fin (n+1)) :
    accumulate n (Interval.adjacent n f) i=(f 0)⁻¹*f i := by
  induction n with
  | zero => have : i=0 := Fin.ext (by omega); subst i; simp [accumulate]
  | succ n ih =>
    refine Fin.cases (by simp [accumulate]) (fun j => ?_) i
    simp only [accumulate,Fin.cases_succ]
    have eq : (fun k => Interval.adjacent (n+1) f k.succ)=Interval.adjacent n (fun k=>f k.succ) := rfl
    rw [eq,ih]; simp [Interval.adjacent,Interval.transport,mul_assoc]

def word (n : ℕ) (i j : Fin (n+1)) (u : Fin n → SU2) := (accumulate n u i)⁻¹*accumulate n u j

theorem prefix_meas (n : ℕ) (i : Fin (n+1)) : Measurable (fun u=>accumulate n u i) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine Fin.cases measurable_const (fun j=>?_) i
    exact (measurable_pi_apply 0).mul ((ih j).comp (measurable_pi_iff.mpr fun k=>measurable_pi_apply k.succ))

theorem word_on_frames (n : ℕ) (i j : Fin (n+1)) (f:Fin (n+1)→SU2) :
    word n i j (Interval.adjacent n f)=(f i)⁻¹*f j := by simp [word,prefix_quotient,mul_assoc]

def sourceOrd (J : Finset Segment) (s : J) := (points J (key J s)).symm ⟨s.val.1,(end_mem J s).1⟩
def targetOrd (J : Finset Segment) (s : J) := (points J (key J s)).symm ⟨s.val.2,(end_mem J s).2⟩
theorem source_pt (J : Finset Segment) (s : J) : (canonicalGrid J).site (key J s) (sourceOrd J s)=s.val.1 :=
  congrArg Subtype.val ((points J (key J s)).apply_symm_apply _)
theorem target_pt (J : Finset Segment) (s : J) : (canonicalGrid J).site (key J s) (targetOrd J s)=s.val.2 :=
  congrArg Subtype.val ((points J (key J s)).apply_symm_apply _)

abbrev AtomArray (J : Finset Segment) := (k : lines J) → Fin (length J k)→SU2
def atomLaw (J : Finset Segment) : Measure (AtomArray J) := infinitePi fun k=>edgeLaw (Fin (length J k))
def reconstruct (J : Finset Segment) (a : AtomArray J) (s : J) :=
  word _ (sourceOrd J s) (targetOrd J s) (a (key J s))
theorem measurable_reconstruct (J : Finset Segment) : Measurable (reconstruct J) :=
  measurable_pi_iff.mpr (fun s => ((prefix_meas _ (sourceOrd J s)).inv.mul (prefix_meas _ (targetOrd J s))).comp (measurable_pi_apply _))

/-- Composition including retracings, with no uncountable intersection of events. -/
def CollinearLaw (ν : Measure (Segment→SU2)) := ∀ r s x y z : Point,
  x∈carrier r s → y∈carrier r s → z∈carrier r s → ∀ᵐ a ∂ν, a (x,y)*a (y,z)=a (x,z)

theorem points_join (a:Frames) {r s x y z : Point} (hx:x∈carrier r s) (hy:y∈carrier r s) (hz:z∈carrier r s) :
    field a (x,y)*field a (y,z)=field a (x,z) := by
  by_cases h : x=z
  · subst z; rw [flip a x y,unit,mul_inv_cancel]
  · have eq := carrier_selected (L:=carrier r s) rfl hx hz h
    exact join a _ _ _ (eq.symm ▸ hy)

theorem law_collinear : CollinearLaw law := by
  intro r s x y z hx hy hz
  let S := {a : Segment→SU2 | a (x,y)*a (y,z)=a (x,z)}
  have m (t : Segment) : Measurable (fun a : Segment→SU2 => a t) := measurable_pi_apply t
  have ms : MeasurableSet S := measurableSet_eq_fun ((m (x,y)).mul (m (y,z))) (m (x,z))
  change ∀ᵐ a ∂(edgeLaw Flag).map field, a∈S
  apply (ae_map_iff measurable_field.aemeasurable ms).2
  exact Filter.Eventually.of_forall (fun a=>points_join a hx hy hz)

theorem ratios (ν : Measure (Segment→SU2)) (H:CollinearLaw ν) (J : Finset Segment) : ∀ᵐ a ∂ν,
    ∀ k : lines J, ∀ i j : Fin (length J k+1),
    a ((canonicalGrid J).site k i,(canonicalGrid J).site k j) =
    (a ((canonicalGrid J).site k 0,(canonicalGrid J).site k i))⁻¹ * a ((canonicalGrid J).site k 0,(canonicalGrid J).site k j) := by
  apply ae_all_iff.mpr; intro k; apply ae_all_iff.mpr; intro i; apply ae_all_iff.mpr; intro j
  obtain ⟨s,_,hs⟩ := valid_line J k
  have mem (t : Fin (length J k+1)) : (canonicalGrid J).site k t ∈ carrier s.1 s.2 :=
    hs.symm ▸ vertices_in J k (points J k t).property
  filter_upwards [H _ _ _ _ _ (mem 0) (mem i) (mem j)] with a ha
  have cancel {p q t : SU2} (hh:p*q=t) : q=p⁻¹*t := by rw [←hh,inv_mul_cancel_left]
  exact cancel ha

theorem pointwise_reconstruct (ν : Measure (Segment→SU2)) (H:CollinearLaw ν) (J : Finset Segment) :
    J.restrict =ᵐ[ν] reconstruct J ∘ (canonicalGrid J).readGrid := by
  filter_upwards [ratios ν H J] with a h; funext s
  let k := key J s
  let f (t : Fin (length J k+1)) := a ((canonicalGrid J).site k 0,(canonicalGrid J).site k t)
  have grid : (canonicalGrid J).readGrid a k=Interval.adjacent (length J k) f := by
    funext i; exact h k i.castSucc i.succ
  change a s.val = word _ (sourceOrd J s) (targetOrd J s) ((canonicalGrid J).readGrid a k)
  rw [grid,word_on_frames]; change _ = (a (_, (canonicalGrid J).site k (sourceOrd J s)))⁻¹ * a (_, (canonicalGrid J).site k (targetOrd J s))
  have e := h k (sourceOrd J s) (targetOrd J s)
  dsimp only [k] at e ⊢; rw [source_pt,target_pt] at e ⊢; exact e

theorem joint_from_atoms (J : Finset Segment) : law.map J.restrict = (atomLaw J).map (reconstruct J) := by
  have hg := (canonicalGrid J).independent_increments
  rw [Measure.map_congr (pointwise_reconstruct law law_collinear J),← Measure.map_map (measurable_reconstruct J) hg.measurable]
  exact congrArg (fun μ : Measure (AtomArray J) => μ.map (reconstruct J)) hg.map_eq

/-- Uniqueness using only interval-Haar observable data and geometric
composition. The observer is not asked to know the auxiliary frame law. -/
theorem unique_AL (ν : Measure (Segment→SU2)) (H : CollinearLaw ν)
    (ha : ∀ J, MeasurePreserving (canonicalGrid J).readGrid ν (atomLaw J)) : ν=law := by
  apply unique_polygonal; intro J
  rw [← (cylinders J).map_eq,joint_from_atoms,Measure.map_congr (pointwise_reconstruct ν H J),
    ← Measure.map_map (measurable_reconstruct J) (ha J).measurable]
  exact congrArg (fun μ : Measure (AtomArray J) => μ.map (reconstruct J)) (ha J).map_eq

#print axioms pointwise_reconstruct
#print axioms joint_from_atoms
#print axioms unique_AL
end LQG.Kinematics.Graph.PL
