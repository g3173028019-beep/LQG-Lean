import LQG.Geometry.RayMultiplicity
import LQG.Geometry.GeneralSpinorGaussNorm
/-! Exact nonzero-projection test. The pair costs are the two real
squares in the Hermitian spinor determinant; there are no oscillatory
cancellations in this expression. A packet need not obey closure for its
Gauss projection to exist and have nonzero norm. -/
namespace LQG.Geometry.CoherentGaussSupport
open Lean.Grind Std
open LQG.Geometry.RayMultiplicity
open LQG.Geometry.CoherentMatchingTensor
open LQG.Geometry.GeneralSpinorGaussNorm
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem sum_pos {A:Type} (s:List A) (f:A→R) (hn:∀a∈s,0≤f a) :
    0≤(s.map f).sum ∧ (0<(s.map f).sum ↔ ∃a∈s,0<f a) := by
  induction s with
  | nil => simp <;> grind
  | cons h t ih =>
    have hh:=hn h (.head _)
    have ht:=ih (fun a ha=>hn a (.tail _ ha))
    simp only [List.map_cons,List.sum_cons]
    constructor
    · grind
    · constructor
      · intro hs
        by_cases hp:0<f h
        · exact ⟨h,.head _,hp⟩
        · have hz:0<(t.map f).sum := by grind
          obtain ⟨a,ha,hp'⟩:=ht.2.mp hz
          exact ⟨a,.tail _ ha,hp'⟩
      · rintro ⟨a,ha,hp⟩
        rcases List.mem_cons.mp ha with rfl|ha
        · grind
        · have ht':=ht.2.mpr ⟨a,ha,hp⟩;grind

theorem proper_mapped {A:Type} (tag:A→Nat) (n:Nat) (p:A) (t:List A) :
    proper (n+1) ((p::t).map tag) ↔
      ∃h∈holesG t,tag p≠tag h.1 ∧ proper n (h.2.map tag) := by
  simp only [List.map_cons,proper,holesG_map,List.mem_map]
  constructor
  · rintro ⟨h,⟨q,hq,rfl⟩,hc,hh⟩
    exact ⟨q,hq,hc,hh⟩
  · rintro ⟨q,hq,hc,hh⟩
    exact ⟨_,⟨q,hq,rfl⟩,hc,hh⟩

theorem weighted_support {A:Type} (b:A→A→R) (tag:A→Nat)
    (hn:∀p q,0≤b p q) (hp:∀p q,0<b p q ↔ tag p≠tag q) (n:Nat) (s:List A) :
    0≤haf b n s ∧ (0<haf b n s ↔ proper n (s.map tag)) := by
  induction n generalizing s with
  | zero =>
    cases s with
    | nil => simp only [haf,List.map_nil,proper];have h:=OrderedRing.zero_lt_one (R:=R);grind
    | cons u v => simp [haf,proper] <;> grind
  | succ n ih =>
    cases s with
    | nil => simp [haf,proper] <;> grind
    | cons p t =>
      let f:=fun (h:A×List A)=>b p h.1*haf b n h.2
      have hnn:∀h∈holesG t,0≤f h := fun h _=>OrderedRing.mul_nonneg (hn p h.1) (ih h.2).1
      have hsum:=sum_pos (holesG t) f hnn
      change 0≤((holesG t).map f).sum ∧ _
      refine ⟨hsum.1,?_⟩
      rw [proper_mapped]
      change 0<((holesG t).map f).sum ↔ _
      rw [hsum.2]
      constructor
      · rintro ⟨h,hm,hf⟩
        have hp0:=hn p h.1;have hr0:=(ih h.2).1
        have hm':=OrderedRing.mul_pos_iff.mp hf
        have both:0<b p h.1 ∧ 0<haf b n h.2 := by grind
        exact ⟨h,hm,(hp _ _).mp both.1,(ih h.2).2.mp both.2⟩
      · rintro ⟨h,hm,hd,hh⟩
        exact ⟨h,hm,OrderedRing.mul_pos ((hp _ _).mpr hd) ((ih h.2).2.mpr hh)⟩

/-- Two complex spinor components as pairs of real scalars. -/
abbrev CSpin (R:Type) := Bool→R×R
def mulRe (a b:R×R) := a.1*b.1-a.2*b.2
def mulIm (a b:R×R) := a.1*b.2+a.2*b.1
def detRe (u v:CSpin R) := mulRe (u false) (v true)-mulRe (u true) (v false)
def detIm (u v:CSpin R) := mulIm (u false) (v true)-mulIm (u true) (v false)
def bracketNorm (u v:CSpin R) := (detRe u v)^2+(detIm u v)^2

theorem norm_nonnegative (u v:CSpin R) : 0≤bracketNorm u v := by
  have a:=OrderedRing.sq_nonneg (a:=detRe u v);have b:=OrderedRing.sq_nonneg (a:=detIm u v)
  unfold bracketNorm;grind
theorem norm_pos_iff (u v:CSpin R) :
    0<bracketNorm u v ↔ ¬(detRe u v=0 ∧ detIm u v=0) := by
  constructor
  · rintro h ⟨a,b⟩;unfold bracketNorm at h;rw [a,b] at h;grind
  · intro h
    have ha:=OrderedRing.sq_nonneg (a:=detRe u v);have hb:=OrderedRing.sq_nonneg (a:=detIm u v)
    by_cases z:detRe u v=0
    · have hn:detIm u v≠0:=fun k=>h ⟨z,k⟩
      have hs:=OrderedRing.sq_pos hn;unfold bracketNorm;grind
    · have hs:=OrderedRing.sq_pos z;unfold bracketNorm;grind

/-- tag enumerates proportional nonzero rays of the chosen spinors (a
classification of the input data, not a Gauss nonvanishing assumption).
Repeated slots give the correct coherent multiplicities 2j per edge. -/
theorem nonvanishing_iff {A:Type} (z:A→CSpin R) (tag:A→Nat)
    (hRay:∀p q,tag p=tag q ↔ detRe (z p) (z q)=0 ∧ detIm (z p) (z q)=0)
    (n:Nat) (s:List A) :
    0<haf (fun p q=>bracketNorm (z p) (z q)) n s ↔
      s.length=n+n ∧ ∀r,(s.map tag).count r≤n := by
  have h:=weighted_support (fun p q=>bracketNorm (z p) (z q)) tag
    (fun p q=>norm_nonnegative (z p) (z q)) (fun p q=>by rw [norm_pos_iff,←hRay]) n s
  simpa [proper_iff] using h.2

#print axioms weighted_support
#print axioms nonvanishing_iff
end LQG.Geometry.CoherentGaussSupport
