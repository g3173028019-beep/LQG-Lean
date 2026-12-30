import LQG.Geometry.CoherentGaussSupport
/-! From an actual complex bra/ket matrix contraction to a real nonnegative
quantity. R included in C and i²=-1 suffice; no Hilbert-space positivity
or nonvanishing is smuggled in as a packet hypothesis. -/
namespace LQG.Geometry.HermitianSpinorCriterion
open Lean.Grind Std
open LQG.Geometry.CoherentMatchingTensor
open LQG.Geometry.GeneralSpinorGaussNorm
open LQG.Geometry.CoherentGaussSupport
variable {R C:Type} [CommRing R] [CommRing C]

/-- The usual real inclusion into its complexification; only these elementary
algebraic laws matter here. -/
structure Inclusion (R C:Type) [CommRing R] [CommRing C] where
  f:R→C
  injective:Function.Injective f
  zero:f 0=0
  one:f 1=1
  add:∀x y,f (x+y)=f x+f y
  mul:∀x y,f (x*y)=f x*f y

theorem inc_sub (e:Inclusion R C) (a b:R) : e.f (a-b)=e.f a-e.f b := by
  have h:(a-b)+b=a := by grind
  have h':=congrArg e.f h;rw [e.add] at h';grind
theorem inc_sq (e:Inclusion R C) (a:R) : e.f (a^2)=e.f a*e.f a := by
  rw [show a^2=a*a by grind,e.mul]

def decode (e:Inclusion R C) (i:C) (z:CSpin R) : Spinor C :=
  fun b=>e.f (z b).1+i*e.f (z b).2
theorem bracket_decode (e:Inclusion R C) (i:C) (hi:i*i= -1) (u v:CSpin R) :
    bracket (decode e i u) (decode e i v)=e.f (detRe u v)+i*e.f (detIm u v) := by
  simp [decode,bracket,detRe,detIm,mulRe,mulIm,inc_sub,e.mul,e.add]
  grind

theorem squared_bracket (e:Inclusion R C) (i:C) (hi:i*i= -1) (u v:CSpin R) :
    bracket (decode e (-i) u) (decode e (-i) v)*bracket (decode e i u) (decode e i v)
      =e.f (bracketNorm u v) := by
  have hmi:(-i)*(-i)= -1 := by grind
  rw [bracket_decode _ _ hmi,bracket_decode _ _ hi]
  simp only [bracketNorm,e.add,inc_sq];grind

theorem inc_sum (e:Inclusion R C) (v:List R) : e.f v.sum=(v.map e.f).sum := by
  induction v with
  | nil => exact e.zero
  | cons p t ih => simp [e.add,ih]

theorem inc_haf {A:Type} (e:Inclusion R C) (b:A→A→R) (n:Nat) (v:List A) :
    e.f (haf b n v)=haf (fun p q=>e.f (b p q)) n v := by
  induction n generalizing v with
  | zero => cases v <;> simp [haf,e.zero,e.one]
  | succ n ih =>
    cases v with
    | nil => exact e.zero
    | cons h t => simp only [haf,inc_sum,List.map_map,Function.comp_def,e.mul,ih]

def polarizedSites (e:Inclusion R C) (i:C) (s:List (CSpin R)) :=
  s.map (fun z=>tensor (decode e (-i) z) (decode e i z))

/-- The complete unnormalized magnetic Gauss probability is exactly the
real pairing norm, not just a function with the same zeros. -/
theorem complex_norm (e:Inclusion R C) (i:C) (hi:i*i= -1) (n:Nat) (s:List (CSpin R)) :
    magneticElement n [] (polarizedSites e i s)=e.f (haf bracketNorm n s) := by
  have h:=arbitrary_spinor_element n (s.map (fun z=>(decode e (-i) z,decode e i z)))
  simp only [List.map_map,Function.comp_def,haf_map,squared_bracket e i hi] at h
  rw [inc_haf]
  exact h

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-- Full R-to-C nonvanishing criterion for normalized or unnormalized
nonzero input spinors. Grouping m_i copies realizes spin j_i=m_i/2.
If rays coincide their multiplicities must be added before comparison. -/
theorem full_criterion {A:Type} (e:Inclusion R C) (i:C) (hi:i*i= -1)
    (z:A→CSpin R) (tag:A→Nat)
    (hRay:∀p q,tag p=tag q ↔ detRe (z p) (z q)=0 ∧ detIm (z p) (z q)=0)
    (n:Nat) (s:List A) :
    magneticElement n [] (polarizedSites e i (s.map z))≠0 ↔
      s.length=n+n ∧ ∀r,(s.map tag).count r≤n := by
  rw [complex_norm _ _ hi,haf_map]
  let w:=haf (fun p q=>bracketNorm (z p) (z q)) n s
  have hp:=nonvanishing_iff z tag hRay n s
  have hn:=weighted_support (fun p q=>bracketNorm (z p) (z q)) tag
    (fun p q=>norm_nonnegative (z p) (z q)) (fun p q=>by rw [norm_pos_iff,←hRay]) n s
  have hw:0≤w:=hn.1
  change e.f w≠0 ↔ _
  have he:e.f w=0 ↔ w=0 := by
    constructor
    · intro h;exact e.injective (h.trans e.zero.symm)
    · rintro hh;rw [hh,e.zero]
  change (0<w ↔ _) at hp
  rw [←hp];grind

#print axioms complex_norm
#print axioms full_criterion
end LQG.Geometry.HermitianSpinorCriterion
