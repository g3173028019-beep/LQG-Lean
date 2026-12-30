import LQG.Geometry.OrientedShapeCommutator
/-! Exact Haar-projected coherent readouts for physical collective scalar
face products and any linear combination of signed triple grasps (e.g.
the oriented AL seed), with their ordered squares. Heterogeneous spins
are realized by coherent bundles of 2j constituent slots. -/
namespace LQG.Geometry.CollectiveHaarGrasps
open Lean.Grind
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.MarkedMagneticRead
open LQG.Geometry.SubsetFluxCasimir LQG.Geometry.LabeledMagneticFunctional
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.PhysicalPauliPermutations
open LQG.Geometry.CollectiveMagneticPolynomial LQG.Geometry.CollectiveFluxBrackets
open LQG.Geometry.OrientedShapeCommutator
variable {A R:Type} [DecidableEq A] [CommRing R]

def both (U V:List A) (k:Axis) : Op A R := .comp (fluxExpr U k) (fluxExpr V k)
def dotExpr (U V:List A) : Op A R := .add (.add (both U V .x) (both U V .y)) (both U V .z)
def xyz (U V W:List A) (x y z:Axis) : Op A R := .comp (fluxExpr U x) (.comp (fluxExpr V y) (fluxExpr W z))
def sub (p q:Op A R) : Op A R := .add p (.smul (-1) q)
def triExpr (U V W:List A) : Op A R :=
  sub (sub (sub (.add (.add (xyz U V W .x .y .z) (xyz U V W .y .z .x)) (xyz U V W .z .x .y))
    (xyz U V W .x .z .y)) (xyz U V W .z .y .x)) (xyz U V W .y .x .z)
abbrev Triple (A R:Type) := R×List A×List A×List A
def signedExpr : List (Triple A R)→Op A R
  | []=>.smul 0 .id | (c,U,V,W)::t=>.add (.smul c (triExpr U V W)) (signedExpr t)
def signed (i:R) : List (Triple A R)→Wf A R→Wf A R
  | [],_=>fun _=>0
  | (c,U,V,W)::t,f=>fun s=>c*OrientedShapeCommutator.triple8 i U V W f s+signed i t f s
def containedIn (U g:List A) := ∀p,p∈U→p∈g
def valid (g:List A) (T:Triple A R) := containedIn T.2.1 g ∧ containedIn T.2.2.1 g ∧ containedIn T.2.2.2 g

theorem dot_actual (i:R) (U V:List A) (f:Wf A R) : eval i (dotExpr U V) f=dot4 i U V f := by
  funext s;simp only [dot4,dotExpr,both,eval,actual_axis,piece]
theorem tri_actual (i:R) (U V W:List A) (f:Wf A R) :
    eval i (triExpr U V W) f=OrientedShapeCommutator.triple8 i U V W f := by
  funext s;simp only [OrientedShapeCommutator.triple8,triExpr,sub,xyz,eval,actual_axis,three];grind
theorem sum_actual (i:R) (T:List (Triple A R)) (f:Wf A R) : eval i (signedExpr T) f=signed i T f := by
  induction T with
  | nil=>funext s;simp only [signedExpr,eval,signed];grind
  | cons x t ih=>rcases x with ⟨c,U,V,W⟩;simp only [signedExpr,eval,tri_actual,ih,signed]
theorem dot_supported (g U V:List A) (hU:containedIn U g) (hV:containedIn V g) : supported (R:=R) g (dotExpr U V) := by
  simp [dotExpr,both,supported,supported_axis g U hU,supported_axis g V hV]
theorem tri_supported (g U V W:List A) (hU:containedIn U g) (hV:containedIn V g) (hW:containedIn W g) :
    supported (R:=R) g (triExpr U V W) := by
  simp [triExpr,sub,xyz,supported,supported_axis g U hU,supported_axis g V hV,supported_axis g W hW]
theorem sum_supported (g:List A) (T:List (Triple A R)) (hv:∀x,x∈T→valid g x) : supported g (signedExpr T) := by
  induction T with
  | nil=>trivial
  | cons x t ih=>
    rcases x with ⟨c,U,V,W⟩;have h:=hv _ (.head _)
    exact ⟨tri_supported g U V W h.1 h.2.1 h.2.2,ih (fun x h=>hv x (.tail _ h))⟩

theorem ordered (i:R) (n:Nat) (g:List A) (hd:g.Nodup) (p q:Op A R) (hp:supported g p) (hq:supported g q)
    (u z:A→Spinor R) :
    fullRead n g u (eval i p (eval i q (waveOn g z)))=
    val i q (fun y=>val i p (fun w=>haf bondW n (polars u w g)) y) z :=
  true_hafnian i n g hd (.comp p q) ⟨hp,hq⟩ u z

/-- 4D_AB and 16D_AB². The same-site Pauli factors are not replaced
by independent classical variables. -/
theorem pair_moments (i:R) (n:Nat) (g U V:List A) (hd:g.Nodup)
    (hU:containedIn U g) (hV:containedIn V g) (u z:A→Spinor R) :
    let H:=fun w=>haf bondW n (polars u w g);let E:=dotExpr U V
    fullRead n g u (dot4 i U V (waveOn g z))=val i E H z ∧
    fullRead n g u (dot4 i U V (dot4 i U V (waveOn g z)))=val i E (val i E H) z := by
  have hp:=dot_supported (R:=R) g U V hU hV
  have h:=true_hafnian i n g hd _ hp u z
  have h2:=ordered i n g hd _ _ hp hp u z;rw [dot_actual] at h;rw [dot_actual,dot_actual] at h2
  exact ⟨h,h2⟩

/-- 8Q and 64Q² for any weighted sum of signed triples, on the actual
ordered magnetic action. Mixed terms for triples sharing one, two,
three, or zero constituent labels are included without a disjointness
assumption across the two insertions. Each physical triple itself uses
three distinct legs; signs encode the chosen embedding orientation. -/
theorem signed_moments (i:R) (n:Nat) (g:List A) (hd:g.Nodup)
    (T:List (Triple A R)) (hT:∀x,x∈T→valid g x) (u z:A→Spinor R) :
    let H:=fun w=>haf bondW n (polars u w g);let E:=signedExpr T
    fullRead n g u (signed i T (waveOn g z))=val i E H z ∧
    fullRead n g u (signed i T (signed i T (waveOn g z)))=val i E (val i E H) z := by
  have hp:=sum_supported g T hT
  have h:=true_hafnian i n g hd _ hp u z
  have h2:=ordered i n g hd _ _ hp hp u z;rw [sum_actual] at h;rw [sum_actual,sum_actual] at h2
  exact ⟨h,h2⟩

#print axioms pair_moments
#print axioms signed_moments
end LQG.Geometry.CollectiveHaarGrasps
