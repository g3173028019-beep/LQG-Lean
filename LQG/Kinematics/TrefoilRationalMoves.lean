import LQG.Kinematics.TrefoilRationalPhaseCharts
/-! All coordinates of the knot chart, and its spatial zero-set test
evaluated on any everywhere-rational path, are honest univariate rational
functions with no exceptional denominator. This gives the transfer needed
for actual graph refinements after rational ambient coordinate changes. -/
namespace LQG.Kinematics.Trefoil
universe u
open Lean.Grind RationalContacts
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def RZ (a:R→Z R):Prop:=Rational (fun t=>(a t).re) ∧ Rational (fun t=>(a t).im)
def RS (p:R→Space R):Prop:=Rational (fun t=>(p t).1) ∧ Rational (fun t=>(p t).2.1) ∧ Rational (fun t=>(p t).2.2)
namespace RZ
theorem prod {a b:R→Z R} (p:RZ a) (q:RZ b):RZ (fun t=>(a t).mul (b t)):=
  ⟨(p.1.mul q.1).sub (p.2.mul q.2),(p.1.mul q.2).add (p.2.mul q.1)⟩
theorem scaled {a:R→Z R} {s:R→R} (h:Rational s) (p:RZ a):RZ (fun t=>Z.scale (s t) (a t)):=
  ⟨h.mul p.1,h.mul p.2⟩
theorem normed {a:R→Z R} (p:RZ a):Rational (fun t=>(a t).norm):=(p.1.mul p.1).add (p.2.mul p.2)
end RZ
private theorem K (v:R):Rational (fun _:R=>v):=Rational.const v (by grind)
theorem knot_rational {l r:R} (h:Radii l r) {f:R→Phase R} (P:rationalPhase f):
    RS (fun t=>knot l r (f t)):=by
  have p:RZ (fun t=>(f t).val):=P
  have s:RZ (fun t=>(square (f t)).val):=p.prod p
  have c:RZ (fun t=>(cube (f t)).val):=s.prod p
  have a:RZ (fun t=>(lift l r (f t)).1):=RZ.scaled (K l) c
  have b:RZ (fun t=>(lift l r (f t)).2):=RZ.scaled (K r) s
  have d:Rational (fun t:R=>(1-(lift l r (f t)).2.im)⁻¹):=
    ((K 1).sub b.2).inv (fun t=>by have z:=lift_not_pole h (f t);grind)
  exact ⟨d.mul a.1,d.mul a.2,d.mul b.1⟩
theorem cut_rational (l r:R) {g:R→Space R} (p:RS g):Rational (fun t=>cut l r (g t)):=by
  have n:Rational (fun t=>spatialNorm (g t)):=((p.1.mul p.1).add (p.2.1.mul p.2.1)).add (p.2.2.mul p.2.2)
  have d:Rational (fun t=>(den (g t))⁻¹):=((K 1).add n).inv (fun t=>by change den (g t)≠0;have h:=positive_den (g t);grind)
  have z:RZ (fun t=>znum (g t)):=⟨(K 2).mul p.1,(K 2).mul p.2.1⟩
  have w:RZ (fun t=>wnum (g t)):=⟨(K 2).mul p.2.2,n.sub (K 1)⟩
  have A:RZ (fun t=>(decode l r (g t)).1):=RZ.scaled (K l⁻¹) (RZ.scaled d z)
  have B:RZ (fun t=>(decode l r (g t)).2):=RZ.scaled (K r⁻¹) (RZ.scaled d w)
  have f:=A.normed.sub (K 1);have g':=B.normed.sub (K 1)
  have u:=A.prod A;have v:=(B.prod B).prod B
  have j:=u.1.sub v.1;have k:=u.2.sub v.2
  exact (((f.mul f).add (g'.mul g')).add (j.mul j)).add (k.mul k)

structure CompactModel (R:Type u) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    extends Carrier R (Space R) where
  rational_charts:∀i,RS (chart i)
  rational_cut:∀{f:R→Space R},RS f→Rational (fun t=>cut (f t))
def compactTrefoil {l r:R} (h:Radii l r):CompactModel R where
  cut:=cut l r
  chart i t:=knot l r (entry i t)
  missed i:=knot l r (excluded i)
  distinct:=fun e=>distinct_excluded (embedded h e)
  belongs i t:=(cut_iff ..).mpr ((exact_support h _).mpr ⟨entry i t,rfl⟩)
  covered i p hx:=by
    obtain ⟨q,rfl⟩:=(exact_support h _).mp ((cut_iff ..).mp hx)
    rcases chart_covers i q with e|⟨t,e⟩
    · exact .inl (congrArg _ e)
    · exact .inr ⟨t,congrArg _ e⟩
  rational_charts i:=knot_rational h (entry_rational i)
  rational_cut:=cut_rational l r
theorem models_compatible (A B:CompactModel R):Compatible A.toCarrier B.toCarrier:=
  fun i=>B.rational_cut (A.rational_charts i)

def IsMove (F:Space R→Space R):Prop:=∀{f:R→Space R},RS f→RS (fun t=>F (f t))
def moved (A:CompactModel R) (F G:Space R→Space R) (l:∀p,G (F p)=p) (r:∀p,F (G p)=p)
    (f:IsMove F) (g:IsMove G):CompactModel R where
  cut p:=A.cut (G p)
  chart i t:=F (A.chart i t)
  missed i:=F (A.missed i)
  distinct:=fun e=>A.distinct (by have z:=congrArg G e;simpa only [l] using z)
  belongs i t:=by rw [l];exact A.belongs i t
  covered i p h:=by
    rcases A.covered i (G p) h with e|⟨t,e⟩
    · exact .inl ((r p).symm.trans (congrArg F e))
    · exact .inr ⟨t,(congrArg F e).trans (r p)⟩
  rational_charts i:=f (A.rational_charts i)
  rational_cut h:=A.rational_cut (g h)
theorem finite_spatial_graph (A B:CompactModel R):
    (∀p,A.cut p=0 ↔ B.cut p=0) ∨ ∃sites:List (Space R),∀p,A.cut p=0→B.cut p=0→p∈sites:=
  same_or_finite A.toCarrier B.toCarrier (models_compatible A B) (models_compatible B A)
#print axioms compactTrefoil
#print axioms moved
#print axioms finite_spatial_graph
end LQG.Kinematics.Trefoil
