import LQG.Kinematics.PhysicalClosedCarrierGluing
/-! Eliminate every physical point gauge independently. Once auxiliary carrier
rotations are chosen, the value of the physical gauge at a point is forced by
any incident leg. The only constraints are equality of these prescriptions at
actual shared points. No graph finiteness, enumeration, analytic coordinates,
or projective-limit claim is needed. -/
namespace LQG.Kinematics.ClosedCarrier.Gluing
universe u v w z
open Laws
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
variable {C:Type v} {P:Type w} (S:Atlas.{v,w,z} C P)
def atGauge (A B:Coordinates S G) (k:C→G) (c:C) (i:S.Phase c):G:=
  (B.leg c i)⁻¹*k c*A.leg c i
def Matching (A B:Coordinates S G) (k:C→G):Prop:=
  ∀c i d j,S.embed c i=S.embed d j→atGauge S A B k c i=atGauge S A B k d j
theorem incidence_iff_matching (A B:Coordinates S G):
    Incidence S A B ↔ ∃k:C→G,(∀c,B.cycle c=k c*A.cycle c*(k c)⁻¹) ∧ Matching S A B k:=by
  constructor
  · rintro ⟨k,g,loops,legs⟩
    have eq (c:C) (i:S.Phase c):atGauge S A B k c i=g (S.embed c i):=by
      unfold atGauge;rw [legs]
      simp only [inv_mul,inv_inv,assoc,inv_left,inverseL,unitR]
    exact ⟨k,loops,fun c i d j x=>by rw [eq,eq,x]⟩
  · rintro ⟨k,loops,matchAt⟩
    let evaluate (i:Sigma S.Phase):=S.embed i.1 i.2
    let val (i:Sigma S.Phase):=atGauge S A B k i.1 i.2
    classical
    let g (p:P):G:=if h:∃i,evaluate i=p then val (Classical.choose h) else 1
    have gAt (c:C) (i:S.Phase c):g (S.embed c i)=atGauge S A B k c i:=by
      have w:∃j,evaluate j=S.embed c i:=⟨⟨c,i⟩,rfl⟩
      simp only [g,dif_pos w,val]
      exact matchAt _ _ c i (Classical.choose_spec w)
    refine ⟨k,g,loops,?_⟩;intro c i
    rw [gAt,atGauge]
    simp only [inv_mul,inv_inv,assoc,inv_right]
theorem fields_iff_matching (b:∀c,S.Phase c) (A B:Fields (G:=G) S):
    Spatial S A B ↔ ∃k:C→G,(∀c,(B c).monodromy (b c)=k c*(A c).monodromy (b c)*(k c)⁻¹)
      ∧ Matching S (recover S b A) (recover S b B) k:=by
  have compare: Spatial S A B ↔ Spatial S (read S (recover S b A)) (read S (recover S b B)):=by
    unfold Spatial;simp only [recover_field]
  exact (compare.trans (actual_quotient S b ..)).trans (incidence_iff_matching S ..)
#print axioms incidence_iff_matching
#print axioms fields_iff_matching
end LQG.Kinematics.ClosedCarrier.Gluing
