import LQG.Kinematics.PhysicalSharedVertexDescent
import LQG.Kinematics.TwoCrossingLensDictionary
/-! On TWO whole closed carriers which intersect at exactly u and v, the marked
two-site quotient is already the full spatial Gauss quotient, regardless of
how many (possibly uncountably many) additional private phases are present.
The extra lens loop is an actual holonomy through both carriers. -/
namespace LQG.Kinematics.ClosedCarrier.Gluing.Lens
universe u w z
open Laws
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
variable {P:Type w} {S:Atlas.{0,w,z} Bool P}
structure MeetsTwice (S:Atlas.{0,w,z} Bool P) where
  u:(i:Bool)→S.Phase i
  v:(i:Bool)→S.Phase i
  private_point:∀i x y,S.embed i x=S.embed i y→x=y
  shared_u:S.embed false (u false)=S.embed true (u true)
  shared_v:S.embed false (v false)=S.embed true (v true)
  distinct:S.embed false (u false)≠S.embed false (v false)
  no_other:∀x y,S.embed false x=S.embed true y→
    (x=u false ∧ y=u true) ∨ (x=v false ∧ y=v true)
namespace MeetsTwice
variable (T:MeetsTwice S)
def sample (A:Fields (G:=G) S):Pair G:=
  ⟨fun c=>(A c).monodromy (T.u c),fun c=>(A c).frame (T.u c) (T.v c)⟩

theorem full_iff_marked (A B:Fields (G:=G) S):
    Spatial S A B ↔ Spatial support (read support (slots (T.sample A)))
      (read support (slots (T.sample B))):=by
  let X:=recover S T.u A
  let Y:=recover S T.u B
  let U:=slots (T.sample A)
  let V:=slots (T.sample B)
  have at_u (k:Bool→G) (i:Bool):atGauge S X Y k i (T.u i)=k i:=by
    change ((B i).hol (T.u i) (T.u i) 0)⁻¹*k i*(A i).hol (T.u i) (T.u i) 0=_
    rw [(A i).unit,(B i).unit,inv_unit,unitL,unitR]
  have mark_u (k:Bool→G) (i:Bool):atGauge support U V k i false=k i:=by
    change (1:G)⁻¹*k i*1=_;rw [inv_unit,unitL,unitR]
  have at_v (k:Bool→G) (i:Bool):atGauge S X Y k i (T.v i)=atGauge support U V k i true:=rfl
  rw [fields_iff_matching S T.u,actual_quotient support (fun _=>false),incidence_iff_matching]
  constructor
  · rintro ⟨k,cycles,coh⟩
    refine ⟨k,cycles,?_⟩
    intro i p j q eq
    change p=q at eq;subst q
    change atGauge support U V k i p=atGauge support U V k j p
    have us:k false=k true:=by rw [←at_u k false,←at_u k true];exact coh _ _ _ _ T.shared_u
    have vs:=coh _ _ _ _ T.shared_v
    cases p with
    | false=>rw [mark_u,mark_u];cases i <;> cases j <;> first | rfl | exact us | exact us.symm
    | true=>rw [←at_v,←at_v];cases i <;> cases j <;> first | rfl | exact vs | exact vs.symm
  · rintro ⟨k,cycles,coh⟩
    refine ⟨k,cycles,?_⟩
    have us:=coh false false true false rfl
    have vs:=coh false true true true rfl
    change atGauge support U V k false false=atGauge support U V k true false at us
    rw [mark_u,mark_u] at us
    have cross (x:S.Phase false) (y:S.Phase true) (eq:S.embed false x=S.embed true y):
        atGauge S X Y k false x=atGauge S X Y k true y:=by
      rcases T.no_other x y eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [at_u,at_u,us]
      · rw [at_v,at_v];exact vs
    intro i x j y eq
    cases i <;> cases j
    · exact congrArg _ (T.private_point _ _ _ eq)
    · exact cross _ _ eq
    · exact (cross _ _ eq.symm).symm
    · exact congrArg _ (T.private_point _ _ _ eq)
theorem whole_quotient (A B:Fields (G:=G) S): Spatial S A B ↔
    ∃h:G,∀q,(T.sample B).based q=h*(T.sample A).based q*h⁻¹:=
  (T.full_iff_marked A B).trans (criterion ..)
#print axioms whole_quotient
end MeetsTwice
end LQG.Kinematics.ClosedCarrier.Gluing.Lens
