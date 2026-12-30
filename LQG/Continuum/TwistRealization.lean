import LQG.Continuum.TwistPfaffian
/-! Construct every allowed four-cycle SU(2) twist using the two actual
quaternion matrices qI,qJ. The finite coordinate chart is the elementary
F₂ Plücker decomposition, not a search over group fields. -/
noncomputable section
open scoped BigOperators
namespace LQG.Continuum.Sheet.Twist
open LQG.Kinematics.Graph LQG.Continuum.Cube
abbrev Plane:=F×F
def omega (u v:Plane):F:=u.1*v.2+u.2*v.1
def matrixOf (u:Plane):SU2:=pick u.1 qI*pick u.2 qJ
theorem word_sign (u v:Plane):Rel (omega u v) (matrixOf u) (matrixOf v):=by
  have ii:Rel 0 qI qI:=rel_zero.mpr rfl
  have jj:Rel 0 qJ qJ:=rel_zero.mpr rfl
  have ij:Rel 1 qI qJ:=by simpa only [Rel,phase_one] using quaternion_swap
  have h:=(((ii.pickLeft u.1).pickRight v.1).right ((ij.pickLeft u.1).pickRight v.2)).left
    (((ij.swap.pickLeft u.2).pickRight v.1).right ((jj.pickLeft u.2).pickRight v.2))
  simpa [matrixOf,omega,mul_comm,add_comm] using h

def chart (a b c d e f:F):Dir→Plane:=
  if a=1 then ![(1,0),(0,1),(d,b),(e,c)] else
  if b=1 then ![(1,0),(d,a),(0,1),(f,c)] else
  if c=1 then ![(1,0),(e,a),(f,b),(0,1)] else
  if d=1 then ![(0,0),(1,0),(0,1),(f,e)] else
  if e=1 then ![(0,0),(1,0),(f,d),(0,1)] else
  if f=1 then ![(0,0),(0,0),(1,0),(0,1)] else fun _=>(0,0)

def takesValues {α:Type*} (pair:α→α→F) (v:Dir→α) (a b c d e f:F):Prop:=
  pair (v 0) (v 1)=a ∧ pair (v 0) (v 2)=b ∧ pair (v 0) (v 3)=c ∧
  pair (v 1) (v 2)=d ∧ pair (v 1) (v 3)=e ∧ pair (v 2) (v 3)=f
instance {α:Type*} (pair:α→α→F) (v:Dir→α) (a b c d e f:F):Decidable (takesValues pair v a b c d e f):=by unfold takesValues;infer_instance
theorem chart_ok (a b c d e f:F) (h:pf a b c d e f=0):
    takesValues omega (chart a b c d e f) a b c d e f:=by decide +revert

def realizes (g:Dir→SU2) (a b c d e f:F):Prop:=
  Rel a (g 0) (g 1) ∧ Rel b (g 0) (g 2) ∧ Rel c (g 0) (g 3) ∧
  Rel d (g 1) (g 2) ∧ Rel e (g 1) (g 3) ∧ Rel f (g 2) (g 3)
theorem explicit_twists {a b c d e f:F} (h:pf a b c d e f=0):
    realizes (matrixOf ∘ chart a b c d e f) a b c d e f:=by
  let v:=chart a b c d e f
  have ht:takesValues omega v a b c d e f:=chart_ok a b c d e f h
  obtain ⟨h01,h02,h03,h12,h13,h23⟩:=ht
  have cor (i j:Dir) (q:F) (hq:omega (v i) (v j)=q):Rel q (matrixOf (v i)) (matrixOf (v j)):=by
    rw [←hq];exact word_sign _ _
  exact ⟨cor 0 1 a h01,cor 0 2 b h02,cor 0 3 c h03,cor 1 2 d h12,cor 1 3 e h13,cor 2 3 f h23⟩
theorem actual_holonomies_iff (a b c d e f:F):
    (∃g:Dir→SU2,realizes g a b c d e f) ↔ pf a b c d e f=0:=by
  constructor
  · rintro ⟨g,h1,h2,h3,h4,h5,h6⟩;exact pfaffian_zero h1 h2 h3 h4 h5 h6
  · intro h;exact ⟨_,explicit_twists h⟩

def allowedCount:ℕ:=∑a:F,∑b:F,∑c:F,∑d:F,∑e:F,∑f:F,if pf a b c d e f=0 then 1 else 0
theorem allowed_count : allowedCount=36:=by decide
#print axioms actual_holonomies_iff
#print axioms allowed_count
end LQG.Continuum.Sheet.Twist
