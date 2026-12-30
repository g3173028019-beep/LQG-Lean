import LQG.Kinematics.WilsonGraphFrame
/-! On ONE genuine embedded analytic arc e, its initial subarcs
e_t and their reversals give a continuum of redundant raw
coordinates. Changing a single raw transporter is invisible off that
one coordinate but breaks an exact SU(2) path-groupoid equation.
No contradiction with the ordinary finite graph Haar distributions. -/
noncomputable section
namespace LQG.Kinematics.RawArc
open LQG.Kinematics.ClosedCarrier LQG.Kinematics.ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation
attribute [local instance] Classical.propDecidable
variable {R P:Type}[Lean.Grind.CommRing R][LE R]
def seg (s:R):Prop:=0≤s ∧ s≤1
def Embeds (e:R→P):Prop:=∀ x y,seg x→seg y→e x=e y→x=y
def inc (e:R→P)(t:R):R→P:=fun s=>e (t*s)
def dec (e:R→P)(t:R):R→P:=fun s=>e (t*(1-s))
theorem distinct_cut (e:R→P)(emb:Embeds e){t u:R}(ht:seg t)(hu:seg u):
 inc e t=inc e u → t=u:=by
 intro eq;apply emb _ _ ht hu
 have g:=congrFun eq 1
 simpa only [inc,show t*1=t by grind,show u*1=u by grind] using g
omit [LE R] in
theorem true_reverse (e:R→P)(t:R)(s:R):dec e t s=inc e t (1-s):=rfl
theorem separated_direction (e:R→P)(emb:Embeds e)(base:seg (0:R)){t u:R}
 (hu:seg u)(nz:u≠0):inc e t≠dec e u:=by
 intro eq
 have h:=congrFun eq 0
 have path:e 0=e u:=by
   have m:t*0=0:=by grind
   have n:u*(1-0)=u:=by grind
   simpa only [inc,dec,m,n] using h
 exact nz (emb _ _ base hu path).symm
omit [LE R]
def minusOne:Q R:=⟨-1,V.zero⟩
def twist:Spin R:=⟨minusOne,by dsimp [minusOne,Q.norm,V.dot,V.zero];grind⟩
theorem twist_not_unit (negative:(-1:R)≠1):twist (R:=R)≠1:=by
 intro eq;exact negative (congrArg (fun q:Spin R=>q.val.s) eq)
def bump {I:Type}(i:I)(A:I→Spin R)(j:I):Spin R:=if j=i then twist*A j else A j
theorem same_watch {I J:Type}(i:I)(A:I→Spin R)(seen:J→I)(fresh:∀j,seen j≠i):
 (fun j=>bump i A (seen j))=(fun j=>A (seen j)):=by
 funext j;simp only [bump,ite_eq_right (fresh j)]
theorem reversal_fails {I:Type}(i r:I)(different:r≠i)(A:I→Spin R)
 (old:A r=(A i)⁻¹)(negative:(-1:R)≠1):bump i A r≠(bump i A i)⁻¹:=by
 intro bad
 have same:bump i A i=twist*A i:=by simp [bump]
 have apart:bump i A r=A r:=by simp [bump,different]
 rw [same,apart,old] at bad
 have rev:=congrArg (fun x:Spin R=>x⁻¹) bad
 have h:A i=twist*A i:=by simpa only [inv_inv] using rev
 apply twist_not_unit negative
 apply cancelR (z:=A i)
 simpa only [unitL] using h.symm
/-- Any test depending solely on the specified watches either contains
an explicitly incoherent field as well, or cannot contain this
coherent one. No cardinal or probability assumptions in this step. -/
theorem fake_passes {I J:Type}(i r:I)(different:r≠i)(A:I→Spin R)(old:A r=(A i)⁻¹)
 (test:(I→Spin R)→Prop)(watch:J→I)(uses:∀B C,(∀j,B (watch j)=C (watch j))→test B→test C)
 (fresh:∀j,watch j≠i)(passes:test A)(negative:(-1:R)≠1):
 ∃B,test B ∧ B r≠(B i)⁻¹:=by
 refine ⟨bump i A,uses A _ (fun j=>?_) passes,reversal_fails i r different A old negative⟩
 exact (congrFun (same_watch i A watch fresh) j).symm
#print axioms distinct_cut
#print axioms separated_direction
#print axioms reversal_fails
#print axioms fake_passes
end LQG.Kinematics.RawArc
