import LQG.Canonical.VarConeMinors
/-! At every depth of the selected graph-changing displacements the
FIRST axis remains the unique opposite-orientation AL grasp.
The next axis, and the entire subsequent ray sequence, are unrestricted.
This is a regulator-volume result on this sector, not a full iterated
constraint or a general Lorentzian anomaly. -/
namespace LQG.Canonical.VarReadout.Cofactor
open Lean.Grind Std Reg
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
structure Frame (R:Type) where
  rays:Ray→V R
  coef:Ray→R
  m:R
  K:R
structure Geom (F:Frame R):Prop where
  units:∀j,dot (F.rays j) (F.rays j)=1
  bal:balance F.rays F.coef
  rank:regular F.rays
/-- Local Euclidean metric chart and actual transverse projection.
The margin shrinks by 2 while the cap grows by 8. A sufficient schedule
for the squared-angle parameter at depth n is 128·16^n K₀ sₙ≤m₀. -/
structure Move (F G:Frame R)(i:Ray) where
  s:R
  c:Ray→R
  l:Ray→R
  t:Ray→R
  sp:0<s
  s1:s≤1
  small:128*F.K*s≤F.m
  dots:∀j,c j=dot (F.rays i) (F.rays j)
  norm:∀j,(l j)^2=1+s^2*(1-(c j)^2)
  pos:∀j,0<l j
  inv:∀j,l j*t j=1
  ray:G.rays=child s i F.rays c t
  coeff:G.coef=weight s i F.coef c l
  half:2*G.m=F.m
  cap:G.K=8*F.K
theorem dot_bounded (a b:V R)(ua:dot a a=1)(ub:dot b b=1):box (dot a b) 1:=by
   have u(x:R):0≤x^2:=OrderedRing.sq_nonneg
   have a₁:=u (a.x-b.x);have b₁:=u (a.y-b.y);have c₁:=u (a.z-b.z)
   have a₂:=u (a.x+b.x);have b₂:=u (a.y+b.y);have c₂:=u (a.z+b.z)
   unfold dot box at *;grind
private theorem boundC {F G:Frame R}{i:Ray}(T:Move F G i)(H:Geom F)(j:Ray):
     box (T.c j) 1:=by rw [T.dots];exact dot_bounded _ _ (H.units i) (H.units j)
private theorem boundL {F G:Frame R}{i:Ray}(T:Move F G i)(H:Geom F)(j:Ray):
     box (T.l j-1) T.s:=
     projected_norm _ _ _ (Std.le_of_lt T.sp) (boundC T H j) (Std.le_of_lt (T.pos j)) (T.norm j)
private theorem toGeom {F G:Frame R}{i root:Ray}(T:Move F G i)(H:Geom F)
   (ch:Chamber root G.coef G.m G.K):Geom G:=by
  have bs:balance G.rays G.coef:=by rw [T.ray,T.coeff];exact preserves_balance _ _ _ _ _ _ _ T.inv H.bal
  have nz (j):G.coef j≠0:=by
    have p:=ch.sign j;have m:=ch.margin;unfold signRead at p;split at p <;>grind
  have tp(j):0<T.t j:=by
    have h:=T.inv j;have p:=T.pos j
    apply Classical.byContradiction;intro n
    have k:=OrderedRing.mul_nonneg (Std.le_of_lt p) (show 0≤-T.t j by grind);grind
  refine ⟨?_,bs,regular_from_relation _ _ bs nz (T.ray ▸ ?_)⟩
  · intro j;rw [T.ray];unfold child;split
    · exact H.units i
    · have d:=projected_length T.s (T.c j) (F.rays i) (F.rays j) (H.units i) (H.units j) (T.dots j).symm
      have n:=T.norm j;have t:=congrArg (fun x:R=>x^2) (T.inv j)
      have md (r:R)(x:V R):dot (mul r x) (mul r x)=r^2*dot x x:=by unfold dot mul;grind
      rw [md,d,←n];grind
  · exact at_least_one _ _ _ _ _ T.sp tp H.rank

inductive History (root:Ray)(F:Frame R):Nat→Frame R→Prop
| start {G:Frame R}(T:Move F G root):History root F 0 G
| push {J G:Frame R}{n:Nat}(i:Ray)(old:History root F n J)(T:Move J G i):History root F (n+1) G

theorem every_depth {F G:Frame R}{root:Ray}{n:Nat}(H:Geom F)(mp:0<F.m)
     (seed:∀j,F.m≤F.coef j ∧ F.coef j≤F.K)(history:History root F n G):
     Geom G ∧ Chamber root G.coef G.m G.K:=by
  induction history with
  | start T=>
     have ch:=first root T.s F.m F.K _ F.coef T.c T.l mp (Std.le_of_lt T.sp) T.s1 seed (boundC T H) (boundL T H) T.small T.half
     rw [←T.coeff,←T.cap] at ch
     exact ⟨toGeom T H ch,ch⟩
  | push i old T ih=>
     have ch:=next root i T.s _ _ _ _ T.c T.l ih.2 (Std.le_of_lt T.sp) T.s1 (boundC T ih.1) (boundL T ih.1) T.small T.half
     rw [←T.coeff,←T.cap] at ch
     exact ⟨toGeom T ih.1 ch,ch⟩

noncomputable def orient(x:R):R:=by classical exact if 0<x then 1 else if x<0 then -1 else 0
theorem actual_chirality {F G:Frame R}{root:Ray}{n:Nat}(H:Geom F)(mp:0<F.m)
     (seed:∀j,F.m≤F.coef j ∧ F.coef j≤F.K)(history:History root F n G):
    ∃t:R,(t=1 ∨ t= -1) ∧ ∀j,orient (minor G.rays j)=signRead root j t:=by
  obtain ⟨geom,ch⟩:=every_depth H mp seed history
  have m:=ch.margin
  have nz(j):G.coef j≠0:=by have p:=ch.sign j;unfold signRead at p;split at p <;>grind
  obtain ⟨r,r0,pro⟩:=genuine_scale _ _ geom.bal nz ⟨.a,geom.rank .a⟩
  classical
  by_cases rp:0<r
  · refine ⟨1,Or.inl rfl,?_⟩;intro j;rw [pro];have p:=ch.sign j
    by_cases eq:root=j <;>simp only [signRead,eq,ite_true,ite_false] at p ⊢
    · have a:=OrderedRing.mul_pos rp (show 0< -G.coef j by grind)
      unfold orient;split <;>first |grind |split <;>grind
    · have a:=OrderedRing.mul_pos rp (show 0<G.coef j by grind)
      unfold orient;split <;>grind
  · have rn:0< -r:=by grind
    refine ⟨-1,Or.inr rfl,?_⟩;intro j;rw [pro];have p:=ch.sign j
    by_cases eq:root=j <;>simp only [signRead,eq,ite_true,ite_false] at p ⊢
    · have a:=OrderedRing.mul_pos rn (show 0< -G.coef j by grind)
      unfold orient;split <;>grind
    · have a:=OrderedRing.mul_pos rn (show 0<G.coef j by grind)
      unfold orient;split <;>first |grind |split <;>grind

theorem effective_AL_squared {F G:Frame R}{root:Ray}{n:Nat}(H:Geom F)(mp:0<F.m)
     (seed:∀j,F.m≤F.coef j ∧ F.coef j≤F.K)(history:History root F n G):
    (four (fun j=>orient (minor G.rays j)))^2=4:=by
  obtain ⟨t,tp,co⟩:=actual_chirality H mp seed history
  unfold four;simp only [co];cases root <;>simp only [signRead,reduceCtorEq,ite_true,ite_false] <;>grind

#print axioms every_depth
#print axioms actual_chirality
#print axioms effective_AL_squared
end LQG.Canonical.VarReadout.Cofactor
