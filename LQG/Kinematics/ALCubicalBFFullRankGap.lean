import LQG.Kinematics.ALCubicalBFTorusNormals
/-! Quantitative obstruction for the canonical rank-four SO(3) lift
flux p12=p34=−1, all mixed p=+1. No adjustment of continuous SU(2)
holonomies can remove the order-one sum of plaquette trace deficits.
The first bound is checked with a freely rotated test vector along e3.
The global lower bound and saturating i,j,1,1 configuration are exact. -/
namespace LQG.Kinematics.CubicalBF
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.TorusFlat (size word trace_defect)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
private theorem nn (x:R):0≤x^2:=by
 by_cases h:0≤x
 · have p:=OrderedRing.mul_nonneg h h;grind
 · have p:=OrderedRing.mul_nonneg (show 0≤ -x by grind) (show 0≤ -x by grind);grind
def norm (v:V R):R:=v.dot v
def perp (v:V R):R:=v.x^2+v.y^2
def area (v w:V R):R:=norm (v.cross w)
theorem competitor_xy (a b:V R):area a b ≤ (norm a+norm b)*(perp a+perp b):=by
 have s1:=nn (a.z*a.x+b.z*b.x)
 have s2:=nn (a.z*a.y+b.z*b.y)
 have s3:=nn (a.x*b.x+a.y*b.y)
 have s4:=nn (perp a);have s5:=nn (perp b)
 have a0:=nn a.x;have a1:=nn a.y;have b0:=nn b.x;have b1:=nn b.y
 have m:=OrderedRing.mul_nonneg (show 0≤perp a by dsimp [perp];grind)
  (show 0≤perp b by dsimp [perp];grind)
 dsimp [area,norm,perp,V.cross,V.dot] at *;grind
theorem competitor_axis (a b:V R)(s:R):
 area a b*s^2≤(norm a+norm b)*(area a ⟨0,0,s⟩+area b ⟨0,0,s⟩):=by
 have q:=competitor_xy a b
 have z:=OrderedRing.mul_nonneg (show 0≤(norm a+norm b)*(perp a+perp b)-area a b by grind) (nn s)
 have x:area a ⟨0,0,s⟩=s^2*perp a:=by dsimp [area,norm,perp,V.cross,V.dot];grind
 have y:area b ⟨0,0,s⟩=s^2*perp b:=by dsimp [area,norm,perp,V.cross,V.dot];grind
 rw [x,y];grind
theorem upper (a b:V R):area a b≤norm a*norm b:=by
 have eq:=V.cross_gram a b a b
 have sym:=V.dot_comm b a
 have n:=nn (a.dot b)
 dsimp only [area,norm];rw [eq,sym];grind
/-- X,Y are the two desired anticommutator squared areas; C,D are the
third/fourth vector squared lengths. Four mixed (wanted commuting)
squared areas are grouped by their second generator. -/
theorem gap (X Y C D M N:R)(x0:0≤X)(x1:X≤1)(y0:0≤Y)(y1:Y≤1)
 (yc:Y≤C)(yd:Y≤D)(comp1:X*C≤2*M)(comp2:X*D≤2*N):
 1≤(1-X)+(1-Y)+M+N:=by
 have c:=OrderedRing.mul_nonneg x0 (show 0≤C-Y by grind)
 have d:=OrderedRing.mul_nonneg x0 (show 0≤D-Y by grind)
 have w:=OrderedRing.mul_nonneg (show 0≤1-X by grind) (show 0≤1-Y by grind)
 grind
def iSpin:Spin R:=⟨⟨0,⟨1,0,0⟩⟩,by dsimp [Q.norm,V.dot];grind⟩
def jSpin:Spin R:=⟨⟨0,⟨0,1,0⟩⟩,by dsimp [Q.norm,V.dot];grind⟩
def oneSpin:Spin R:=⟨⟨1,⟨0,0,0⟩⟩,by dsimp [Q.norm,V.dot];grind⟩
def frustration (a b c d:Spin R):R:=
 (2+(word a b).tr)+(2+(word c d).tr)+(2-(word a c).tr)+(2-(word a d).tr)+
 (2-(word b c).tr)+(2-(word b d).tr)
theorem saturates:frustration (iSpin (R:=R)) jSpin oneSpin oneSpin=4:=by
 unfold frustration
 simp only [trace_defect]
 change (2+(2-4*size (iSpin (R:=R)) jSpin))+(2+(2-4*size oneSpin oneSpin))+
   (2-(2-4*size iSpin oneSpin))+(2-(2-4*size iSpin oneSpin))+
   (2-(2-4*size jSpin oneSpin))+(2-(2-4*size jSpin oneSpin))=4
 dsimp [size,iSpin,jSpin,oneSpin,Q.eye,V.zero,V.dot,V.cross];grind
private theorem norm_nonneg (x:V R):0≤norm x:=by
 have a:=nn x.x;have b:=nn x.y;have c:=nn x.z
 dsimp [norm,V.dot];grind
private theorem unit_bound (x:Spin R):norm x.val.v≤1:=by
 have h:=x.property;have k:=nn x.val.s
 dsimp only [Q.norm] at h;dsimp only [norm];grind
theorem area_inv (q:Q R)(unit:q.norm=1)(a b:V R):
 area (q.act a) (q.act b)=area a b:=by
 dsimp only [area,norm];rw [Q.act_cross _ unit,Q.act_dot _ unit]
theorem competitor [Euclidean R](a b c:V R):
 area a b*norm c≤(norm a+norm b)*(area a c+area b c):=by
 by_cases hc:c=V.zero
 · subst c;dsimp [area,norm,V.dot,V.zero,V.cross];grind
 · obtain ⟨f,unit⟩:=Euclidean.normalize c hc
   let s:=f*(norm c)
   have sq:s^2=norm c:=by dsimp [s,norm];have l:=congrArg (fun z:R=>z*(c.dot c)) unit;grind
   let z:V R:=⟨0,0,s⟩
   have same:c.dot c=z.dot z:=by change norm c=0*0+0*0+s*s;grind
   obtain ⟨q,hq,_,qc⟩:=align_fixing V.zero c z same (by rw [V.dot_comm c,V.dot_comm z,V.dot_zero,V.dot_zero])
   have k:=competitor_axis (q.act a) (q.act b) s
   change _≤_*(area (q.act a) z+area (q.act b) z) at k
   rw [←qc,area_inv q hq,area_inv q hq,area_inv q hq,sq] at k
   simpa only [norm,Q.act_dot _ hq] using k
theorem sharp_floor [Euclidean R](a b c d:Spin R):4≤frustration a b c d:=by
 let A:=a.val.v;let B:=b.val.v;let C:=c.val.v;let D:=d.val.v
 have na:norm A≤1:=unit_bound a;have nb:norm B≤1:=unit_bound b
 have nc:norm C≤1:=unit_bound c;have nd:norm D≤1:=unit_bound d
 have bounded (x y:V R)(hx:norm x≤1)(hy:norm y≤1):
    area x y≤norm x ∧ area x y≤norm y:=by
   have e:=upper x y
   have p:=OrderedRing.mul_nonneg (norm_nonneg x) (show 0≤1-norm y by grind)
   have q:=OrderedRing.mul_nonneg (norm_nonneg y) (show 0≤1-norm x by grind)
   grind
 have p:=bounded A B na nb;have q:=bounded C D nc nd
 have comp (z:V R):area A B*norm z≤2*(area A z+area B z):=by
   have e:=competitor A B z
   have a':0≤area A z:=norm_nonneg _;have b':0≤area B z:=norm_nonneg _
   have k:=OrderedRing.mul_nonneg (show 0≤2-(norm A+norm B) by grind) (show 0≤area A z+area B z by grind)
   grind
 have result:=gap (area A B) (area C D) (norm C) (norm D) (area A C+area B C) (area A D+area B D)
   (norm_nonneg _) (by grind) (norm_nonneg _) (by grind) q.1 q.2 (comp C) (comp D)
 dsimp [A,B,C,D,area,norm] at result
 unfold frustration;simp only [trace_defect,size];grind
#print axioms sharp_floor
#print axioms competitor_axis
#print axioms gap
#print axioms saturates
end LQG.Kinematics.CubicalBF
