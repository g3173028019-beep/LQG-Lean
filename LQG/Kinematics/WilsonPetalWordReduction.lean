import LQG.Kinematics.WilsonPetalOrientation
/-! Arbitrary-valence flower graphs: a constructive reduction of every
oriented fundamental Wilson loop to one-, two-, and three-petal data.
For a partial word quaternion q only its scalar, its scalar products
with the petal axes, and its oriented volumes with pairs of those axes
need to be kept. The formula is polynomial and uniform through
coplanar, central and repeated holonomies. -/
namespace LQG.Kinematics.PetalOrientation
universe u v
variable {R:Type u} [Lean.Grind.CommRing R] {E:Type v}
namespace V
theorem dot_scaleR (t:R) (p q:V R) : p.dot (scale t q)=t*p.dot q:=by dsimp [dot,scale];grind
theorem cross_scaleR (t:R) (p q:V R) : p.cross (scale t q)=scale t (p.cross q):=by
  rcases p with ⟨x,y,z⟩;rcases q with ⟨a,b,c⟩
  dsimp [cross,scale]
  have eq (u v:R):t*u-t*v=t*(u-v):=by grind
  congr 1 <;> grind
end V
namespace Q
def twist (a:Q R) (r:R):Q R:=⟨a.s,V.scale r a.v⟩
theorem twist_one (a:Q R):a.twist 1=a:=by apply ext <;> dsimp [twist,V.scale] <;> grind
theorem twist_neg (a:Q R):a.twist (-1)=a.bar:=by apply ext <;> dsimp [twist,bar,V.scale,V.neg] <;> grind
end Q
structure Data (R:Type u) (E:Type v) where
  scalar:E→R
  gram:E→E→R
  oriented:E→E→E→R
def dataOf (A:E→Q R):Data R E:=
  ⟨fun i=>(A i).s,fun i j=>(A i).v.dot (A j).v,fun i j k=>V.vol (A i).v (A j).v (A k).v⟩
structure Memory (R:Type u) (E:Type v) where
  s:R
  line:E→R
  plane:E→E→R
def memoryOf (A:E→Q R) (q:Q R):Memory R E:=
  ⟨q.s,fun i=>q.v.dot (A i).v,fun i j=>V.vol q.v (A i).v (A j).v⟩
namespace Memory
theorem ext {p q:Memory R E} (e:p.s=q.s) (g:∀i,p.line i=q.line i)
    (h:∀i j,p.plane i j=q.plane i j):p=q:=by
  rcases p with ⟨a,b,c⟩;rcases q with ⟨d,f,l⟩
  dsimp at e g h
  have t:=funext g
  have u:=funext (fun i=>funext (h i))
  grind
def initial:Memory R E:=⟨1,fun _=>0,fun _ _=>0⟩
def step (d:Data R E) (p:Memory R E) (i:E) (r:R):Memory R E:=
  ⟨p.s*d.scalar i-r*p.line i,
   fun j=>p.s*r*d.gram i j+d.scalar i*p.line j+r*p.plane i j,
   fun j k=>p.s*r*d.oriented i j k+d.scalar i*p.plane j k+r*(p.line j*d.gram i k-p.line k*d.gram i j)⟩
theorem base (A:E→Q R) : memoryOf A Q.eye=initial := by
  apply ext
  · rfl
  · intro i;dsimp [memoryOf,Q.eye,initial,V.zero,V.dot];grind
  · intro i j;dsimp [memoryOf,Q.eye,initial,V.zero,V.vol,V.dot];grind
theorem sound (A:E→Q R) (q:Q R) (i:E) (r:R):
    memoryOf A (q.prod ((A i).twist r))=step (dataOf A) (memoryOf A q) i r:=by
  apply ext
  · change q.s*(A i).s-q.v.dot (V.scale r (A i).v)=_
    rw [V.dot_scaleR];rfl
  · intro j
    dsimp only [Q.prod,Q.twist,dataOf,memoryOf,step]
    rw [V.dot_add,V.dot_add,V.dot_scale,V.dot_scale,V.dot_scale,V.cross_scaleR,V.dot_scale,V.triple]
    grind
  · intro j k
    dsimp only [Q.prod,Q.twist,dataOf,memoryOf,step,V.vol]
    rw [V.dot_add,V.dot_add,V.dot_scale,V.dot_scale,V.dot_scale,V.cross_scaleR,V.dot_scale,V.cross_gram]
    grind
end Memory
def sign (b:Bool):R:=if b then 1 else -1
def letter (A:E→Q R) (s:E×Bool):Q R:=(A s.1).twist (sign s.2)
theorem positive (A:E→Q R) (i:E):letter A (i,true)=A i:=Q.twist_one _
theorem negative (A:E→Q R) (i:E):letter A (i,false)=(A i).bar:=Q.twist_neg _
def post (A:E→Q R) (q:Q R) (s:E×Bool):Q R:=q.prod (letter A s)
def hol (A:E→Q R) (w:List (E×Bool)):Q R:=w.foldl (post A) Q.eye
def feed (d:Data R E) (v:Memory R E) (s:E×Bool):Memory R E:=v.step d s.1 (sign s.2)
def readTrace (d:Data R E) (w:List (E×Bool)):R:=2*(w.foldl (feed d) .initial).s
theorem reconstruction (A:E→Q R) (w:List (E×Bool)) :
    (hol A w).tr=readTrace (dataOf A) w:=by
  have allSteps (q:Q R):memoryOf A (w.foldl (post A) q)=w.foldl (feed (dataOf A)) (memoryOf A q):=by
    induction w generalizing q with
    | nil=>rfl
    | cons s w ih=>simp only [List.foldl_cons,ih,post,letter,Memory.sound,feed]
  have e:=allSteps Q.eye
  rw [Memory.base] at e
  exact congrArg (fun m=>2*m.s) e
#print axioms Memory.sound
#print axioms reconstruction
end LQG.Kinematics.PetalOrientation
