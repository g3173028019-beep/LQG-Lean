import Std
/-! Complete finite word calculus for the fundamental Wilson observable on
a two-loop graph. This algebraic part uses an arbitrary commutative base
ring and all determinant-one 2×2 matrices, with no division, reality,
diagonalizability or generic-position hypothesis. In particular it does
not restrict the holonomies to rational points or to a maximal torus. -/
namespace LQG.Kinematics.TwoPetal
universe u
variable {R:Type u} [Lean.Grind.CommRing R]
structure M (R:Type u) where
  a:R
  b:R
  c:R
  d:R
namespace M
theorem ext {p q:M R} (a:p.a=q.a) (b:p.b=q.b) (c:p.c=q.c) (d:p.d=q.d) : p=q := by
  cases p;cases q;grind
def eye : M R := ⟨1,0,0,1⟩
def add (p q:M R):M R:=⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def sub (p q:M R):M R:=⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩
def scale (r:R) (q:M R):M R:=⟨r*q.a,r*q.b,r*q.c,r*q.d⟩
def prod (p q:M R):M R:=⟨p.a*q.a+p.b*q.c,p.a*q.b+p.b*q.d,p.c*q.a+p.d*q.c,p.c*q.b+p.d*q.d⟩
def adj (p:M R):M R:=⟨p.d,-p.b,-p.c,p.a⟩
def tr (p:M R):R:=p.a+p.d
def det (p:M R):R:=p.a*p.d-p.b*p.c
theorem assoc (p q r:M R):(p.prod q).prod r=p.prod (q.prod r):=by
  apply ext <;> dsimp [prod] <;> grind
theorem eyeL (p:M R):eye.prod p=p:=by apply ext <;> dsimp [eye,prod] <;> grind
theorem eyeR (p:M R):p.prod eye=p:=by apply ext <;> dsimp [eye,prod] <;> grind
theorem det_prod (p q:M R):(p.prod q).det=p.det*q.det:=by dsimp [det,prod];grind
theorem adj_right (p:M R) (h:p.det=1):p.prod p.adj=eye:=by
  dsimp [det] at h;apply ext <;> dsimp [prod,adj,eye] <;> grind
theorem adj_left (p:M R) (h:p.det=1):p.adj.prod p=eye:=by
  dsimp [det] at h;apply ext <;> dsimp [prod,adj,eye] <;> grind
theorem adj_affine (p:M R):p.adj=(scale p.tr eye).sub p:=by
  apply ext <;> dsimp [scale,tr,eye,sub,adj] <;> grind
theorem tr_cyclic (p q:M R):(p.prod q).tr=(q.prod p).tr:=by dsimp [prod,tr];grind
theorem tr_conj (g p:M R) (hg:g.det=1):((g.prod p).prod g.adj).tr=p.tr:=by
  rw [tr_cyclic,←assoc,adj_left _ hg,eyeL]
theorem tr_adj (p:M R):p.adj.tr=p.tr:=by dsimp [adj,tr];grind
end M

/-- Coefficients in the matrix word frame I,A,B,AB; linear dependence
is harmless: uniqueness of coefficients is not assumed, even at a
central or reducible representation. -/
structure Four (R:Type u) where
  c0:R
  cA:R
  cB:R
  cAB:R
namespace Four
def one : Four R := ⟨1,0,0,0⟩
def realize (v:Four R) (a b:M R) : M R :=
  (((M.scale v.c0 M.eye).add (M.scale v.cA a)).add (M.scale v.cB b)).add (M.scale v.cAB (a.prod b))
def projTr (v:Four R) (x y z:R) : R := 2*v.c0+x*v.cA+y*v.cB+z*v.cAB
theorem trace (v:Four R) (a b:M R):(v.realize a b).tr=v.projTr a.tr b.tr (a.prod b).tr:=by
  dsimp [realize,M.scale,M.add,M.tr,M.eye,projTr];grind
theorem start (a b:M R):one.realize a b=M.eye:=by
  apply M.ext <;> dsimp [realize,one,M.scale,M.add,M.eye] <;> grind

def stepA (x y z:R) (v:Four R):Four R:=
  ⟨-v.cA+(z-x*y)*v.cB-y*v.cAB,v.c0+x*v.cA+y*v.cB+z*v.cAB,x*v.cB+v.cAB,-v.cB⟩
def stepB (y:R) (v:Four R):Four R:=
  ⟨-v.cB,-v.cAB,v.c0+y*v.cB,v.cA+y*v.cAB⟩
def diff (r:R) (v w:Four R):Four R:=
  ⟨r*v.c0-w.c0,r*v.cA-w.cA,r*v.cB-w.cB,r*v.cAB-w.cAB⟩
theorem realize_A (v:Four R) (a b:M R) (ha:a.det=1) :
    (stepA a.tr b.tr (a.prod b).tr v).realize a b=(v.realize a b).prod a:=by
  dsimp [M.det] at ha
  apply M.ext <;> dsimp [stepA,realize,M.tr,M.prod,M.add,M.scale,M.eye] <;> grind
theorem realize_B (v:Four R) (a b:M R) (hb:b.det=1) :
    (stepB b.tr v).realize a b=(v.realize a b).prod b:=by
  dsimp [M.det] at hb
  apply M.ext <;> dsimp [stepB,realize,M.tr,M.prod,M.add,M.scale,M.eye] <;> grind
theorem realize_inv (v w:Four R) (a b p:M R)
    (e:w.realize a b=(v.realize a b).prod p) :
    (diff p.tr v w).realize a b=(v.realize a b).prod p.adj:=by
  have linear (r:R) : (diff r v w).realize a b=(M.scale r (v.realize a b)).sub (w.realize a b) := by
    apply M.ext <;> dsimp [diff,realize,M.add,M.scale,M.sub,M.eye] <;> grind
  have right (j:M R) : j.prod p.adj=(M.scale p.tr j).sub (j.prod p) := by
    apply M.ext <;> dsimp [M.prod,M.adj,M.scale,M.sub,M.tr] <;> grind
  rw [linear,e,right]
end Four
#print axioms M.tr_conj
#print axioms Four.realize_A
#print axioms Four.realize_inv
end LQG.Kinematics.TwoPetal
