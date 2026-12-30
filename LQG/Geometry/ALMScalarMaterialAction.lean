import Lean

/-! A massless-scalar material tube and its action. The sequential
half-density identity is checked on arbitrary endomorphisms:
neither the relational volume nor its inverse is assumed to
commute with the charge. -/
namespace LQG.Geometry.ALMScalarMaterialAction
open Lean.Grind

theorem currentClosed (t c p ptt qxx : Rat) (wave : t*ptt+c*p=t*qxx) :
    c*p+t*ptt-t*qxx=0 := by grind

theorem adaptedNorm (p q dT dx : Rat) :
    (p*dT+q*dx)^2-(q*dT+p*dx)^2=(p^2-q^2)*(dT^2-dx^2) := by grind

theorem adaptedJacobian (b p q : Rat) :
    p*(b*p)-q*(b*q)=b*(p^2-q^2) := by grind

theorem timelikeMaterial (p q : Rat) (hp : 0<p+q) (hm : 0<p-q) :
    0<p^2-q^2 := by
  have h := OrderedRing.mul_pos hp hm
  grind

/-- On a material scalar-time slice, proper lapse times spatial
volume is V²/Q, and the rest density is Q²/(2V²). This formulation
is cleared of denominators. -/
theorem classicalAction (v q four dens : Rat)
    (hv : v^2≠0) (hq : q≠0)
    (hl : four*q=v^2) (hd : 2*dens*v^2=q^2) :
    2*dens*four=q := by
  have h : (2*dens*four-q)*q=0 := by
    calc
      (2*dens*four-q)*q=2*dens*(four*q)-q^2 := by grind
      _=0 := by rw [hl,hd];grind
  exact (show 2*dens*four=q by grind)

def forward {X : Type} (v r : X→X) (x:X) := v (r x)
def backward {X : Type} (v r : X→X) (x:X) := r (v x)
def twiceDensity {X : Type} (w s : X→X) (x:X) := w (s (s (s (s (w x)))))

/-- True noncommutative composition; for positive self-adjoint V
and S=sqrt(Q), the backwards map is the Hilbert adjoint of the
forward map. The expression twiceDensity is W Q² W. -/
theorem orderedAction {X : Type} (v w s r : X→X)
    (vw : ∀ x, v (w x)=x) (wv : ∀ x, w (v x)=x)
    (sr : ∀ x, s (r x)=x) (rs : ∀ x, r (s x)=x) (x:X) :
    backward v r (twiceDensity w s (forward v r x))=s (s x) := by
  simp only [forward,backward,twiceDensity,vw,wv,sr,rs]

/-- Dressing both ends with a material region filter does not
allow moving that filter through a volume measurement. -/
theorem weightedAction {X : Type} (v w s r a : X→X)
    (vw : ∀ x, v (w x)=x) (wv : ∀ x, w (v x)=x)
    (sr : ∀ x, s (r x)=x) (rs : ∀ x, r (s x)=x) (x:X) :
    a (backward v r (twiceDensity w s (forward v r (a x))))=
      a (s (s (a x))) := by
  rw [orderedAction v w s r vw wv sr rs]

def stepSum (f : Rat→Rat) (first:Rat) : List Rat → Rat
  | [] => 0
  | z::zs => f z-f first+stepSum f z zs
def endpoint (first:Rat) : List Rat → Rat
  | [] => first
  | z::zs => endpoint z zs

/-- Apply this to the cumulative length of intersection with a
chosen material interval. It covers grains split by its ends. -/
theorem intervalCharge (f : Rat→Rat) (start : Rat) (xs : List Rat) :
    stepSum f start xs=f (endpoint start xs)-f start := by
  induction xs generalizing start with
  | nil => simp only [stepSum,endpoint]; grind
  | cons z zs ih => simp only [stepSum,endpoint,ih];grind

theorem sourceUnits (a b k dt : Rat) :
    ((b-a)*k)*(dt/2)=(b-a)*(dt*k/2) := by grind

end LQG.Geometry.ALMScalarMaterialAction
