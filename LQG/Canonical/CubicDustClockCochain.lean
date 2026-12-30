import Std

namespace LQG.Canonical.CubicDustClockCochain

structure Trans (V : Type) where
  x : V → V
  y : V → V
  z : V → V
  xy : ∀ v, x (y v)=y (x v)
  yz : ∀ v, y (z v)=z (y v)
  zx : ∀ v, z (x v)=x (z v)

structure Co (V : Type) where
  x : V → Rat
  y : V → Rat
  z : V → Rat

def del {V : Type} (t : V → V) (f : V → Rat) (v : V) : Rat := f (t v)-f v

def curl {V : Type} (s : Trans V) (a : Co V) : Co V :=
  ⟨fun v=>del s.y a.z v-del s.z a.y v,
   fun v=>del s.z a.x v-del s.x a.z v,
   fun v=>del s.x a.y v-del s.y a.x v⟩

def div {V : Type} (s : Trans V) (b : Co V) (v : V) :=
  del s.x b.x v+del s.y b.y v+del s.z b.z v

theorem noMonopoles {V : Type} (s : Trans V) (a : Co V) (v : V) :
    div s (curl s a) v=0 := by
  simp only [div,curl,del]
  rw [s.xy v,s.yz v,s.zx v]
  grind

def clockShift {V : Type} (s : Trans V) (a : Co V) (f : V → Rat) : Co V :=
  ⟨fun v=>a.x v+del s.x f v,
   fun v=>a.y v+del s.y f v,
   fun v=>a.z v+del s.z f v⟩

theorem faceShiftInvariant {V : Type} (s : Trans V) (a : Co V) (f : V → Rat) (v : V) :
    (curl s (clockShift s a f)).x v=(curl s a).x v ∧
    (curl s (clockShift s a f)).y v=(curl s a).y v ∧
    (curl s (clockShift s a f)).z v=(curl s a).z v := by
  simp only [clockShift,curl,del]
  rw [s.xy v,s.yz v,s.zx v]
  grind

def pair {V : Type} (s : Trans V) (a b : Co V) (v : V) :=
  a.x v*b.x (s.x v)+a.y v*b.y (s.y v)+a.z v*b.z (s.z v)

def mult {V : Type} (f : V → Rat) (b : Co V) : Co V :=
  ⟨fun v=>f v*b.x v,fun v=>f v*b.y v,fun v=>f v*b.z v⟩

theorem kelvinCoboundary {V : Type} (s : Trans V)
    (a : Co V) (f : V → Rat) (v : V) :
    pair s (clockShift s a f) (curl s a) v-pair s a (curl s a) v =
    div s (mult f (curl s a)) v := by
  have hb := noMonopoles s a v
  generalize eq : curl s a = b at hb ⊢
  simp only [pair,clockShift,mult,div,del] at *
  grind

/-- Exact spatial helical cup product: c,s are the phase, d,t the
next-step phase increments. No small-edge expansion here. -/
theorem helicalPair (c s d t b sig : Rat) (hc : c^2+s^2=1) :
    (sig*b*c)*(-b*(s*d+c*t)+b*s)-(-b*s)*(sig*b*(c*d-s*t)-sig*b*c)
      = -sig*b^2*t := by
  calc
    _=-sig*b^2*t*(c^2+s^2) := by grind
    _=_ := by rw [hc]; grind

end LQG.Canonical.CubicDustClockCochain