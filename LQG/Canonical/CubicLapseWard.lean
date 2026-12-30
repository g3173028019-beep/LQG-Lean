import Std
namespace LQG.Canonical.CubicLapseWard
structure Slice where
  k : Rat
  N : Rat
  M : Rat
def flux (x y : Slice) := x.N*y.M-x.M*y.N
def lapPair (x y z : Slice) := y.k*(y.M*(z.N-2*y.N+x.N)-y.N*(z.M-2*y.M+x.M))
def momentumPair (y z : Slice) := (z.k-y.k)*flux y z
theorem local_stokes (x y z : Slice) : lapPair x y z-momentumPair y z = y.k*flux x y-z.k*flux y z := by
  unfold lapPair momentumPair flux; grind
def path (A : Slice → Slice → Slice → Rat) (x y : Slice) : List Slice → Rat
  | [] => 0
  | z::zs => A x y z + path A y z zs
def endpoint (x y : Slice) : List Slice → Slice × Slice
  | [] => (x,y)
  | z::zs => endpoint y z zs
theorem path_stokes (xs : List Slice) (x y : Slice) :
    path lapPair x y xs - path (fun _ b c => momentumPair b c) x y xs =
    y.k*flux x y - (endpoint x y xs).2.k*flux (endpoint x y xs).1 (endpoint x y xs).2 := by
  induction xs generalizing x y with
  | nil => simp [path,endpoint] <;> grind
  | cons z zs ih =>
    simp only [path,endpoint]
    have h := ih y z
    have t := local_stokes x y z
    grind
theorem periodic_stokes (xs : List Slice) (x y : Slice) (h : endpoint x y xs=(x,y)) :
    path lapPair x y xs = path (fun _ b c => momentumPair b c) x y xs := by
  have t := path_stokes xs x y
  rw [h] at t
  grind
abbrev Q := Rat × Rat × Rat × Rat
def mul (p q : Q) : Q :=
  let (w,x,y,z) := p
  let (a,b,c,d) := q
  (w*a-x*b-y*c-z*d,w*b+x*a+y*d-z*c,w*c+y*a+z*b-x*d,w*d+z*a+x*c-y*b)
theorem true_plaquette (c s d t : Rat) :
    (mul (mul (mul (c,s,0,0) (d,0,t,0)) (c,-s,0,0)) (c,0,-s,0)).2.2.1 =
    t*c*(c^2-s^2)-d*(c^2+s^2)*s := by unfold mul; grind
theorem continuum_split (sp cp s c C : Rat) :
    sp*c*C-cp*s = (sp*c-cp*s)-sp*c*(1-C) := by grind
end LQG.Canonical.CubicLapseWard
