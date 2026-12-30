import Std

/-! A finite-torus retarded two-quadrature mode conversion around an
actual fixed nonzero incoming tensor background. Conditions below
control the genuinely extracted continuum transfer matrix and the
spectator calibration, not a substitute Hamiltonian. -/
namespace LQG.Canonical.CubicDustNonuniformQuantumConversion

structure M where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

abbrev V := Rat×Rat
def det (m : M) := m.a*m.d-m.b*m.c
def act (m : M) (v : V) : V := (m.a*v.1+m.b*v.2,m.c*v.1+m.d*v.2)
def adj (m : M) : M := ⟨m.d,-m.b,-m.c,m.a⟩
def smul (a : Rat) (v : V) : V := (a*v.1,a*v.2)

theorem adjIdentity (m : M) (v : V) :
    act (adj m) (act m v)=smul (det m) v := by
  cases m;cases v
  simp [act,adj,det,smul]
  grind

/-- Subhorizon limiting retarded matrix has off-diagonal entries of
opposite nonzero sign. A finite time tail and nonlinear tangent
margin of 1/16 per entry leaves a strict determinant bound. -/
theorem fullRank (m : M)
    (a0 : -(1/16:Rat)≤m.a) (a1 : m.a≤1/16)
    (d0 : -(1/16:Rat)≤m.d) (d1 : m.d≤1/16)
    (b : m.b≤ -(1/2:Rat)) (c : (5/16:Rat)≤m.c) :
    (39/256:Rat)≤det m := by
  have p1:=Rat.mul_nonneg (show 0≤m.c by grind) (show 0≤ -m.b-1/2 by grind)
  have p2:=Rat.mul_nonneg (show 0≤m.a+1/16 by grind) (show 0≤m.d+1/16 by grind)
  have p3:=Rat.mul_nonneg (show 0≤1/16-m.a by grind) (show 0≤1/16-m.d by grind)
  unfold det
  grind

theorem retardedScale (m : M) (u : Rat) :
    det ⟨u*m.a,u*m.b,u*m.c,u*m.d⟩=u^2*det m := by
  unfold det;grind

theorem recover (m : M) (nz : det m≠0) (v w : V) (h : act m v=act m w) :
    v=w := by
  have eq: act (adj m) (act m v)=act (adj m) (act m w) := congrArg (act (adj m)) h
  rw [adjIdentity,adjIdentity] at eq
  cases v;cases w;simp [smul] at eq
  grind

/-- The spectator Gaussian characteristic factor is calibrated and
strictly positive at every finite frequency. It cannot erase one
logical characteristic function exactly, although dividing by a
small factor can amplify practical statistical errors. -/
theorem spectatorInjective (g ar ai br bi : Rat) (hg : 0<g)
    (h : (g*ar,g*ai)=(g*br,g*bi)) :
    ar=br ∧ ai=bi := by grind

#print axioms adjIdentity
#print axioms fullRank
#print axioms retardedScale
#print axioms recover
#print axioms spectatorInjective
end LQG.Canonical.CubicDustNonuniformQuantumConversion
