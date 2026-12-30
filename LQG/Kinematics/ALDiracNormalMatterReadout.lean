import LQG.Kinematics.ALBarberoFlatBeltrami

/-! True covariant Dirac Hamiltonian under proper normal evolution,
with K=+qdot/2. Compute the nine antisymmetric spin-connection jets
using the actual Pauli matrices; a fixed-volume half-density leaves
the divergence term required by Hermiticity. -/
namespace LQG.Kinematics.DiracNormalMatterReadout
open Lean.Grind
open LQG.Kinematics.BarberoFlatBeltrami (S)
structure Spin (R : Type) where
  u : R
  v : R
variable {R : Type} [CommRing R]

private theorem extP {a b : Spin R} (hu:a.u=b.u) (hv:a.v=b.v) : a=b := by
  cases a
  cases b
  simp_all
def sx (p : Spin R) : Spin R := ⟨p.v,p.u⟩
def sy (i : R) (p : Spin R) : Spin R := ⟨-i*p.v,i*p.u⟩
def sz (p : Spin R) : Spin R := ⟨p.u,-p.v⟩
def add (p q : Spin R) : Spin R := ⟨p.u+q.u,p.v+q.v⟩
def sc (c : R) (p : Spin R) : Spin R := ⟨c*p.u,c*p.v⟩
def lin (i a b c : R) (p : Spin R) : Spin R :=
  add (add (sc a (sx p)) (sc b (sy i p))) (sc c (sz p))

/-- Sum over spatial i and unordered a<b of sigma_i sigma_a sigma_b
times d_b K_ia − d_a K_ib. Each actual Dirac alpha triple has exactly
this off-diagonal Pauli block. -/
def oneRow (A : Spin R→Spin R) (i u v w : R) (p : Spin R) : Spin R :=
  add (add (sc u (A (sx (sy i p)))) (sc v (A (sx (sz p)))))
    (sc w (A (sy i (sz p))))
def spinJet (i : R) (x y z : S R) (p : Spin R) : Spin R :=
  add (add (oneRow sx i (y.a-x.d) (z.a-x.e) (z.d-y.e) p)
           (oneRow (sy i) i (y.d-x.b) (z.d-x.f) (z.b-y.f) p))
      (oneRow sz i (y.e-x.f) (z.e-x.c) (z.f-y.c) p)

theorem actual_spin_contraction (i : R) (hi:i^2= -1) (x y z : S R) (p : Spin R) :
    spinJet i x y z p =
    lin i (x.b+x.c-y.d-z.e) (y.a+y.c-x.d-z.f) (z.a+z.b-x.e-y.f) p := by
  apply extP <;> dsimp [spinJet,oneRow,lin,add,sc,sx,sy,sz] <;> grind

/-- Twice the half-density connection variation after subtracting
d(tr K) has only minus div(K). No postulated special constant-K frame. -/
theorem density_correction (i : R) (hi:i^2= -1) (x y z : S R) (p : Spin R) :
    add (spinJet i x y z p)
      (sc (-1) (lin i (x.a+x.b+x.c) (y.a+y.b+y.c) (z.a+z.b+z.c) p)) =
      lin i (-(x.a+y.d+z.e)) (-(x.d+y.b+z.f)) (-(x.e+y.f+z.c)) p := by
  rw [actual_spin_contraction i hi]
  apply extP <;> dsimp [lin,add,sc,sx,sy,sz] <;> grind

/-- In the commutator of K*d + (div K)/2 with an ordinary position
multiplier f, the value of the density correction cancels identically. -/
theorem detector_commutator (k f df spin dspin lower : R) :
    k*(df*spin+f*dspin)+lower*(f*spin)-f*(k*dspin+lower*spin)=k*df*spin := by grind

theorem coordinate_current (a b c : R) (p : R) :
    (-a)*p+0*b+0*c= -(a*p) := by grind

#print axioms actual_spin_contraction
#print axioms density_correction
#print axioms detector_commutator
end LQG.Kinematics.DiracNormalMatterReadout
