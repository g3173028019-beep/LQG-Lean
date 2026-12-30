import Lean
/- Original ALM 2015, fixed genuine four-valent old spins k,k,1/2,1/2:
   exact parameter arithmetic for the one-loop nondegenerate-volume
   physical solution.  Original operator comparison in note. -/
namespace LQG.Geometry.ALM2015HighConstituentSpinVacuum

/-- n=2k for one actual large-spin constituent edge (not a
    collection of n fundamental old germs).  4 j(j+1)=n(n+2). -/
def c4 (n : Int) := n*(n+2)
def pairY16 (n m d4 : Int) :=
  c4 n*c4 m-d4*d4-4*d4
/-- The two exact values d4=4 A·J_half are n and -(n+2). -/
theorem mixedPlusActual (n : Int) :
    pairY16 n 1 n = 2*n*n+2*n := by
  unfold pairY16 c4
  grind
theorem mixedMinusActual (n : Int) :
    pairY16 n 1 (-(n+2)) = 2*n*n+6*n+4 := by
  unfold pairY16 c4
  grind

/-- The exact two mixed-Y² eigenvalues become the same scalar
    after division by k², with an O(1/n) error. These are
    arbitrary integer n, not a list of sampled spins. -/
theorem mixedPlusError (n : Int) (h : 2≤n) :
    0≤pairY16 n 1 n-2*n*n ∧ pairY16 n 1 n-2*n*n≤8*n := by
  rw [mixedPlusActual]
  constructor <;> omega
theorem mixedMinusError (n : Int) (h : 2≤n) :
    0≤pairY16 n 1 (-(n+2))-2*n*n ∧
      pairY16 n 1 (-(n+2))-2*n*n≤8*n := by
  rw [mixedMinusActual]
  constructor <;> omega

/-- For old high-spin pair total spin t, let delta=t(t+1)/2.
    D_AB=-k(k+1)+delta. This is the exact old pair cross-square. -/
theorem largePairActual (n delta : Int) :
    pairY16 n n (-(c4 n)+4*delta) =
      4*c4 n*(2*delta+1)-16*delta*(delta+1) := by
  unfold pairY16
  generalize c4 n = u
  grind

/-- The finite active Gauss space has t=0,1,2; delta=0,1,3.
    Exact positivity for the arbitrary high constituent label. -/
theorem largePairUniformPositive (n delta : Int) (hn : 10≤n)
    (hd : 0≤delta ∧ delta≤3) :
    0 < pairY16 n n (-(c4 n)+4*delta) := by
  rw [largePairActual]
  have hc : 120 ≤ c4 n := by
    unfold c4
    exact Int.mul_le_mul hn (show (12:Int)≤n+2 by omega) (by decide) (by omega)
  have hh : delta=0 ∨ delta=1 ∨ delta=2 ∨ delta=3 := by omega
  rcases hh with h0 | h1 | h2 | h3
  · subst delta; omega
  · subst delta; omega
  · subst delta; omega
  · subst delta; omega

/-- The two positive-volume shifted group-spin labels k±1/2
    have squared-cubic eigenvalues diverging with the exact
    old root label, but relative error O(1/n). -/
theorem shiftedC4Plus (n : Int) :
    c4 (n+1)-c4 n=2*n+3 := by
  unfold c4
  grind
theorem shiftedC4Minus (n : Int) :
    c4 (n-1)-c4 n=-(2*n+1) := by
  unfold c4
  grind
theorem shiftedC4Positive (n : Int) (h : 2≤n) :
    0<c4 (n-1) ∧ 0<c4 n ∧ 0<c4 (n+1) := by
  unfold c4
  constructor
  · exact Int.mul_pos (by omega) (by omega)
  constructor
  · exact Int.mul_pos (by omega) (by omega)
  · exact Int.mul_pos (by omega) (by omega)

/-- A massive but bounded-total-spin pair in the active
    total-spin-half auxiliary space yields the exact witness's
    positive 2×2 principal minors. Let u=4k(k+1)=n(n+2).
    R_even−100 k(k+1) I has diagonal 75u,151u−528;
    its off-diagonal squared =3200u(u−3).
    Thus det = u(8125u−30000), uniformly >0. -/
def lowerMinor (u : Int) := 75*u
def upperMinor (u : Int) := 151*u-528
def offR2 (u : Int) := 3200*u*(u-3)
theorem strengthenedDeterminantIdentity (u : Int) :
    lowerMinor u*upperMinor u-offR2 u=u*(8125*u-30000) := by
  unfold lowerMinor upperMinor offR2
  grind

theorem c4LowerEight (n : Int) (h : 2≤n) : 8≤c4 n := by
  unfold c4
  exact Int.mul_le_mul h (show (4:Int)≤n+2 by omega) (by decide) (by omega)

theorem uniformSpectralGap (n : Int) (h : 2≤n) :
    0<lowerMinor (c4 n) ∧
    0<upperMinor (c4 n) ∧
    0<lowerMinor (c4 n)*upperMinor (c4 n)-offR2 (c4 n) := by
  have hc:=c4LowerEight n h
  rw [strengthenedDeterminantIdentity]
  unfold lowerMinor upperMinor
  constructor
  · omega
  constructor
  · omega
  · apply Int.mul_pos (by omega)
    omega

/-- The exact recoupled coefficient q(k) of the actual unequal
    target on the even AB-zero,h=1 auxiliary channel satisfies
      q²=C/[3(4C+1)] = u/[12(u+1)], u=4C.
    For n≥2 this is at least 2/27. The cleared-denominator
    inequality is checked universally. -/
theorem qSquareUniformLower (n : Int) (h : 2≤n) :
    2*(12*(c4 n+1))≤27*c4 n := by
  have hc:=c4LowerEight n h
  omega

/-- The upper matrix relation for the physical root probability:
    a=||L0⁻¹d||², b=||t'||².  Positive independent lower and upper
    bounds for a and b produce lower/upper bounds on a/(a+b).
    We certify the cleared-denominator form, keeping the
    continuous norm estimates in the analytic proof. -/
theorem rootMassLowerCross (a b c B : Rat)
    (ha : c≤a) (hb : b≤B) (hc : 0≤c) (hB : 0≤B) :
    c*(a+b)≤a*(c+B) := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hb hc
  have h2 := Rat.mul_le_mul_of_nonneg_right ha hB
  have h3 := Rat.le_trans h1 h2
  grind

theorem rootMassUpperCross (a b C : Rat)
    (ha : a≤C) (hb : 1≤b) (hc : 0≤C) :
    a*(C+1)≤C*(a+b) := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hb hc
  grind

/-- Ordinary old through-pair singlet and triplet eigenvalues
    for the exact adjoint holonomy transfer are +1 and -1/3.
    The true physical root/top mixture therefore has strictly
    positive attenuation whenever its one-loop weight is positive. -/
theorem transferMixture (p : Rat) :
    1-(p*1+(1-p)*(-1/3)) = (4/3)*(1-p) := by
  grind

/-- Two-point volume fluctuations: even before adding the
    O(k⁻²) positive-volume top correction, a branch with
    nonzero root and nonzero zero-volume mass has intrinsic
    relative fluctuations.  Exact probability algebra. -/
theorem twoPointVariance (p v : Rat) :
    p*v*v-(p*v)*(p*v)=p*(1-p)*v*v := by
  grind

/-- Volume variance as a sum of positive pair contributions
    for zero, root v and one extra eigenvalue w. This is
    a universally exact rational identity on actual spectral
    probabilities p,q,r of sum one. -/
theorem threePointVariance (p q r v w : Rat) (h : p+q+r=1) :
    q*v*v+r*w*w-(q*v+r*w)*(q*v+r*w) =
       p*q*v*v+p*r*w*w+q*r*(v-w)*(v-w) := by
  grind

#print axioms mixedPlusActual
#print axioms mixedMinusActual
#print axioms largePairActual
#print axioms shiftedC4Plus
#print axioms uniformSpectralGap
#print axioms qSquareUniformLower
#print axioms rootMassLowerCross
#print axioms rootMassUpperCross
#print axioms transferMixture
#print axioms threePointVariance
end LQG.Geometry.ALM2015HighConstituentSpinVacuum
