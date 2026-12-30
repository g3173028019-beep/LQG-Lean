import LQG.Continuum.ClockShapeNoncollapse
/-! A cube-pressure estimator from directly measured shape ratios.
Propagate the true transfer-clock Jensen estimate along four axes.
There are no assumptions of joint spectral diagonalization between
axes or of a common Hilbert-space dimension at different volumes. -/
namespace LQG.Continuum.ClockPressureReadout
open Std Lean.Grind SpectralTail
variable {R:Type}[CommRing R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem upow {x y:R}(x0:0≤x)(xy:x≤y)(k:Nat):x^k≤y^k:=by
 have yp:0≤y:=by grind
 have pos (a:R)(ap:0≤a)(j:Nat):0≤a^j:=by
   induction j with
   | zero=>rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
   | succ j ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih ap
 induction k with
 | zero=>grind
 | succ k ih=>
   have a:=OrderedRing.mul_le_mul_of_nonneg_right ih x0
   have b:=OrderedRing.mul_le_mul_of_nonneg_left xy (pos y yp k)
   rw [Semiring.pow_succ,Semiring.pow_succ];grind
private theorem nested (x:R)(p q:Nat):(x^p)^q=x^(p*q):=by
 induction q with
 | zero=>simp only [Nat.mul_zero,Semiring.pow_zero]
 | succ q h=>rw [Semiring.pow_succ,h,Nat.mul_succ,Semiring.pow_add]
/-- F is measured in side *offsets* relative to one reference cube.
At offset zero the last cut is at its reference length, not zero
physical length. Offset j in all four directions becomes offset nj
when the Jensen step fires n times in each direction. -/
theorem four_cuts (F:Nat→Nat→Nat→Nat→R)
 (pos:∀a b c d,0≤F a b c d)(cap:∀a b c,F a b c 0≤1)
 (cycle:∀a b c d,F a b c d=F b c d a)
 (modes:∀a b c,∃z:Nat,∃L:List R,(∀x∈L,0≤x) ∧ ∀d,F a b c d=totalPower (z+d) L)
 (j n:Nat):
 (F j j j j)^((n+1)^4)≤F (j*(n+1)) (j*(n+1)) (j*(n+1)) (j*(n+1)):=by
 let N:=n+1;let J:=j*N
 have extend(a b c):F a b c j^N≤F a b c J:=by
   obtain ⟨z,L,P,M⟩:=modes a b c
   have B:totalPower z L≤1:=by simpa only [M,Nat.add_zero] using cap a b c
   rw [M,M];exact ClockShapeGrowth.noncollapse L P z j n B
 have E(a b c):F j a b c^N≤F J a b c:=by
   rw [cycle j a b c,cycle J a b c];exact extend a b c
 have e1:=E j j j
 have e2:F J j j j^N≤F J J j j:=by rw [cycle J j j j,cycle J J j j];exact E j j J
 have e3:F J J j j^N≤F J J J j:=by rw [cycle J J j j,cycle J J J j,cycle J j j J,cycle J J j J];exact E j J J
 have e4:=extend J J J
 have p(a:R)(ap:0≤a):0≤a^N:=by
   have h:=upow (x:=0) (y:=a) (by grind) ap N
   have z:(0:R)^N=0:=by rw [show N=n+1 from rfl,Semiring.pow_succ];grind
   rw [z] at h;exact h
 have b:=upow (p _ (pos j j j j)) e1 N
 have s:((F j j j j)^N)^N≤F J J j j:=by grind
 have t:(((F j j j j)^N)^N)^N≤F J J J j:=
   le_trans (upow (p _ (p _ (pos j j j j))) s N) e3
 have u:((((F j j j j)^N)^N)^N)^N≤F J J J J:=
   le_trans (upow (p _ (p _ (p _ (pos j j j j)))) t N) e4
 rw [nested,nested,nested] at u
 have eq:N*(N*(N*N))=N^4:=by simp [Nat.pow_succ,Nat.mul_assoc]
 rw [eq] at u;exact u
/-- If the physical negative log of the q-fold cube is M, then
(q−1)^4 G ≤ M ≤ q^4 G for the desired reference free energy G.
This is the *finite* readout-width bound, with no floating point terms. -/
theorem four_volume_width {k G M:R}(kp:0≤k)(gp:0≤G)
 (lo:k^4*G≤M)(hi:M≤(k+1)^4*G):
 let e:=(k+1)^4*G-M;
 0≤e ∧ e≤4*(k+1)^3*G:=by
 have a:=OrderedRing.sq_nonneg (R:=R) (a:=k)
 have b:=OrderedRing.mul_nonneg a gp
 have c:=OrderedRing.mul_nonneg kp gp
 dsimp only;grind
#print axioms four_cuts
#print axioms four_volume_width
end LQG.Continuum.ClockPressureReadout
