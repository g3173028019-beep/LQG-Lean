import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeBVolumeClockKernel

/-! Exact cubic-character obstruction for the original six-translation
scheme-B vacuum Bianchi I volume recursion. Fourier/Haar measure,
continuous spectrum and the unrestricted algebraic-dual construction
are analytic in the companion. -/

/-- Z[ω] in the basis (1,ω), ω²+ω+1=0. -/
def add (x y : Int × Int) : Int × Int :=
  (x.1+y.1,x.2+y.2)

def mul (x y : Int × Int) : Int × Int :=
  (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1-x.2*y.2)

def one : Int × Int := (1,0)
def w : Int × Int := (0,1)
def w2 : Int × Int := (-1,-1)

def six (a b c d : Int × Int) : Int × Int :=
  add (add (add (add (add a b) c) d) (mul a d)) (mul b c)

def zeroStep (b d bi di : Int × Int) : Int × Int :=
  add (add (add (add (add (mul b di) (mul d bi)) b) bi) d) di

theorem omega_square : mul w w = w2 := by decide +kernel

theorem omega_inverse : mul w w2 = one := by decide +kernel

theorem exact_initial_translation_zero :
    six w w w2 w2 = (0,0) := by decide +kernel

theorem exact_initial_numerator_nonzero :
    zeroStep w w2 w2 w = (-3,0) := by decide +kernel

def derivA (a d : Int × Int) : Int × Int := mul a (add one d)
def derivC (c b : Int × Int) : Int × Int := mul c (add one b)

def det (x y : Int × Int) : Int :=
  x.1*y.2-x.2*y.1

/-- The common multiplication by i omitted from the derivative does
not affect its real rank. The (1,ω) basis has nonzero real determinant. -/
theorem isolated_normal_rank_two :
    det (derivA w w2) (derivC w2 w) = -1 := by decide +kernel

theorem zero_step_all_trivial :
    zeroStep one one one one=(6,0) := by decide +kernel

theorem inverse_ratio_normalization :
    2+4=(3:Nat)*2 := by decide +kernel

section Field
variable {R : Type} [Field R]

/-- For the upper-odd prime variation, a and its inverse vary while b
and its inverse remain fixed. The two frequencies and constant are
the actual source Laurent coefficients. -/
theorem upper_odd_laurent (a ai b bi:R) :
    a+b+ai+bi+a*bi+b*ai =
      a*(1+bi)+ai*(1+b)+(b+bi) := by grind

/-- The analogous lower-odd variation. -/
theorem lower_odd_laurent (a ai b bi:R) :
    a+b+ai+bi+a*bi+b*ai =
      b*(1+ai)+bi*(1+a)+(a+ai) := by grind

theorem constant_when_two_coefficients_zero (b bi:R)
    (h:1+b=0) (hi:1+bi=0) : b+bi= -2 := by grind

end Field

end LQG.Phenomenology.SchemeBVolumeClockKernel
