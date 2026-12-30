import LQG.Kinematics.KSFourSpinSingletTensors
/-! A charged graph across a closed surface with a genuine
tangential loop. The two grasped spin halves can couple in the
triplet even though all four ordered half-edges are Gauss singlets.
The up-minus-down quadratic Casimir is computed using the actual
spin-z and ladder-operator matrix elements (four times Jdiff²). -/
namespace LQG.Kinematics.KS.MagneticFour.Surface
open LQG.Kinematics.KS.MagneticFour
open Lean.Grind
variable {R : Type} [CommRing R]
def swapUD (w:Word):Word:=⟨w.b,w.a,w.c,w.d⟩
def swapTang (w:Word):Word:=⟨w.a,w.b,w.d,w.c⟩
def z (a:Bool):R:=if a then -1 else 1
/-- 4 Ju·Jd = (2Jz)u (2Jz)d + 2(Ju⁺Jd⁻+Ju⁻Jd⁺). -/
def dot4 (F:Word→R)(w:Word):R:=
 z w.a * z w.b * F w + (if w.a=w.b then 0 else 2*F (swapUD w))
/-- Each spin 1/2 has 4 j(j+1)=3. -/
def diff4 (F:Word→R)(w:Word):R:=6*F w-2*dot4 F w
theorem magnetic_exchange (F:Word→R)(w:Word):
 diff4 F w=8*F w-4*F (swapUD w):=by
 obtain ⟨a,b,c,d⟩:=w
 cases a <;>cases b <;>simp [diff4,dot4,swapUD,z] <;>grind
def tangentialTriplet :Word→R:=packet 2 (-1)
theorem invariant (u:Bool→Bool→R)(h:det2 u=1):
 rotated u tangentialTriplet=tangentialTriplet:=singlets_fixed u h 2 (-1)
theorem exchange_symmetry (w:Word):
 (tangentialTriplet (R:=R) (swapUD w)=tangentialTriplet w) ∧
 (tangentialTriplet (R:=R) (swapTang w)=tangentialTriplet w):=by
 obtain ⟨a,b,c,d⟩:=w
 cases a <;>cases b <;>cases c <;>cases d <;>
  simp [swapUD,swapTang,tangentialTriplet,packet,eps] <;>grind
theorem nonzero_component: tangentialTriplet (R:=R) ⟨false,false,true,true⟩=2:=by
 simp [tangentialTriplet,packet,eps] <;>grind
theorem triplet_area_sq16 (w:Word):
 diff4 tangentialTriplet w=(4:R)*tangentialTriplet w:=by
 rw [magnetic_exchange,(exchange_symmetry w).1];grind
def transverseSinglet :Word→R:=packet 0 1
theorem transverse_invariant (u:Bool→Bool→R)(h:det2 u=1):
 rotated u transverseSinglet=transverseSinglet:=singlets_fixed u h 0 1
theorem exchange_antisymmetry (w:Word):
 transverseSinglet (R:=R) (swapUD w)= -transverseSinglet w:=by
 obtain ⟨a,b,c,d⟩:=w
 cases a <;>cases b <;>cases c <;>cases d <;>simp [transverseSinglet,packet,eps,swapUD] <;>grind
theorem transverse_area_sq16 (w:Word):
 diff4 transverseSinglet w=(12:R)*transverseSinglet w:=by
 rw [magnetic_exchange,exchange_antisymmetry];grind
#print axioms magnetic_exchange
#print axioms invariant
#print axioms triplet_area_sq16
#print axioms transverse_area_sq16
end LQG.Kinematics.KS.MagneticFour.Surface
