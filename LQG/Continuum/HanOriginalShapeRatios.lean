import LQG.Continuum.ClockReferenceBoxModulus
import LQG.Continuum.HanPhysicalShapeComparison
import LQG.Continuum.HanThreeClockRigidity
/-! An original four-dimensional, signed, finite-physical-box SHAPE
observable: R_m(A)=Z_raw(A)/Z_raw(cube)^(|A|/|cube|). Its common
bulk pressure cancels exactly. Every box enclosing the reference
has 0<R≤1 in the certified band; each of its four coordinate cuts
satisfies a uniform mesh modulus away from the reference boundary.
Unlike an axis-specific transfer-edge shift, the same reference removes
the density in all four directions. It does not determine absolute Z. -/
noncomputable section
open Real Filter
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect SpectralTail
def refPressure (k m:ℕ)(t g:ℝ)(h:ℝ≥0):ℝ:=
 physicalPressure m t g h+log (renBox k k k k m t g h)/(vbox k k k k:ℝ)
def shapeRatio (k a b c d m:ℕ)(t g:ℝ)(h:ℝ≥0):ℝ:=
 subtracted a b c d m t g h (refPressure k m t g h)

theorem reference_cancels_pressure (k a b c d m:ℕ)(t g:ℝ)(h:ℝ≥0)
 (good:0<rawBox (generators k k k k) (3*m+1) (t^3/4) g h):
 let base:=rawBox (generators k k k k) (3*m+1) (t^3/4) g h
 let target:=rawBox (generators a b c d) (3*m+1) (t^3/4) g h
 shapeRatio k a b c d m t g h=target/base^((vbox a b c d:ℝ)/(vbox k k k k:ℝ)):=by
 intro base target
 have z:(vbox k k k k:ℝ)≠0:=by exact_mod_cast (box_cells_pos k k k k).ne'
 have adj:refPressure k m t g h=log base/(vbox k k k k:ℝ):=by
   rw [refPressure,renBox,compensated,Real.log_mul (exp_pos _).ne' good.ne',log_exp]
   dsimp [base];field_simp [z];ring
 rw [shapeRatio,subtracted,compensated,adj,Real.rpow_def_of_pos good,div_eq_mul_inv,←Real.exp_neg]
 dsimp [target];rw [mul_comm]
 congr 2 <;> ring

theorem split_reference (k a b c d m:ℕ)(t g:ℝ)(h:ℝ≥0):
 shapeRatio k a b c d m t g h=
 exp (-((vbox a b c d:ℝ)/(vbox k k k k:ℝ))*log (renBox k k k k m t g h))
 *renBox a b c d m t g h:=by
 rw [shapeRatio,subtracted,refPressure,renBox a b c d,compensated,compensated,←mul_assoc,←exp_add]
 congr 2 <;> ring

theorem reference_range {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k a b c d:ℕ,k≤a→k≤b→k≤c→k≤d→
 0<shapeRatio k a b c d m t g h ∧ shapeRatio k a b c d m t g h≤1:=by
 filter_upwards [ren_nested ht nt g hp,compensated_even_floor ht nt g hp] with m mono floor
 intro k a b c d ka kb kc kd
 have positive:0<renBox a b c d m t g h:=zero_lt_one.trans_le (floor ..)
 have l:log (renBox a b c d m t g h)≤((vbox a b c d:ℝ)/(vbox k k k k:ℝ))*log (renBox k k k k m t g h):=
   (mono k k k k a b c d ka kb kc kd).2
 rw [split_reference];refine ⟨mul_pos (exp_pos _) positive,?_⟩
 conv_lhs=>arg 2;rw [←exp_log positive]
 rw [←exp_add];apply exp_le_one_iff.mpr;linarith only [l]

theorem ratio_cycle (k a b c d m:ℕ)(t g:ℝ)(h:ℝ≥0)(hm:1≤m)(tp:0<t):
 shapeRatio k a b c d m t g h=shapeRatio k b c d a m t g h:=by
 have V:vbox a b c d=vbox b c d a:=by unfold vbox;ring
 simp only [shapeRatio,subtracted,compensated,raw_normalized_box _ _ _ _ hm tp,
   V,rectangle_cycle a b c d m]

/-- Quantitative uniform modulus in one chosen cut. Cycling the four
coordinates gives the identical constants on each other cut, not a
new pressure or edge chosen for each of them. -/
theorem true_shape_modulus {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k a b c:ℕ,k≤a→k≤b→k≤c→∀u j:ℕ,
 let R:=fun d=>shapeRatio k a b c d m t g h
 0≤R (k+u)-R (k+u+j) ∧ ((u:ℝ)+1)*(R (k+u)-R (k+u+j))≤j:=by
 filter_upwards [reference_range ht nt g hp,eventually_ge_atTop (1:ℕ)] with m range hm
 intro k a b c ka kb kc u j
 have tp:0<t:=lt_of_lt_of_le (by norm_num [lowerT]:0<lowerT) ht.1
 obtain ⟨L,P,H⟩:=actual_modes a b c 0 m hm tp g h (refPressure k m t g h)
 have M(d):shapeRatio k a b c d m t g h=totalPower (d+1) L:=by
   simpa [shapeRatio,boxClock] using H d
 have cap:totalPower (k+1) L≤1:=by rw [←M k];exact (range k a b c k ka kb kc le_rfl).2
 have w:=ClockShapeModulus.reference_modulus L P k u j cap
 dsimp only
 simp only [M]
 have e:k+1+u=k+u+1:=by omega
 have z:k+1+(u+j)=k+u+j+1:=by omega
 simpa only [e,z] using w
#print axioms reference_cancels_pressure
#print axioms reference_range
#print axioms ratio_cycle
#print axioms true_shape_modulus
end LQG.Continuum.HanBulk
