import LQG.Kinematics.KSTorusUnscreenedLowerBound
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Tactic
/-! Pinned Mathlib: actual normalized Haar inner product of the
analytic angular regulator, exactly reconstructed from its finite
Fourier coefficients. No limiting approximation, point distributions
or finite-difference spatial divergence is used. -/
noncomputable section
namespace LQG.Kinematics.KS.OneRank.RealCircle
open MeasureTheory AddCircle
open scoped BigOperators ComplexConjugate
local notation "T" => AddCircle (2*Real.pi)
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩
abbrev μ:=@AddCircle.haarAddCircle (2*Real.pi) inferInstance
def value (z:Torus.C ℝ):ℂ:=⟨z.1,z.2⟩
def unpack (z:ℂ):Torus.C ℝ:=(z.re,z.im)
theorem vadd (a b:Torus.C ℝ):value (Torus.plus a b)=value a+value b:=rfl
theorem vmul (a b:Torus.C ℝ):value (Torus.mul a b)=value a*value b:=by
 apply Complex.ext <;> dsimp [value,Torus.mul,Complex.mul_re,Complex.mul_im] <;> ring
theorem vnorm (a:Torus.C ℝ):Torus.n2 a=‖value a‖^2:=by
 rw [←Complex.normSq_eq_norm_sq];rfl
def band (n:ℕ)(c:ℕ→ℂ):C(T,ℂ):=∑j∈Finset.range n,c j • AddCircle.fourier (j:ℤ)
theorem parseval (n:ℕ)(c:ℕ→ℂ):
 (∫x:T,‖band n c x‖^2 ∂μ)=∑j∈Finset.range n,‖c j‖^2:=by
 let v:=fun j:ℕ=>@AddCircle.fourierLp (2*Real.pi) inferInstance 2 inferInstance (j:ℤ)
 have on:Orthonormal ℂ v:=AddCircle.orthonormal_fourier.comp _ Nat.cast_injective
 have mv:ContinuousMap.toLp 2 μ ℂ (band n c)=∑j∈Finset.range n,c j • v j:=by simp [band,v,AddCircle.fourierLp,map_sum,map_smul]
 have h:=on.inner_sum c c (Finset.range n)
 rw [←mv,ContinuousMap.inner_toLp] at h
 let q:=band n c
 have int:Integrable (fun x:T=>q x*conj (q x)) μ:=(q.continuous.mul ((Complex.continuous_conj).comp q.continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have real:=congrArg Complex.re h
 rw [←integral_re int] at real
 simpa [q,Complex.conj_mul',Complex.mul_conj',Complex.ofReal_re] using real
def mode (x:T):ℂ:=AddCircle.fourier 1 x
theorem mode_power (x:T)(k:ℕ):AddCircle.fourier (k:ℤ) x=mode x^k:=by
 induction k with
 | zero=>simp [AddCircle.fourier_zero]
 | succ k ih=>rw [Nat.cast_succ,AddCircle.fourier_add,ih,pow_succ];rfl
theorem evaluate (x:T)(n:ℕ)(c:ℕ→Torus.C ℝ):
 value (Torus.eval (unpack (mode x)) n c)=band n (fun k=>value (c k)) x:=by
 induction n generalizing c with
 | zero=>simp [Torus.eval,Torus.zero,value,band]
 | succ n ih=>
  change value (Torus.plus _ _)=_
  rw [vadd,vmul,ih];dsimp only [band]
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,mode_power]
  rw [Finset.sum_range_succ',Finset.mul_sum];dsimp [value,unpack];simp [pow_succ,add_comm,mul_assoc,mul_left_comm,mul_comm]
theorem energy_sum (c:ℕ→Torus.C ℝ)(n:ℕ):Torus.energy c n=∑k∈Finset.range n,‖value (c k)‖^2:=by
 induction n with
 | zero=>simp [Torus.energy]
 | succ n ih=>rw [Torus.energy,Finset.sum_range_succ,ih,vnorm]
theorem physical_rate (xs:List (Torus.C ℝ))(u:∀z∈xs,Torus.n2 z=1):
 2≤∫x:T,‖(mode x^2+1)*value (Torus.monic (unpack (mode x)) xs)‖^2 ∂μ:=by
 have q:∀x:T,(mode x^2+1)*value (Torus.monic (unpack (mode x)) xs)=
  band (xs.length+3) (fun k=>value (Torus.shifted xs k)) x:=by
  intro x;rw [←evaluate,Torus.measured,vmul,vadd,vmul];simp [value,unpack,Torus.one,pow_two]
 simp_rw [q];rw [parseval,←energy_sum]
 exact Torus.parseval_lower xs u
#print axioms physical_rate
end LQG.Kinematics.KS.OneRank.RealCircle
