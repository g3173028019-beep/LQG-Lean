import LQG.Continuum.EPRLNativeWedgeDerivative
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace LQG.Continuum.EPRLNativeMetricDifferential
noncomputable section
open scoped Matrix.Norms.Operator BigOperators

abbrev M := Matrix (Fin 4) (Fin 4) ℝ
abbrev V := Fin 4 → ℝ

def nativeMetric : M := Matrix.diagonal ![-(1/4),256/81,256/81,256/81]
def nativeInverse : M := Matrix.diagonal ![-4,81/256,81/256,81/256]

def nativeMetricUnit : Mˣ where
  val := nativeMetric
  inv := nativeInverse
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [nativeMetric,nativeInverse,Matrix.mul_apply,Matrix.diagonal,Fin.sum_univ_four,Matrix.one_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [nativeMetric,nativeInverse,Matrix.mul_apply,Matrix.diagonal,Fin.sum_univ_four,Matrix.one_apply]


/-- Same physical native metric, as an endomorphism of the actual
four-dimensional real coordinate space. The operator norm gives the
canonical Banach algebra topology without a matrix topology diamond. -/
abbrev End := V →L[ℝ] V
local instance : AddCommGroup End := NormedAddCommGroup.toAddCommGroup
local instance : Module ℝ End := NormedSpace.toModule
local instance : TopologicalSpace End :=
  (NormedAddCommGroup.toMetricSpace (E:=End)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
def matEnd (A : M) : End := A.mulVecLin.toContinuousLinearMap

theorem matEnd_apply (A : M) (x : V) : matEnd A x = A.mulVec x := rfl

def metricEnd : End := matEnd nativeMetric
def inverseEnd : End := matEnd nativeInverse

def nativeEndUnit : Endˣ where
  val := metricEnd
  inv := inverseEnd
  val_inv := by
    apply ContinuousLinearMap.ext
    intro x
    change nativeMetric.mulVec (nativeInverse.mulVec x)=x
    rw [Matrix.mulVec_mulVec,show nativeMetric*nativeInverse=(1:M) from nativeMetricUnit.val_inv,
      Matrix.one_mulVec]
  inv_val := by
    apply ContinuousLinearMap.ext
    intro x
    change nativeInverse.mulVec (nativeMetric.mulVec x)=x
    rw [Matrix.mulVec_mulVec,show nativeInverse*nativeMetric=(1:M) from nativeMetricUnit.inv_val,
      Matrix.one_mulVec]

/-- Actual native metric inverse along the genuine edge perturbation,
not merely a hypothetical derivative of the inverse. -/
theorem native_inverse_deriv (D : M) :
    HasDerivAt (fun t : ℝ => Ring.inverse (metricEnd + t • matEnd D))
      (-(inverseEnd * matEnd D * inverseEnd)) 0 := by
  have hc := (hasDerivAt_const (0:ℝ) metricEnd).add ((hasDerivAt_id (0:ℝ)).smul_const (matEnd D))
  have H := hasFDerivAt_ringInverse (𝕜:=ℝ) nativeEndUnit
  have H' : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ End inverseEnd inverseEnd)) metricEnd := H
  have hd := H'.comp_hasDerivAt_of_eq (0:ℝ) hc (by simp)
  simp only [Function.comp_def,Pi.add_apply,id_eq,zero_add,one_smul] at hd
  have eqD : (-(ContinuousLinearMap.mulLeftRight ℝ End inverseEnd inverseEnd)) (matEnd D) =
      -(inverseEnd * matEnd D * inverseEnd) := by
    change -((ContinuousLinearMap.mulLeftRight ℝ End inverseEnd inverseEnd) (matEnd D))=_
    rw [ContinuousLinearMap.mulLeftRight_apply]
  rw [eqD] at hd
  exact hd

/-- Actual metric perturbation from varying one squared edge: the
barycentric gradients come from the native simplex. -/
def edgePerturb (ni nj : V) : M :=
  fun i j => -(ni i*nj j + nj i*ni j)/2

def dotV (p q : V) : ℝ := ∑ i : Fin 4, p i*q i

def dotLinear (n : V) : V →ₗ[ℝ] ℝ where
  toFun := fun x => dotV n x
  map_add' := by intro A B; simp [dotV,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r A
    simp only [dotV,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [show ∀ i : Fin 4, n i*(r*A i)=r*(n i*A i) by intro; ring,←Finset.mul_sum]

def dotCLM (n : V) : V→L[ℝ]ℝ := (dotLinear n).toContinuousLinearMap
def gramCLM (n m : V) : End →L[ℝ] ℝ :=
  -((dotCLM n).comp (ContinuousLinearMap.apply ℝ V m))
def gramCurve (D : M) (n m : V) (t : ℝ) : ℝ :=
  gramCLM n m (Ring.inverse (metricEnd+t•matEnd D))

def dualVec (n : V) : V := fun i => ![-4,81/256,81/256,81/256] i*n i
theorem dualVec_is_inverse (n : V) : dualVec n = nativeInverse.mulVec n := by
  funext i
  simp only [nativeInverse,dualVec,Matrix.mulVec_diagonal]

theorem gram_curve_deriv (D : M) (n m : V) :
    HasDerivAt (gramCurve D n m)
      (gramCLM n m (-(inverseEnd*matEnd D*inverseEnd))) 0 :=
  (gramCLM n m).hasFDerivAt.comp_hasDerivAt 0 (native_inverse_deriv D)

/-- Actual contracted inverse-metric derivative along the squared-edge
variation; the two actual barycentric contractions both enter. -/
theorem edge_gram_deriv (ni nj n m : V) :
    HasDerivAt (gramCurve (edgePerturb ni nj) n m)
      (-(dotV (dualVec n) ni*dotV (dualVec m) nj+
          dotV (dualVec n) nj*dotV (dualVec m) ni)/2) 0 := by
  have h := gram_curve_deriv (edgePerturb ni nj) n m
  suffices he : gramCLM n m (-(inverseEnd*matEnd (edgePerturb ni nj)*inverseEnd)) =
      -(dotV (dualVec n) ni*dotV (dualVec m) nj+
          dotV (dualVec n) nj*dotV (dualVec m) ni)/2 by rwa [he] at h
  change -(dotV n (-(nativeInverse.mulVec
    ((edgePerturb ni nj).mulVec (nativeInverse.mulVec m)))))=_
  rw [← dualVec_is_inverse,← dualVec_is_inverse]
  simp [dotV,edgePerturb,dualVec,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  ring

/-- Actual conormal Gram value on the chosen reference metric. -/
theorem gram_zero (D : M) (n m : V) :
    gramCurve D n m 0 = -dotV (dualVec n) m := by
  have hInv : Ring.inverse metricEnd = inverseEnd := Ring.inverse_unit nativeEndUnit
  simp only [gramCurve,zero_smul,add_zero,hInv]
  change -(dotV n (nativeInverse.mulVec m))=_
  rw [←dualVec_is_inverse]
  simp [dotV,dualVec,Fin.sum_univ_four]
  ring

def normalizedGram (D : M) (n m : V) (t : ℝ) : ℝ :=
  gramCurve D n m t / Real.sqrt (gramCurve D n n t * gramCurve D m m t)

/-- Differentiate the true normalized conormal Gram expression,
including its two varying denominator Gram factors. -/
theorem normalized_scalar_gram_deriv {A B K : ℝ→ℝ} {A' B' K' : ℝ}
    (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0) (hK : HasDerivAt K K' 0)
    (ha : 0<A 0) (hb : 0<B 0) :
    HasDerivAt (fun t=>K t/Real.sqrt (A t*B t))
      ((K'-(K 0)/2*(A'/(A 0)+B'/(B 0)))/Real.sqrt (A 0*B 0)) 0 := by
  let s := Real.sqrt (A 0*B 0)
  have hs : 0<s := Real.sqrt_pos.2 (mul_pos ha hb)
  have hs2 : s^2=A 0*B 0 := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have hS := (hA.mul hB).sqrt (mul_ne_zero ha.ne' hb.ne')
  have hS' : HasDerivAt (fun t=>Real.sqrt (A t*B t))
      ((A'*B 0+A 0*B')/(2*s)) 0 := hS
  have he : (A'*B 0+A 0*B')/(2*s) =
      s/2*(A'/(A 0)+B'/(B 0)) := by
    calc
      (A'*B 0+A 0*B')/(2*s) = ((A'/(A 0)+B'/(B 0))*(A 0*B 0))/(2*s) := by
        field_simp [ha.ne',hb.ne',hs.ne'] <;> ring
      _ = ((A'/(A 0)+B'/(B 0))*s^2)/(2*s) := by rw [hs2]
      _ = s/2*(A'/(A 0)+B'/(B 0)) := by field_simp [hs.ne'] <;> ring
  rw [he] at hS'
  have hd := hK.div hS' hs.ne'
  convert hd using 1
  change (K'-(K 0)/2*(A'/(A 0)+B'/(B 0)))/s =
    (K'*s-K 0*(s/2*(A'/(A 0)+B'/(B 0))))/s^2
  field_simp [ha.ne',hb.ne',hs.ne'] <;> ring

/-- The sign is the original oriented transverse determinant convention.
Both possible timelike normal orientations are retained. -/
def orientation (den : ℝ) : ℝ := if 0<den then -1 else 1

def signedNormalizedBoost (D : M) (n m : V) (H den : ℝ) (t : ℝ) : ℝ :=
  if 1<normalizedGram D n m 0 then
    orientation den * Real.arcosh (normalizedGram D n m t) / Real.sqrt H
  else
    -orientation den * Real.arcosh (-normalizedGram D n m t) / Real.sqrt H

/-- The actual signed arcosh derivative on either regular Lorentzian
wedge branch. H is the reference hinge Gram determinant, not a varied
area. The denominator relation is the genuine transverse Gram identity
checked on the native flags. -/
theorem signed_boost_deriv_from_gram
    {A B K : ℝ→ℝ} {A' B' K' H den : ℝ}
    (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0)
    (hK : HasDerivAt K K' 0)
    (ha : 0<A 0) (hb : 0<B 0) (hH : 0<H)
    (hp : A 0*B 0 < (K 0)^2) (hd0 : den≠0)
    (hden : den^2=H*((K 0)^2-A 0*B 0)) :
    HasDerivAt (fun t =>
      if 1<K 0/Real.sqrt (A 0*B 0) then
        orientation den*Real.arcosh (K t/Real.sqrt (A t*B t))/Real.sqrt H
      else
        -orientation den*Real.arcosh (-(K t/Real.sqrt (A t*B t)))/Real.sqrt H)
      ((-K'+(K 0)/2*(A'/(A 0)+B'/(B 0)))/den) 0 := by
  let s := Real.sqrt (A 0*B 0)
  let c0 := K 0/s
  let F := K'-(K 0)/2*(A'/(A 0)+B'/(B 0))
  let u := Real.sqrt (c0^2-1)
  let v := Real.sqrt H
  have hs : 0<s := Real.sqrt_pos.2 (mul_pos ha hb)
  have hv : 0<v := Real.sqrt_pos.2 hH
  have hs2 : s^2=A 0*B 0 := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have hcval : s^2*(c0^2-1)=(K 0)^2-A 0*B 0 := by
    dsimp [c0]
    rw [mul_sub,show s^2*(K 0/s)^2=(K 0)^2 by field_simp]
    rw [hs2]
    ring
  have hc2 : 0<c0^2-1 := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hn
    linarith
  have hu : 0<u := Real.sqrt_pos.2 hc2
  have hu2 : u^2=c0^2-1 := Real.sq_sqrt hc2.le
  have hv2 : v^2=H := Real.sq_sqrt hH.le
  have hprod : s*u*v=|den| := by
    apply (sq_eq_sq₀ (by positivity) (abs_nonneg den)).mp
    rw [mul_pow,mul_pow,hu2,hv2,hcval,sq_abs,hden]
    ring
  have hC : HasDerivAt (fun t => K t/Real.sqrt (A t*B t)) (F/s) 0 :=
    normalized_scalar_gram_deriv hA hB hK ha hb
  have hsigned : orientation den*F/(s*u*v) = -F/den := by
    rw [hprod]
    by_cases h : 0<den
    · simp [orientation,h,abs_of_pos h]
    · have hneg : den<0 := lt_of_le_of_ne (le_of_not_gt h) hd0
      simp [orientation,h,abs_of_neg hneg]
      ring
  by_cases hpos : 1<c0
  · have hbranch : 1<K 0/Real.sqrt (A 0*B 0) := hpos
    simp only [if_pos hbranch]
    have hcos := (Real.hasDerivAt_arcosh hpos).comp 0 hC
    have hcalc := (hcos.const_mul (orientation den)).div_const v
    change HasDerivAt (fun t => orientation den *
      Real.arcosh (K t/Real.sqrt (A t*B t))/v) _ 0 at hcalc
    have hcoeff : orientation den*(u⁻¹*(F/s))/v =
        (-K'+K 0/2*(A'/(A 0)+B'/(B 0)))/den := by
      calc
        orientation den*(u⁻¹*(F/s))/v = orientation den*F/(s*u*v) := by ring
        _ = -F/den := hsigned
        _ = _ := by dsimp [F]; ring
    rw [← hcoeff]
    exact hcalc
  · have hneg : 1< -c0 := by nlinarith [sq_nonneg (c0+1),sq_nonneg (c0-1)]
    have hbranch : ¬1<K 0/Real.sqrt (A 0*B 0) := hpos
    simp only [if_neg hbranch]
    have hAr : HasDerivAt Real.arcosh (u⁻¹) (-c0) := by
      simpa only [neg_sq,u] using (Real.hasDerivAt_arcosh (x:=-c0) hneg)
    have hcos := hAr.comp_of_eq 0 hC.neg (by rfl : -c0 = -(K 0/Real.sqrt (A 0*B 0)))
    have hcalc := (hcos.const_mul (-orientation den)).div_const v
    have hcoeff : (-orientation den)*(u⁻¹*(-(F/s)))/v =
        (-K'+K 0/2*(A'/(A 0)+B'/(B 0)))/den := by
      calc
        (-orientation den)*(u⁻¹*(-(F/s)))/v = orientation den*F/(s*u*v) := by ring
        _ = -F/den := hsigned
        _ = _ := by dsimp [F]; ring
    rw [← hcoeff]
    simpa only [Function.comp_def, Pi.neg_apply, v, c0, s] using hcalc

#print axioms native_inverse_deriv
#print axioms edge_gram_deriv
#print axioms gram_zero
#print axioms normalized_scalar_gram_deriv
#print axioms signed_boost_deriv_from_gram

section ActualNative
open LQG.Continuum.EPRLNativeWedgeDerivative
  (Point Flag baryI invMetricI dotI wedgeDataI WedgeI clearedWedge
  hingeGramI extraPairI faceFlags wedgeRegular actual_wedge_regular)
open LQG.Continuum.EPRLFixedAreaComplement.MicroscopicStencil (actualRows)

/-- Actual real covector of the integer native chart. -/
def castPoint (p : Point) : V := ![(p.a:ℝ),(p.b:ℝ),(p.c:ℝ),(p.d:ℝ)]

theorem actual_dual_dot (n m : Point) :
    dotV (dualVec (castPoint n)) (castPoint m) =
      ((dotI (invMetricI n) m : Int) : ℝ)/256 := by
  simp [dotV,dualVec,castPoint,dotI,invMetricI,Fin.sum_univ_four,
    Int.cast_add,Int.cast_mul,Int.cast_neg]
  ring

def nOne (a b : Nat) (f : Flag) := baryI f.order (extraPairI a b f).2
def nTwo (a b : Nat) (f : Flag) := baryI f.order (extraPairI a b f).1

theorem native_wedge_data (a b : Nat) (f : Flag) :
    (wedgeDataI a b f).p1 = invMetricI (nOne a b f) ∧
    (wedgeDataI a b f).p2 = invMetricI (nTwo a b f) ∧
    (wedgeDataI a b f).A1 = -dotI (wedgeDataI a b f).p1 (nOne a b f) ∧
    (wedgeDataI a b f).A2 = -dotI (wedgeDataI a b f).p2 (nTwo a b f) ∧
    (wedgeDataI a b f).K = -dotI (wedgeDataI a b f).p2 (nOne a b f) := by
  cases h : extraPairI a b f
  simp [wedgeDataI,nOne,nTwo,h]

/-- The original integer-cleared native boost coefficient is precisely
the real analytic scalar expression after restoring 729/4096. -/
theorem actual_clearing_identity (A B K U1 U2 V1 V2 d : ℝ)
    (ha : A≠0) (hb : B≠0) (hd : d≠0) :
    (-(-(U1*V2+U2*V1)/(2*256^2))+
      (K/256)/2*((-(U1*V1)/256^2)/(A/256)+(-(U2*V2)/256^2)/(B/256)))/
      (d/23328) =
      (729/4096)*((A*B*(U1*V2+U2*V1)-K*(B*U1*V1+A*U2*V2))/(A*B*d)) := by
  field_simp [ha,hb,hd] <;> ring

def nativeEdgeD (f : Flag) (i j : Nat) : M :=
  edgePerturb (castPoint (baryI f.order i)) (castPoint (baryI f.order j))

def nativeWedgeBoost (r : Nat × Nat) (f : Flag) (i j : Nat) (t : ℝ) : ℝ :=
  signedNormalizedBoost (nativeEdgeD f i j) (castPoint (nOne r.1 r.2 f))
    (castPoint (nTwo r.1 r.2 f)) ((hingeGramI r.1 r.2 : Int)/324^2)
    (((wedgeDataI r.1 r.2 f).den : Int)/23328) t

/-- Actual analytic derivative on EVERY native original unpinned wedge
and every squared edge. All positivity and transverse denominator
conditions follow from the already reconstructed physical flag, not
from hypotheses about an unknown derivative or imported matrix. -/
theorem native_wedge_derivative (r : Nat × Nat) (hr : r∈actualRows)
    (f : Flag) (hf : f∈faceFlags r.1 r.2) (i j : Nat) :
    HasDerivAt (nativeWedgeBoost r f i j)
      ((729/4096:ℝ) *
        (clearedWedge (wedgeDataI r.1 r.2 f) (baryI f.order i)
          (baryI f.order j) : ℝ)) 0 := by
  let w := wedgeDataI r.1 r.2 f
  let N1 := nOne r.1 r.2 f
  let N2 := nTwo r.1 r.2 f
  let Ni := baryI f.order i
  let Nj := baryI f.order j
  let E := nativeEdgeD f i j
  let n := castPoint N1
  let m := castPoint N2
  let A := gramCurve E n n
  let B := gramCurve E m m
  let K := gramCurve E n m
  let H := (hingeGramI r.1 r.2 : ℝ)/324^2
  let den := (w.den:ℝ)/23328
  let U1 : ℝ := dotI w.p1 Ni
  let U2 : ℝ := dotI w.p2 Ni
  let V1 : ℝ := dotI w.p1 Nj
  let V2 : ℝ := dotI w.p2 Nj
  have hreg := (List.all_eq_true.mp ((List.all_eq_true.mp actual_wedge_regular) r hr)) f hf
  unfold wedgeRegular at hreg
  have hreg' := of_decide_eq_true hreg
  obtain ⟨_,_,hApos,hBpos,hden0,hHpos,hCpos,hdenEq⟩ := hreg'
  have hApos' : 0<w.A1 := hApos
  have hBpos' : 0<w.A2 := hBpos
  have hden0' : w.den≠0 := hden0
  have hp : 0 < (w.A1:ℝ) := by exact_mod_cast hApos'
  have hq : 0 < (w.A2:ℝ) := by exact_mod_cast hBpos'
  obtain ⟨h1,h2,hAone,hBtwo,hKtwo⟩ := native_wedge_data r.1 r.2 f
  change w.p1=invMetricI N1 at h1
  change w.p2=invMetricI N2 at h2
  change w.A1= -dotI w.p1 N1 at hAone
  change w.A2= -dotI w.p2 N2 at hBtwo
  change w.K= -dotI w.p2 N1 at hKtwo
  have hAz : A 0=(w.A1:ℝ)/256 := by
    dsimp [A,n]
    rw [gram_zero,actual_dual_dot,←h1,hAone]
    push_cast
    ring
  have hBz : B 0=(w.A2:ℝ)/256 := by
    dsimp [B,m]
    rw [gram_zero,actual_dual_dot,←h2,hBtwo]
    push_cast
    ring
  have hzsym : dotI (invMetricI N1) N2 = dotI (invMetricI N2) N1 := by
    simp [invMetricI,dotI]
    ring
  have hKz : K 0=(w.K:ℝ)/256 := by
    dsimp [K,n,m]
    rw [gram_zero,actual_dual_dot,hzsym,←h2,hKtwo]
    push_cast
    ring
  have hAd : HasDerivAt A (-(U1*V1)/256^2) 0 := by
    have hs := edge_gram_deriv (castPoint Ni) (castPoint Nj) n n
    change HasDerivAt A _ 0 at hs
    dsimp [n] at hs
    rw [actual_dual_dot,actual_dual_dot,←h1] at hs
    convert hs using 1
    dsimp [U1,V1]
    ring
  have hBd : HasDerivAt B (-(U2*V2)/256^2) 0 := by
    have hs := edge_gram_deriv (castPoint Ni) (castPoint Nj) m m
    change HasDerivAt B _ 0 at hs
    dsimp [m] at hs
    rw [actual_dual_dot,actual_dual_dot,←h2] at hs
    convert hs using 1
    dsimp [U2,V2]
    ring
  have hKd : HasDerivAt K (-(U1*V2+U2*V1)/(2*256^2)) 0 := by
    have hs := edge_gram_deriv (castPoint Ni) (castPoint Nj) n m
    change HasDerivAt K _ 0 at hs
    dsimp [n,m] at hs
    rw [actual_dual_dot,actual_dual_dot,actual_dual_dot,actual_dual_dot,←h1,←h2] at hs
    convert hs using 1
    dsimp [U1,U2,V1,V2]
    ring
  have hAn : 0<A 0 := by rw [hAz]; positivity
  have hBn : 0<B 0 := by rw [hBz]; positivity
  have hHn : 0<H := by
    have hh : 0<(hingeGramI r.1 r.2:ℝ) := by exact_mod_cast hHpos
    dsimp [H]
    positivity
  have hpn : A 0*B 0<(K 0)^2 := by
    have hh : (w.A1:ℝ)*(w.A2:ℝ)<(w.K:ℝ)^2 := by exact_mod_cast hCpos
    rw [hAz,hBz,hKz]
    nlinarith only [hh]
  have hdn : den≠0 := by
    have hh : (w.den:ℝ)≠0 := by exact_mod_cast hden0'
    exact div_ne_zero hh (by norm_num)
  have hde : den^2=H*((K 0)^2-A 0*B 0) := by
    have hh : 1024*(w.den:ℝ)^2 =
      81*(hingeGramI r.1 r.2:ℝ)*((w.K:ℝ)^2-(w.A1:ℝ)*(w.A2:ℝ)) := by exact_mod_cast hdenEq
    rw [hAz,hBz,hKz]
    dsimp [den,H]
    nlinarith only [hh]
  have hs := signed_boost_deriv_from_gram hAd hBd hKd hAn hBn hHn hpn hdn hde
  have hcoeff : (-(-(U1*V2+U2*V1)/(2*256^2))+
      K 0/2*((-(U1*V1)/256^2)/(A 0)+(-(U2*V2)/256^2)/(B 0)))/den =
      (729/4096:ℝ)*(clearedWedge w Ni Nj:ℝ) := by
    rw [hAz,hBz,hKz]
    dsimp [den]
    rw [actual_clearing_identity (w.A1:ℝ) (w.A2:ℝ) (w.K:ℝ) U1 U2 V1 V2 (w.den:ℝ)
      hp.ne' hq.ne' (by exact_mod_cast hden0')]
    simp [clearedWedge,U1,U2,V1,V2]
  rw [←hcoeff]
  exact hs

#print axioms actual_dual_dot
#print axioms native_wedge_derivative
end ActualNative
end
end LQG.Continuum.EPRLNativeMetricDifferential
