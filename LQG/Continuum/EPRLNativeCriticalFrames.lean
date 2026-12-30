
import LQG.Continuum.EPRLNativeMetricDifferential
import LQG.Continuum.EPRLOriginalSpinAction
import LQG.SpinFoam.GeometricFace
import LQG.SpinFoam.FutureFrames

namespace LQG.Continuum.EPRLNativeCriticalFrames
noncomputable section
open LQG.SpinFoam
open LQG.SpinFoam.Benchmark (Four mink eu)
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeMetricDifferential
  (V castPoint gramCurve gram_zero normalizedGram actual_dual_dot
   nOne nTwo native_wedge_data nativeEdgeD nativeWedgeBoost signedNormalizedBoost orientation)
open LQG.Continuum.EPRLOriginalSpinAction (localLogWedge original_aligned_spin_deriv)
open LQG.Continuum.EPRLFixedAreaComplement.MicroscopicStencil (actualRows)
open scoped ComplexConjugate

def normalSquare (n : Point) : Int := -dotI (invMetricI n) n

/-- All five actual flag conormals are proper timelike, certified from
the actual native simplex geometry. -/
theorem real_native_conormals :
    nativeFlags.all (fun f => (List.range 5).all fun i =>
      decide (0<normalSquare (baryI f.order i) ∧ (invMetricI (baryI f.order i)).a≠0))=true := by
  decide +kernel

/-- Actual cyclic orientation: the transverse determinant is negative
and the signed conormal cosine has the correct product of time signs. -/
theorem native_wedge_time_orientation :
    actualRows.all (fun r => (faceFlags r.1 r.2).all fun f =>
      let w := wedgeDataI r.1 r.2 f
      decide (w.den<0 ∧ 0<w.p1.a*w.p2.a*w.K))=true := by
  decide +kernel

def rawFour (n : Point) : Four :=
  let p := invMetricI n
  ((p.a:ℝ)/2,(16/9)*(p.b:ℝ),(16/9)*(p.c:ℝ),(16/9)*(p.d:ℝ))

def scaleFour (s : ℝ) (n : Four) : Four :=
  (s*n.1,s*n.2.1,s*n.2.2.1,s*n.2.2.2)

theorem mink_scales (s t : ℝ) (n m : Four) :
    mink (scaleFour s n) (scaleFour t m) = s*t*mink n m := by
  simp [mink,eu,scaleFour]
  ring

/-- The true native integer-conormal cast is the physical orthonormal
Lorentz vector, with its exact 256 scaling. -/
theorem native_raw_mink (n m : Point) :
    mink (rawFour n) (rawFour m) = 256*(dotI (invMetricI n) m:ℝ) := by
  simp [rawFour,mink,eu,dotI,invMetricI]
  push_cast
  ring

def timeSign (n : Point) : ℝ := if 0<(invMetricI n).a then 1 else -1
theorem time_sign_square (n : Point) : (timeSign n)^2=1 := by
  unfold timeSign
  split <;> norm_num

def normFactor (n : Point) : ℝ := Real.sqrt (256*(normalSquare n:ℝ))
def futureUnit (n : Point) : Four := scaleFour (timeSign n/normFactor n) (rawFour n)

theorem factor_pos {n : Point} (h : 0<normalSquare n) : 0<normFactor n := by
  have hn : (0:ℝ)<(normalSquare n:ℝ) := by exact_mod_cast h
  unfold normFactor
  positivity

theorem factor_sq {n : Point} (h : 0<normalSquare n) :
    (normFactor n)^2 = 256*(normalSquare n:ℝ) := by
  have hn : (0:ℝ)<(normalSquare n:ℝ) := by exact_mod_cast h
  exact Real.sq_sqrt (by positivity)

theorem future_unit_norm (n : Point) (h : 0<normalSquare n) :
    mink (futureUnit n) (futureUnit n)= -1 := by
  rw [futureUnit,mink_scales,native_raw_mink]
  have he : (dotI (invMetricI n) n:ℝ)= -(normalSquare n:ℝ) := by simp [normalSquare]
  rw [he]
  have hs := factor_sq h
  have hpos := factor_pos h
  have hsign := time_sign_square n
  calc
    timeSign n/normFactor n*(timeSign n/normFactor n)*(256*(-(normalSquare n:ℝ))) =
        -((timeSign n)^2)*(256*(normalSquare n:ℝ))/normFactor n^2 := by ring
    _ = -1 := by rw [hsign,←hs]; field_simp [hpos.ne']

theorem future_unit_time (n : Point) (h : 0<normalSquare n)
    (ht : (invMetricI n).a≠0) : 0<(futureUnit n).1 := by
  have hpos := factor_pos h
  unfold futureUnit scaleFour rawFour timeSign
  by_cases hp : 0<(invMetricI n).a
  · rw [if_pos hp]
    have hreal : (0:ℝ)<((invMetricI n).a:ℝ) := by exact_mod_cast hp
    positivity
  · rw [if_neg hp]
    have hn : (invMetricI n).a<0 := lt_of_le_of_ne (le_of_not_gt hp) ht
    have hreal : ((invMetricI n).a:ℝ)<0 := by exact_mod_cast hn
    have hd : -1/normFactor n<0 := div_neg_of_neg_of_pos (by norm_num) hpos
    exact mul_pos_of_neg_of_neg hd (div_neg_of_neg_of_pos hreal (by norm_num))

theorem flag_conormal_regular (f : Flag) (hf : f∈nativeFlags) (i : Nat) (hi : i<5) :
    0<normalSquare (baryI f.order i) ∧ (invMetricI (baryI f.order i)).a≠0 := by
  exact of_decide_eq_true ((List.all_eq_true.mp
    ((List.all_eq_true.mp real_native_conormals) f hf)) i (List.mem_range.mpr hi))

/-- One genuine SL2 frame for each actual native tetrahedral conormal.
It is constructed once per tetrahedron, not independently on face
occurrences. -/
def flagFrame (f : Flag) (hf : f∈nativeFlags) (i : Nat) (hi : i<5) : Frame :=
  futureFrame (futureUnit (baryI f.order i))
    (future_unit_norm _ (flag_conormal_regular f hf i hi).1)
    (by
      have hh := future_unit_time (baryI f.order i)
        (flag_conormal_regular f hf i hi).1 (flag_conormal_regular f hf i hi).2
      linarith)

theorem flagFrame_gram (f : Flag) (hf : f∈nativeFlags) (i : Nat) (hi : i<5) :
    boostGram (flagFrame f hf i hi)=hermitianFour (futureUnit (baryI f.order i)) :=
  futureFrame_gram .. 

private theorem extra_lt (r : Nat×Nat) (f : Flag)
    (ht : (otherVertices r.1 r.2 f).length=2) :
    (extraPairI r.1 r.2 f).1<5 ∧ (extraPairI r.1 r.2 f).2<5 := by
  let l := otherVertices r.1 r.2 f
  have h0 : 0<l.length := by rw [ht]; norm_num
  have h1 : 1<l.length := by rw [ht]; norm_num
  have h0m : l[0]!∈l := by simpa [getElem!_pos l 0 h0] using List.getElem_mem (l:=l) (n:=0) h0
  have h1m : l[1]!∈l := by simpa [getElem!_pos l 1 h1] using List.getElem_mem (l:=l) (n:=1) h1
  have h0' : l[0]!<5 := List.mem_range.mp (List.mem_filter.mp h0m).1
  have h1' : l[1]!<5 := List.mem_range.mp (List.mem_filter.mp h1m).1
  unfold extraPairI
  dsimp only
  split <;> dsimp <;> first | exact ⟨h1',h0'⟩ | exact ⟨h0',h1'⟩

private theorem flag_mem_of_face (r : Nat×Nat) (f : Flag) (hf : f∈faceFlags r.1 r.2) :
    f ∈ nativeFlags := (List.mem_filter.mp hf).1

private theorem time_sign_pair (p q k : Int) (h : 0<p*q*k) :
    (if 0<p then (1:ℝ) else -1)*(if 0<q then (1:ℝ) else -1)*(k:ℝ) =
      |(k:ℝ)| := by
  have hp : p≠0 := by intro hp; simp [hp] at h
  have hq : q≠0 := by intro hq; simp [hq] at h
  have h' : 0< (k:ℝ)*((p:ℝ)*(q:ℝ)) := by
    have hh : 0<(p:ℝ)*(q:ℝ)*(k:ℝ) := by exact_mod_cast h
    simpa only [mul_comm (k:ℝ)] using hh
  by_cases hp' : 0<p <;> by_cases hq' : 0<q
  · have hpR : (0:ℝ)<(p:ℝ) := by exact_mod_cast hp'
    have hqR : (0:ℝ)<(q:ℝ) := by exact_mod_cast hq'
    have hk := pos_of_mul_pos_left h' (mul_nonneg hpR.le hqR.le)
    simp [hp',hq',abs_of_pos hk]
  · have hpR : (0:ℝ)<(p:ℝ) := by exact_mod_cast hp'
    have qneg : q<0 := lt_of_le_of_ne (le_of_not_gt hq') hq
    have hqR : (q:ℝ)<0 := by exact_mod_cast qneg
    have hk := neg_of_mul_pos_left h' (mul_neg_of_pos_of_neg hpR hqR).le
    simp [hp',hq',abs_of_neg hk]
  · have pneg : p<0 := lt_of_le_of_ne (le_of_not_gt hp') hp
    have hpR : (p:ℝ)<0 := by exact_mod_cast pneg
    have hqR : (0:ℝ)<(q:ℝ) := by exact_mod_cast hq'
    have hk := neg_of_mul_pos_left h' (mul_neg_of_neg_of_pos hpR hqR).le
    simp [hp',hq',abs_of_neg hk]
  · have pneg : p<0 := lt_of_le_of_ne (le_of_not_gt hp') hp
    have qneg : q<0 := lt_of_le_of_ne (le_of_not_gt hq') hq
    have hpR : (p:ℝ)<0 := by exact_mod_cast pneg
    have hqR : (q:ℝ)<0 := by exact_mod_cast qneg
    have hk := pos_of_mul_pos_left h' (mul_nonneg_of_nonpos_of_nonpos hpR.le hqR.le)
    simp [hp',hq',abs_of_pos hk]

theorem future_pair_cosine (n m : Point) (hn : 0<normalSquare n) (hm : 0<normalSquare m) :
    -mink (futureUnit n) (futureUnit m) =
      timeSign n*timeSign m*(-(dotI (invMetricI n) m:ℝ))/
        Real.sqrt ((normalSquare n:ℝ)*(normalSquare m:ℝ)) := by
  rw [futureUnit,futureUnit,mink_scales,native_raw_mink]
  have hnR : (0:ℝ)<(normalSquare n:ℝ) := by exact_mod_cast hn
  have hmR : (0:ℝ)<(normalSquare m:ℝ) := by exact_mod_cast hm
  have hN (p : Point) (hp : 0<(normalSquare p:ℝ)) :
      normFactor p=16*Real.sqrt (normalSquare p:ℝ) := by
    unfold normFactor
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤256),show Real.sqrt (256:ℝ)=16 by
      rw [show (256:ℝ)=16^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤16)]]
  rw [hN n hnR,hN m hmR,Real.sqrt_mul hnR.le]
  field_simp [show Real.sqrt (normalSquare n:ℝ)≠0 from (Real.sqrt_pos.2 hnR).ne',
    show Real.sqrt (normalSquare m:ℝ)≠0 from (Real.sqrt_pos.2 hmR).ne']
  ring

def signedCosine (r : Nat×Nat) (f : Flag) : ℝ :=
  let w := wedgeDataI r.1 r.2 f
  (w.K:ℝ)/Real.sqrt ((w.A1:ℝ)*(w.A2:ℝ))
def selectedAngle (r : Nat×Nat) (f : Flag) : ℝ :=
  let C := signedCosine r f
  if 1<C then Real.arcosh C else -Real.arcosh (-C)

theorem actual_future_cosine (r : Nat×Nat) (hr : r∈actualRows)
    (f : Flag) (hf : f∈faceFlags r.1 r.2) :
    -mink (futureUnit (nOne r.1 r.2 f)) (futureUnit (nTwo r.1 r.2 f)) =
      |signedCosine r f| ∧ 1 < |signedCosine r f| := by
  let w := wedgeDataI r.1 r.2 f
  let n := nOne r.1 r.2 f
  let m := nTwo r.1 r.2 f
  obtain ⟨h1,h2,hA,hB,hK⟩ := native_wedge_data r.1 r.2 f
  change w.p1=invMetricI n at h1
  change w.p2=invMetricI m at h2
  change w.A1= -dotI w.p1 n at hA
  change w.A2= -dotI w.p2 m at hB
  change w.K= -dotI w.p2 n at hK
  have hns : normalSquare n=w.A1 := by simp [normalSquare,hA,h1]
  have hms : normalSquare m=w.A2 := by simp [normalSquare,hB,h2]
  have hreg := (List.all_eq_true.mp ((List.all_eq_true.mp actual_wedge_regular) r hr)) f hf
  unfold wedgeRegular at hreg
  obtain ⟨_,_,hAp,hBp,_,_,hC,_⟩ := of_decide_eq_true hreg
  have hs := (List.all_eq_true.mp ((List.all_eq_true.mp native_wedge_time_orientation) r hr)) f hf
  have hsgn : 0<w.p1.a*w.p2.a*w.K := (of_decide_eq_true hs).2
  have hsym : dotI w.p1 m=dotI w.p2 n := by rw [h1,h2]; simp [dotI,invMetricI];ring
  have hwK : -(dotI (invMetricI n) m:ℝ)=(w.K:ℝ) := by
    rw [←h1,hsym,hK];push_cast;rfl
  have hApR : 0<(w.A1:ℝ) := by exact_mod_cast hAp
  have hBpR : 0<(w.A2:ℝ) := by exact_mod_cast hBp
  have hCR : (w.A1:ℝ)*(w.A2:ℝ)<(w.K:ℝ)^2 := by exact_mod_cast hC
  have hroot : 0<Real.sqrt ((w.A1:ℝ)*(w.A2:ℝ)) := Real.sqrt_pos.2 (mul_pos hApR hBpR)
  have hsign : timeSign n*timeSign m*(w.K:ℝ)=|(w.K:ℝ)| := by
    unfold timeSign
    rw [←h1,←h2]
    exact time_sign_pair _ _ _ hsgn
  constructor
  · change -mink (futureUnit n) (futureUnit m) = |(w.K:ℝ)/Real.sqrt ((w.A1:ℝ)*(w.A2:ℝ))|
    rw [future_pair_cosine n m (by rw [hns];exact hAp) (by rw [hms];exact hBp),
      hns,hms,hwK,hsign,abs_div,abs_of_pos hroot]
  · change 1 < |(w.K:ℝ)/Real.sqrt ((w.A1:ℝ)*(w.A2:ℝ))|
    rw [abs_div,abs_of_pos hroot,lt_div_iff₀ hroot,one_mul]
    have hs2 := Real.sq_sqrt (mul_nonneg hApR.le hBpR.le)
    by_contra! hbad
    have hs3 := (sq_le_sq₀ (abs_nonneg (w.K:ℝ)) hroot.le).2 hbad
    rw [sq_abs,hs2] at hs3
    linarith

/-- Actual normalized native boost at the flat origin gives the
selected oriented geometric angle after restoring twice area. -/
theorem actual_angle_at_zero (r : Nat×Nat) (hr : r∈actualRows)
    (f : Flag) (hf : f∈faceFlags r.1 r.2) (i j : Nat) :
    nativeWedgeBoost r f i j 0 * Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2) =
      selectedAngle r f := by
  let w := wedgeDataI r.1 r.2 f
  let n := nOne r.1 r.2 f
  let m := nTwo r.1 r.2 f
  let E := nativeEdgeD f i j
  obtain ⟨h1,h2,hA,hB,hK⟩ := native_wedge_data r.1 r.2 f
  change w.p1=invMetricI n at h1
  change w.p2=invMetricI m at h2
  change w.A1= -dotI w.p1 n at hA
  change w.A2= -dotI w.p2 m at hB
  change w.K= -dotI w.p2 n at hK
  have hreg := (List.all_eq_true.mp ((List.all_eq_true.mp actual_wedge_regular) r hr)) f hf
  unfold wedgeRegular at hreg
  obtain ⟨_,_,hAp,hBp,_,hGram,_,_⟩ := of_decide_eq_true hreg
  have hs := (List.all_eq_true.mp ((List.all_eq_true.mp native_wedge_time_orientation) r hr)) f hf
  have hneg : w.den<0 := (of_decide_eq_true hs).1
  have hApR : (0:ℝ)<w.A1 := by exact_mod_cast hAp
  have hBpR : (0:ℝ)<w.A2 := by exact_mod_cast hBp
  have hnegR : (w.den:ℝ)<0 := by exact_mod_cast hneg
  have hGramR : (0:ℝ)<hingeGramI r.1 r.2 := by exact_mod_cast hGram
  have hsym : dotI (invMetricI n) m=dotI (invMetricI m) n := by simp [dotI,invMetricI];ring
  have hA0 : gramCurve E (castPoint n) (castPoint n) 0=(w.A1:ℝ)/256 := by
    rw [gram_zero,actual_dual_dot,←h1,hA];push_cast;ring
  have hB0 : gramCurve E (castPoint m) (castPoint m) 0=(w.A2:ℝ)/256 := by
    rw [gram_zero,actual_dual_dot,←h2,hB];push_cast;ring
  have hK0 : gramCurve E (castPoint n) (castPoint m) 0=(w.K:ℝ)/256 := by
    rw [gram_zero,actual_dual_dot,hsym,←h2,hK];push_cast;ring
  have hC : normalizedGram E (castPoint n) (castPoint m) 0=signedCosine r f := by
    unfold normalizedGram signedCosine
    rw [hA0,hB0,hK0,show (w.A1:ℝ)/256*((w.A2:ℝ)/256)=
      (w.A1:ℝ)*(w.A2:ℝ)/(256^2) by ring,
      Real.sqrt_div (by positivity),Real.sqrt_sq (by norm_num : (0:ℝ)≤256)]
    field_simp
    dsimp [w]
    ring
  change signedNormalizedBoost E (castPoint n) (castPoint m)
    ((hingeGramI r.1 r.2:ℝ)/324^2) ((w.den:ℝ)/23328) 0 * _=_
  unfold signedNormalizedBoost selectedAngle
  rw [hC]
  have hd : ¬0<(w.den:ℝ)/23328 := not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hnegR.le (by norm_num))
  rw [orientation,if_neg hd]
  by_cases hC' : 1<signedCosine r f <;> simp [hC'] <;>
    field_simp [(Real.sqrt_pos.2 (show 0<(hingeGramI r.1 r.2:ℝ)/324^2 by positivity)).ne']

/-- The ratio selected by the original oriented boost eigenvalue.
This gives the actual spinor phase, not an independently inserted phase. -/
def selectedRatio (r : Nat×Nat) (f : Flag) : ℝ := Real.exp (selectedAngle r f)

theorem selected_ratio_trace (r : Nat×Nat) (f : Flag) (h : 1 < |signedCosine r f|) :
    selectedRatio r f+(selectedRatio r f)⁻¹ = 2*|signedCosine r f| := by
  have hc : Real.cosh (selectedAngle r f)=|signedCosine r f| := by
    unfold selectedAngle
    by_cases he : 1<signedCosine r f
    · rw [if_pos he,abs_of_pos (by linarith : 0<signedCosine r f),Real.cosh_arcosh he.le]
    · have hneg : 1< -signedCosine r f := by simpa [abs_of_nonpos (show signedCosine r f≤0 by
          by_contra! hpos;rw [abs_of_pos hpos] at h;exact he h)] using h
      rw [if_neg he,Real.cosh_neg,Real.cosh_arcosh hneg.le,abs_of_neg (by linarith)]
  unfold selectedRatio
  rw [←Real.exp_neg]
  have hcosh := Real.cosh_eq (selectedAngle r f)
  linarith

/-- Actual geometric pair of original native shared tetrahedral frames,
with a genuine stationary CP1 spinor and the correct oriented physical
independent-spin phase. No stationary spinor or ratio is a premise. -/
theorem actual_native_critical_face (r : Nat×Nat) (hr : r∈actualRows)
    (f : Flag) (hf : f∈faceFlags r.1 r.2) (gamma j : ℝ) :
    ∃ (X Y : Frame) (z xi eta : Spinor),
      boostGram X = hermitianFour (futureUnit (nOne r.1 r.2 f)) ∧
      boostGram Y = hermitianFour (futureUnit (nTwo r.1 r.2 f)) ∧
      z≠(0,0) ∧ sizeSq xi=1 ∧ sizeSq eta=1 ∧
      lorentzRatio X Y z xi eta=1 ∧ (∀ v,tangentGap X Y z v=0) ∧
      sizeSq (transport Y z)/sizeSq (transport X z)=selectedRatio r f ∧
      HasDerivAt (fun s:ℝ=>localLogWedge gamma s (transport X z) (transport Y z) xi eta)
        (((gamma*selectedAngle r f:ℝ):ℂ)*Complex.I) j := by
  have hReg := (List.all_eq_true.mp ((List.all_eq_true.mp actual_wedge_regular) r hr)) f hf
  unfold wedgeRegular at hReg
  obtain ⟨hExtra,_,_,_,_,_,_,_⟩ := of_decide_eq_true hReg
  obtain ⟨hki,hli⟩ := extra_lt r f hExtra
  let X := flagFrame f (flag_mem_of_face r f hf) (extraPairI r.1 r.2 f).2 hli
  let Y := flagFrame f (flag_mem_of_face r f hf) (extraPairI r.1 r.2 f).1 hki
  have hX : boostGram X=hermitianFour (futureUnit (nOne r.1 r.2 f)) := flagFrame_gram ..
  have hY : boostGram Y=hermitianFour (futureUnit (nTwo r.1 r.2 f)) := flagFrame_gram ..
  obtain ⟨hc,hsep⟩ := actual_future_cosine r hr f hf
  let q := selectedRatio r f
  have hq : 0<q := Real.exp_pos _
  have ht : (boostGram (X⁻¹*Y)).trace=(q:ℂ)+(q:ℂ)⁻¹ := by
    rw [relative_trace_from_normals,hX,hY,normal_trace_pair]
    have hqeq := selected_ratio_trace r f hsep
    have hmul : -2*mink (futureUnit (nOne r.1 r.2 f))
      (futureUnit (nTwo r.1 r.2 f))=q+q⁻¹ := by
        change -2*_ = selectedRatio r f+(selectedRatio r f)⁻¹
        linarith
    rw [hmul]
    push_cast
    rfl
  obtain ⟨z,xi,eta,hz,hxi,heta,hsat,hratio,hcrit,hfront,hback⟩ := geometric_face_exists X Y q hq ht
  refine ⟨X,Y,z,xi,eta,hX,hY,hz,hxi,heta,hsat,hcrit,hratio,?_⟩
  have hd := original_aligned_spin_deriv gamma j
    (transport_ne_zero X hz) (transport_ne_zero Y hz)
  rw [hfront,hback]
  have hu (w : Spinor) : EPRLOriginalSpinAction.unitRay w = SpinFoam.unitRay w := by
    simp [EPRLOriginalSpinAction.unitRay,SpinFoam.unitRay]
  have hd' : EPRLOriginalSpinAction.dualBack (EPRLOriginalSpinAction.unitRay (transport Y z)) =
      reverseRay (SpinFoam.unitRay (transport Y z)) := by rw [hu];rfl
  rw [hu (transport X z),hd',hratio] at hd
  simp only [q,selectedRatio,Real.log_exp] at hd
  exact hd

#print axioms real_native_conormals
#print axioms native_wedge_time_orientation
#print axioms actual_future_cosine
#print axioms actual_angle_at_zero
#print axioms actual_native_critical_face
end
end LQG.Continuum.EPRLNativeCriticalFrames
