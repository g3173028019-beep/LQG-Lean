import LQG.Canonical.HLLActualFullCutMaps
import LQG.Geometry.PhysicalGraspCasimir

/-! Exact operator norm of the group-derived flux on the whole
normalized Haar spin cut, with every target magnetic multiplicity
retained. Uses true Casimir and the nonnegative scalar complement. -/
namespace LQG.Canonical.HLLActualCutScalarBounds
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.Kinematics.ALStarVolume
open LQG.Geometry.ActualAL LQG.Geometry.PauliGrasp LQG.Geometry.PhysicalGraspCasimir
open HLLActualRawMagneticAlgebra HLLActualFullCutMaps HLLActualHolonomyBandGrowth HLLActualSpinCutProjection
open HLLActualGaussSpinCore HLLClosedGraphCutLimit ReducedDustSpinCore
open Matrix ContinuousLinearMap
open scoped Matrix InnerProductSpace
noncomputable section
variable {E : Type} [Fintype E] [LinearOrder E]

def capColor (n : E→ℕ) := Finset.univ.sup n

theorem mMap_same_on_cut (F G : MatFamily E) (J : ℕ)
    (h : ∀ n,capColor n≤J → F n=G n) (x : preCore (E:=E)) (hx : x.val∈Cut E J) :
    mMap F x=mMap G x := by
  have hs : ∀ z (hz : z∈Cut E J),
      mMap F ⟨z,cut_le_core _ _ _ hz⟩=mMap G ⟨z,cut_le_core _ _ _ hz⟩ := by
    intro z hz
    change z∈cut (basis E) rawCap J at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s,hs,rfl⟩ := hz
      obtain ⟨⟨n,t,a⟩,rfl⟩ := (labelEquiv E).surjective s
      have he : (⟨basis E (label E ⟨n,t,a⟩),cut_le_core _ _ _ (Submodule.subset_span ⟨_,hs,rfl⟩)⟩:preCore (E:=E))=rawCore' n t a :=
        Subtype.ext (spinBasis_coe _ _).symm
      change mMap F ⟨basis E (label E ⟨n,t,a⟩),_⟩=mMap G ⟨basis E (label E ⟨n,t,a⟩),_⟩
      rw [he,mMap_raw,mMap_raw]
      have hn : capColor n≤J := hs
      simp [mColumn,h n hn]
    | zero =>
      change mMap F 0=mMap G 0
      simp
    | add x y hx hy ihx ihy =>
      rw [show (⟨x+y,cut_le_core _ _ _ (Submodule.add_mem _ hx hy)⟩:preCore (E:=E)) =
        (⟨x,cut_le_core _ _ _ hx⟩:preCore (E:=E)) + ⟨y,cut_le_core _ _ _ hy⟩ from rfl,
        map_add,map_add,ihx,ihy]
    | smul c x hx ih =>
      rw [show (⟨c•x,cut_le_core _ _ _ (Submodule.smul_mem _ c hx)⟩:preCore (E:=E)) =
        c • (⟨x,cut_le_core _ _ _ hx⟩:preCore (E:=E)) from rfl,map_smul,map_smul,ih]
  exact hs x.val hx

theorem mCut_same (F G : MatFamily E) (J : ℕ)
    (h : ∀ n,capColor n≤J→F n=G n) : mCut J F=mCut J G := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change ((mMap F (cutInclusion (basis E) rawCap J x)):Space E) =
    ((mMap G (cutInclusion (basis E) rawCap J x)):Space E)
  rw [mMap_same_on_cut F G J h _ x.property]

theorem mCut_sub (J : ℕ) (F G : MatFamily E) :
    mCut J (fun n=>F n-G n)=mCut J F-mCut J G := by
  rw [show (fun n:E→ℕ=>F n-G n)=(fun n=>F n+(-1:ℂ)•G n) by funext n; simp [sub_eq_add_neg],
    mCut_add,mCut_smul]
  change mCut J F + ((-1:ℂ) • mCut J G)=mCut J F-mCut J G
  rw [sub_eq_add_neg]
  first | exact congrArg (fun x=>mCut J F+x) (neg_one_smul ℂ (mCut J G)) | exact congrArg (fun x=>mCut J F+x) (neg_one_smul ℝ (mCut J G))

theorem mCut_sum {ι : Type*} (J : ℕ) (s : Finset ι) (F : ι→MatFamily E) :
    mCut J (fun n=>∑ i∈s,F i n)=∑ i∈s,mCut J (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : (fun n : E→ℕ=>(0:Matrix (SpinBasis n) (SpinBasis n) ℂ))=
        fun n=>(0:ℂ)•(1:Matrix (SpinBasis n) (SpinBasis n) ℂ) := by funext n;simp
    simp [h,mCut_smul,mCut_one]
    first | exact zero_smul ℂ (1:Cut E J→L[ℂ] Cut E J) | exact zero_smul ℝ (1:Cut E J→L[ℂ] Cut E J)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [mCut_add,ih]

def scalarCut (J : ℕ) (c : (E→ℕ)→ℝ) : Cut E J→L[ℂ] Cut E J :=
  mCut J (fun n=>(c n:ℂ) • (1:Matrix (SpinBasis n) (SpinBasis n) ℂ))

theorem scalarCut_nonnegative (J : ℕ) (c : (E→ℕ)→ℝ) (hc : ∀ n,0≤c n) (x : Cut E J) :
    0≤(inner ℂ x (scalarCut J c x)).re := by
  let R : MatFamily E := fun n => ((Real.sqrt (c n):ℝ):ℂ) • (1:Matrix (SpinBasis n) (SpinBasis n) ℂ)
  have hR n : (R n)ᴴ=R n := by simp [R,Matrix.conjTranspose_smul]
  have he : (fun n=>R n*R n)=(fun n=>(c n:ℂ) • (1:Matrix (SpinBasis n) (SpinBasis n) ℂ)) := by
    funext n
    dsimp [R]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,Real.mul_self_sqrt (hc n)]
  rw [scalarCut,←he,mCut_mul]
  change 0≤(inner ℂ x (mCut J R (mCut J R x))).re
  rw [←mCut_symmetric J R hR]
  exact @inner_self_nonneg ℂ (Cut E J) _ _ _ (mCut J R x)

def coeff (n : ℕ) : ℝ := (n:ℝ)/2*((n:ℝ)/2+1)

theorem spinCoeff_eq (n : ℕ) : spinCoeff n=(coeff n:ℂ) := by
  unfold spinCoeff coeff
  push_cast
  rfl

theorem cut_flux_casimir (J : ℕ) (e : E) :
    fluxCut J e .x*fluxCut J e .x + fluxCut J e .y*fluxCut J e .y +
      fluxCut J e .z*fluxCut J e .z=scalarCut J (fun n=>coeff (n e)) := by
  simp only [fluxCut,scalarCut,←mCut_mul,←mCut_add]
  congr 1
  funext n
  rw [←spinCoeff_eq]
  exact geom_leg_casimir n e

theorem cut_flux_symmetric (J : ℕ) (e : E) (a : Axis) (x y : Cut E J) :
    inner ℂ (fluxCut J e a x) y=inner ℂ x (fluxCut J e a y) :=
  mCut_symmetric J _ (fun n=>legs_herm n e a) x y

theorem cut_flux_squares (J : ℕ) (e : E) (x : Cut E J) :
    ‖fluxCut J e .x x‖^2+‖fluxCut J e .y x‖^2+‖fluxCut J e .z x‖^2 =
      (inner ℂ x (scalarCut J (fun n=>coeff (n e)) x)).re := by
  have hc := congrArg (fun A : Cut E J→L[ℂ] Cut E J => inner ℂ x (A x)) (cut_flux_casimir J e)
  change inner ℂ x (fluxCut J e .x (fluxCut J e .x x)+fluxCut J e .y (fluxCut J e .y x)+
    fluxCut J e .z (fluxCut J e .z x))=_ at hc
  have h (a : Axis) : inner ℂ x (fluxCut J e a (fluxCut J e a x)) =
      inner ℂ (fluxCut J e a x) (fluxCut J e a x) :=
    (cut_flux_symmetric J e a x (fluxCut J e a x)).symm
  rw [inner_add_right,inner_add_right,h .x,h .y,h .z] at hc
  have hre (u : Cut E J) : (inner ℂ u u).re=‖u‖^2 :=
    @inner_self_eq_norm_sq ℂ (Cut E J) _ _ _ u
  simpa only [Complex.add_re,hre] using congrArg Complex.re hc

theorem cut_flux_norm (J : ℕ) (e : E) (a : Axis) : ‖fluxCut J e a‖≤(J:ℝ)+1 := by
  refine opNorm_le_bound (f:=fluxCut J e a) (by positivity) ?_
  intro x
  let c : (E→ℕ)→ℝ := fun n=>max 0 (((J:ℝ)+1)^2-coeff (n e))
  have hc : ∀ n,0≤c n := fun n=>le_max_left _ _
  have hs := scalarCut_nonnegative J c hc x
  have hce : scalarCut J c = (((J:ℝ)+1)^2 : ℂ) • 1 - scalarCut J (fun n=>coeff (n e)) := by
    simp only [scalarCut,←mCut_one,←mCut_smul,←mCut_sub]
    apply mCut_same
    intro n hn
    have hn' : n e≤J := (Finset.le_sup (f:=n) (Finset.mem_univ e)).trans hn
    have hn'' : (n e:ℝ)≤J := by exact_mod_cast hn'
    have he : coeff (n e)≤((J:ℝ)+1)^2 := by
      unfold coeff
      nlinarith [show 0≤(n e:ℝ) by positivity,show 0≤(J:ℝ) by positivity,
        mul_nonneg (sub_nonneg.mpr hn'') (show 0≤(J:ℝ)+(n e:ℝ) by positivity)]
    dsimp [c]
    rw [max_eq_right (sub_nonneg.mpr he),sub_smul]
    congr 1
    rw [←algebraMap_smul ℝ (((J:ℝ)+1)^2) (1:Matrix (SpinBasis n) (SpinBasis n) ℂ)]
    rw [map_pow,map_add,map_natCast,map_one]
    first | rfl | (ext i j; simp [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul])

  rw [hce] at hs
  change 0≤(inner ℂ x ((((J:ℝ)+1)^2 : ℂ) • x - scalarCut J (fun n=>coeff (n e)) x)).re at hs
  rw [inner_sub_right,inner_smul_right,Complex.sub_re,Complex.mul_re] at hs
  have hcoef : (((J:ℝ)+1)^2 : ℂ)=((((J:ℝ)+1)^2:ℝ):ℂ) := by push_cast;rfl
  rw [hcoef,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hs
  have hre : (inner ℂ x x).re=‖x‖^2 := @inner_self_eq_norm_sq ℂ (Cut E J) _ _ _ x
  rw [hre] at hs
  have hsum := cut_flux_squares J e x
  have ha : ‖fluxCut J e a x‖^2≤((J:ℝ)+1)^2*‖x‖^2 := by
    cases a <;> nlinarith [sq_nonneg ‖fluxCut J e .x x‖,sq_nonneg ‖fluxCut J e .y x‖,
      sq_nonneg ‖fluxCut J e .z x‖]
  rw [←mul_pow] at ha
  exact le_of_sq_le_sq ha (by positivity)

#print axioms cut_flux_casimir
#print axioms cut_flux_norm
end
end LQG.Canonical.HLLActualCutScalarBounds
