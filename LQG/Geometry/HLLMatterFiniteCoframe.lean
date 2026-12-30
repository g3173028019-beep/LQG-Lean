import LQG.Geometry.HLLMatterAdjointCoefficients
import LQG.Geometry.HLLActualCurrentMeter
import LQG.Geometry.HLLMatterBlockGauge

/-! The finite source magnetic transformation of the actual centered
flux words and their inverse-volume calibration, using the exact
fundamental group adjoint coefficients. -/
namespace LQG.Geometry.HLLMatterFiniteCoframe
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.SpinDiff LQG.Kinematics.ALStarGauge
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite LQG.Geometry.FiniteLegLift LQG.Geometry.FiniteLegGauss
open LQG.Geometry.ActualVolume
open LQG.Geometry.HLLActualCurrentMeter LQG.Geometry.HLLMatterAngularCovariance
open LQG.Geometry.HLLMatterAdjointCoefficients
open LQG.Geometry.PauliGrasp (Axis)
noncomputable section
set_option maxHeartbeats 500000
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] (Γ : Graph V E)

private theorem small_add (n : ℕ) (A B : Two) : small n (A+B)=small n A+small n B := by
  have hs (i : Fin n) : slot i (A+B)=slot i A+slot i B := by
    ext p q
    simp [slot_entry,mul_add]
  rw [small,small,small]
  simp only [full,hs,Finset.sum_add_distrib,Matrix.mul_add,Matrix.add_mul]

private theorem place_add (n : E→ℕ) (e : E) (A B : Matrix (Fin (n e+1)) (Fin (n e+1)) ℂ) :
    place (dim n) e (A+B)=place (dim n) e A+place (dim n) e B := by
  ext a b
  simp only [place,Matrix.add_apply]
  split_ifs <;> simp

def physAxis (a : Fin 3) : Axis := if a=0 then .x else if a=1 then .y else .z

def angularT (n : E→ℕ) (s : Fin 6 ↪ E) (c : ℝ) (i a : Fin 3) : Mat (SpinBasis n) :=
  (angular n s c i (physAxis a))ᵀ

theorem angularT_eq (n : E→ℕ) (s : Fin 6 ↪ E) (c : ℝ) (i a : Fin 3) :
    angularT n s c i a =
      (c:ℂ) • ((place (dim n) (s (plusArm i)) (small (n (s (plusArm i))) (HLLMatterAdjointCoefficients.H a)))ᵀ -
       (place (dim n) (s (minusArm i)) (small (n (s (minusArm i))) (HLLMatterAdjointCoefficients.H a)))ᵀ) := by
  fin_cases a <;> simp [angularT,angular,physAxis,HLLMatterAdjointCoefficients.H,geomLegs,
    LQG.Geometry.SpinParity.localSpin,LQG.Geometry.SpinParity.index,
    LQG.Kinematics.Graph.SpinDiff.J,lifted] <;> rfl

/-- Each actual source angular component transforms by the true
adjoint coefficients obtained from the same fundamental SU(2)
matrix. All other edges are genuine spectators. -/
theorem angularTransport (n : E→ℕ) (s : Fin 6 ↪ E) (v : V)
    (hs : ∀ j,Γ.source (s j)=v) (g : V→SU2) (c : ℝ) (i a : Fin 3) :
    sourceMatrix Γ n g * angularT n s c i a =
      (∑ b : Fin 3, coeff (g v).val a b • angularT n s c i b)*sourceMatrix Γ n g := by
  let q := (g v).val
  let S := sourceMatrix Γ n g
  have hq : q*star q=1 := LQG.Canonical.HLLActualCoreGaugeAction.specialUnitary_right (g v)
  have ht (e : E) (he : Γ.source e=v) :
      S*(place (dim n) e (small (n e) (HLLMatterAdjointCoefficients.H a)))ᵀ =
      (∑ b : Fin 3,coeff q a b • (place (dim n) e (small (n e) (HLLMatterAdjointCoefficients.H b)))ᵀ)*S := by
    have hh : HLLMatterAdjointCoefficients.H a*q=q*(star q*HLLMatterAdjointCoefficients.H a*q) := by
      rw [←Matrix.mul_assoc q (star q*HLLMatterAdjointCoefficients.H a) q,
        ←Matrix.mul_assoc q (star q) (HLLMatterAdjointCoefficients.H a),hq,Matrix.one_mul]
    have hx := sourceTranspose_angular_transport n (fun e=>g (Γ.source e)) e
      (HLLMatterAdjointCoefficients.H a) (star q*HLLMatterAdjointCoefficients.H a*q)
      (by rw [he]; exact hh)
    change S*(place (dim n) e (small (n e) (HLLMatterAdjointCoefficients.H a)))ᵀ =
      (place (dim n) e (small (n e) (star q*HLLMatterAdjointCoefficients.H a*q)))ᵀ*S at hx
    rw [hx,lowerBasis q hq a,Fin.sum_univ_three,small_add,small_add,small_smul,small_smul,small_smul,
      place_add,place_add,place_smul,place_smul,place_smul,transpose_add,transpose_add,
      transpose_smul,transpose_smul,transpose_smul,Fin.sum_univ_three]
  let P := fun b : Fin 3=>(place (dim n) (s (plusArm i))
    (small (n (s (plusArm i))) (HLLMatterAdjointCoefficients.H b)))ᵀ
  let M := fun b : Fin 3=>(place (dim n) (s (minusArm i))
    (small (n (s (minusArm i))) (HLLMatterAdjointCoefficients.H b)))ᵀ
  have hP : S*P a=(∑ b,coeff q a b • P b)*S := ht _ (hs _)
  have hM : S*M a=(∑ b,coeff q a b • M b)*S := ht _ (hs _)
  simp_rw [angularT_eq]
  change S*((c:ℂ) • (P a-M a))=(∑ b,coeff q a b • ((c:ℂ) • (P b-M b)))*S
  rw [Matrix.mul_smul,Matrix.mul_sub,hP,hM,←Matrix.sub_mul,←Finset.sum_sub_distrib,
    ←Matrix.smul_mul,Finset.smul_sum]
  apply congrArg (fun X : Mat (SpinBasis n)=>X*S)
  apply Finset.sum_congr rfl
  intro b _
  rw [←smul_sub]
  exact smul_comm (c:ℂ) (coeff q a b) _

/-- The actual scalar reciprocal-volume calibration commutes with
the full physical source rotation even at the zero-volume sector. -/
theorem inverseCalibrationCommutes (κ μ : ℝ) (n : E→ℕ)
    (T : E→LQG.Geometry.FluxTetrahedron.V) (v : V)
    (hT : ∀ e,T e≠0→Γ.source e=v) (g : V→SU2)
    (r : ℝ→ℝ) (hr : Continuous r) :
    Commute (sourceMatrix Γ n g) (cfc (fun q=>r (shape κ q/μ^3)) (actualQ n T)) := by
  have h := sourceFamilyTranspose_commutes_volume κ n T (fun e=>g (Γ.source e)) (g v)
    (fun e he=>congrArg g (hT e he))
  have hc := h.symm.cfc_real (fun q=>r (q/μ^3))
  have hcomp : cfc (fun q=>r (shape κ q/μ^3)) (actualQ n T)=
      cfc (fun q=>r (q/μ^3)) (Vop κ n T) := by
    unfold Vop
    rw [←cfc_comp' (fun q : ℝ=>r (q/μ^3)) (shape κ) (actualQ n T)
      (hr.comp (continuous_id.div_const _)).continuousOn (by unfold shape;fun_prop)
      (LQG.Geometry.ActualVolume.herm n T).isSelfAdjoint]
  rw [hcomp]
  exact hc.symm

def crossFin {m : Type} [Fintype m] [DecidableEq m]
    (A B : Fin 3→Mat m) (a : Fin 3) : Mat m :=
  ∑ b : Fin 3,∑ c : Fin 3,eps a b c • (A b*B c)

private theorem eps_cycle (a b c : Fin 3) : eps a b c=eps b c a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [eps]

private theorem swap4 {M : Type*} [AddCommMonoid M] (F : Fin 3→Fin 3→Fin 3→Fin 3→M) :
    (∑ b,∑ c,∑ d,∑ e,F b c d e)=(∑ d,∑ e,∑ b,∑ c,F b c d e) := by
  calc
    _ = ∑ b,∑ d,∑ c,∑ e,F b c d e := by
      apply Finset.sum_congr rfl; intro b _; exact Finset.sum_comm
    _ = ∑ d,∑ b,∑ c,∑ e,F b c d e := Finset.sum_comm
    _ = ∑ d,∑ b,∑ e,∑ c,F b c d e := by
      apply Finset.sum_congr rfl; intro d _
      apply Finset.sum_congr rfl; intro b _; exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro d _; exact Finset.sum_comm

theorem crossTransport {m : Type} [Fintype m] [DecidableEq m]
    (S : Mat m) (A B : Fin 3→Mat m) (q : Two) (hq : star q*q=1)
    (hA : ∀ a,S*A a=(∑ b,coeff q a b • A b)*S)
    (hB : ∀ a,S*B a=(∑ b,coeff q a b • B b)*S) (a : Fin 3) :
    S*crossFin A B a=(∑ f,coeff q a f • crossFin A B f)*S := by
  have hab (b c : Fin 3) :
      S*(A b*B c)=((∑ d,coeff q b d • A d)*(∑ e,coeff q c e • B e))*S := by
    rw [←Matrix.mul_assoc,hA,Matrix.mul_assoc,hB,←Matrix.mul_assoc]
  have hL :
      S*crossFin A B a =
        (∑ b,∑ c,∑ d,∑ e,(eps a b c*coeff q b d*coeff q c e) • (A d*B e))*S := by
    unfold crossFin
    simp only [Finset.mul_sum,Matrix.mul_smul,hab,←Matrix.smul_mul,Finset.sum_mul_sum,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,Finset.smul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    ring
  have hcoeff (d e : Fin 3) :
      (∑ b,∑ c,eps a b c*coeff q b d*coeff q c e)=∑ f,coeff q a f*eps f d e := by
    calc
      _ = ∑ b,∑ c,coeff q b d*coeff q c e*eps b c a := by
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro c _
        rw [eps_cycle a b c]
        ring
      _ = ∑ f,eps d e f*coeff q a f := rotation_cross q hq a d e
      _ = _ := by
        apply Finset.sum_congr rfl
        intro f _
        rw [eps_cycle f d e,mul_comm]
  rw [hL,swap4]
  apply congrArg (fun X : Mat m=>X*S)
  simp_rw [←Finset.sum_smul,hcoeff,Finset.sum_smul]
  calc
    (∑ d,∑ e,∑ f,(coeff q a f*eps f d e) • (A d*B e)) =
      ∑ d,∑ f,∑ e,(coeff q a f*eps f d e) • (A d*B e) := by
        apply Finset.sum_congr rfl; intro d _; exact Finset.sum_comm
    _ = ∑ f,∑ d,∑ e,(coeff q a f*eps f d e) • (A d*B e) := Finset.sum_comm
    _ = _ := by simp only [crossFin,Finset.smul_sum,smul_smul]

theorem cofactorT_eq (n : E→ℕ) (s : Fin 6 ↪ E) (c : ℝ) (i a : Fin 3) :
    (cofactor n s c i (physAxis a))ᵀ=
      crossFin (angularT n s c (i+1)) (angularT n s c (i+2)) a := by
  have h (u v : Axis) :
      (angular n s c (i+2) v)ᵀ*(angular n s c (i+1) u)ᵀ =
      (angular n s c (i+1) u)ᵀ*(angular n s c (i+2) v)ᵀ := by
    have hh := congrArg Matrix.transpose (angular_commute n s c (i+1) (i+2)
      (by decide +revert) u v).eq
    simpa only [Matrix.transpose_mul] using hh
  fin_cases a <;>
    simp [cofactor,physAxis,LQG.Geometry.WedgeFlux.crossOp,transpose_sub,transpose_mul,
      h,crossFin,angularT,Fin.sum_univ_three,eps] <;> abel

private theorem symTransport {m : Type} [Fintype m] [DecidableEq m] (S R : Mat m)
    (Q : Fin 3→Mat m) (q : Two) (hR : S*R=R*S)
    (hQ : ∀ a,S*Q a=(∑ b,coeff q a b • Q b)*S) (a : Fin 3) :
    S*(((1/2:ℝ):ℂ) • (R*Q a+Q a*R)) =
      (∑ b,coeff q a b • (((1/2:ℝ):ℂ) • (R*Q b+Q b*R)))*S := by
  have h₁ : S*(R*Q a)=(∑ b,coeff q a b • (R*Q b))*S := by
    rw [←Matrix.mul_assoc,hR,Matrix.mul_assoc,hQ,←Matrix.mul_assoc,Finset.mul_sum]
    simp only [Matrix.mul_smul]
  have h₂ : S*(Q a*R)=(∑ b,coeff q a b • (Q b*R))*S := by
    rw [←Matrix.mul_assoc,hQ,Matrix.mul_assoc,hR,←Matrix.mul_assoc,Finset.sum_mul]
    simp only [Matrix.smul_mul]
  rw [Matrix.mul_smul,Matrix.mul_add,h₁,h₂,←Matrix.add_mul,←Finset.sum_add_distrib,
    ←Matrix.smul_mul,Finset.smul_sum]
  apply congrArg (fun X : Mat m=>X*S)
  apply Finset.sum_congr rfl
  intro b _
  rw [←smul_add]
  exact smul_comm ((1/2:ℝ):ℂ) (coeff q a b) _

/-- The true physical source magnetic coframe after its reciprocal
volume calibration transforms in the genuine adjoint representation,
with no assertion of covariance as an input. -/
theorem coframeTransport (n : E→ℕ) (s : Fin 6 ↪ E) (v : V)
    (hs : ∀ j,Γ.source (s j)=v) (g : V→SU2) (κ μ c : ℝ) (i a : Fin 3)
    (T : E→LQG.Geometry.FluxTetrahedron.V) (hT : ∀ e,T e≠0→Γ.source e=v)
    (r : ℝ→ℝ) (hr : Continuous r) :
    sourceMatrix Γ n g * actualCoframeMat n s κ μ c T r i (physAxis a)=
      (∑ b,coeff (g v).val a b • actualCoframeMat n s κ μ c T r i (physAxis b))*
      sourceMatrix Γ n g := by
  let S := sourceMatrix Γ n g
  let R := cfc (fun q=>r (shape κ q/μ^3)) (actualQ n T)
  let Q := fun a : Fin 3=>(cofactor n s c i (physAxis a))ᵀ
  have hR : S*R=R*S := (inverseCalibrationCommutes Γ κ μ n T v hT g r hr).eq
  have hQ (a : Fin 3) : S*Q a=(∑ b,coeff (g v).val a b • Q b)*S := by
    simp only [Q,cofactorT_eq]
    exact crossTransport S _ _ (g v).val (LQG.Canonical.HLLActualCoreGaugeAction.specialUnitary_left (g v))
      (angularTransport Γ n s v hs g c (i+1)) (angularTransport Γ n s v hs g c (i+2)) a
  exact symTransport S R Q (g v).val hR hQ a

#print axioms angularTransport
#print axioms inverseCalibrationCommutes
#print axioms coframeTransport
end
end LQG.Geometry.HLLMatterFiniteCoframe
