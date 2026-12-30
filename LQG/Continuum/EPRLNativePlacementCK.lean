import LQG.Continuum.EPRLNativePlacementPrincipal
import LQG.Continuum.EPRLComplexPlacementQuasisolutions
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

namespace LQG.Continuum.EPRLNativePlacementCK
noncomputable section
set_option maxHeartbeats 600000
open LQG.Continuum.EPRLNativePlacementPrincipal
open scoped BigOperators Matrix Topology

abbrev X := Fin 4→ℂ
abbrev Jet := X×X×(Fin 4→X)×(Fin 3→X)×(Fin 3→Fin 3→X)
def direction (i:Fin 4):X := Pi.single i 1
def first (phi:X→X) (x:X) (i:Fin 4):X := fderiv ℂ phi x (direction i)
def second (phi:X→X) (x:X) (i j:Fin 4):X :=
  fderiv ℂ (fderiv ℂ phi) x (direction i) (direction j)
def jetAt (phi:X→X) (x:X) : Jet :=
  (x,phi x,first phi x,fun i=>second phi x 0 i.succ,fun i j=>second phi x i.succ j.succ)
def initialJet : Jet := (0,0,direction,0,0)

/-- Explicit external standard complex analytic second-order
Cauchy--Kowalevski theorem, specialized only to the affine initial
data and four-component Cauchy problem of the prior native proof.
No new axiom is declared. The user-approved external theorem is an
explicit input. The four pure time second derivatives are excluded from
Jet; all spatial and mixed second derivatives are precisely retained. -/
def ComplexAnalyticCK : Prop :=
  ∀ F:Jet→X,AnalyticAt ℂ F initialJet →
    ∃ (phi:X→X) (U:Set X),
      IsOpen U ∧ 0∈U ∧ AnalyticOnNhd ℂ phi U ∧ jetAt phi 0=initialJet ∧
      (∀ x∈U,x 0=0→phi x=x ∧ first phi x 0=direction 0) ∧
      (∀ x∈U,second phi x 0 0=F (jetAt phi x))

def cPrincipal (optical geometric:Jet→Matrix (Fin 4) (Fin 4) ℂ) (J:Jet) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j=>optical J i j+Complex.I*((gamma:Rat):ℂ)*geometric J i j

theorem actual_coefficient_noncharacteristic (optical geometric:Jet→Matrix (Fin 4) (Fin 4) ℂ)
    (regge0:Matrix (Fin 4) (Fin 4) ℝ)
    (hOpt:∀ i j,(opticalRect i j).Contains (optical initialJet i j))
    (hReg:∀ i j,|regge0 i j-(reggeMid i j:ℝ)|≤(reggeRad i j:ℝ))
    (hReal:∀ i j,geometric initialJet i j=(regge0 i j:ℂ)) :
    (cPrincipal optical geometric initialJet).det≠0 := by
  have he : cPrincipal optical geometric initialJet=actualPrincipal (optical initialJet) regge0 := by
    ext i j
    simp [cPrincipal,actualPrincipal,hReal]
  rw [he]
  exact actual_native_principal_nonzero (optical initialJet) regge0 hOpt hReg

theorem analytic_det_entries (A:Jet→Matrix (Fin 4) (Fin 4) ℂ)
    (h:∀ i j,AnalyticAt ℂ (fun J=>A J i j) initialJet) :
    AnalyticAt ℂ (fun J=>(A J).det) initialJet := by
  simp only [Matrix.det_apply]
  apply Finset.analyticAt_fun_sum
  intro s hs
  have hp : AnalyticAt ℂ (fun J=>∏ i:Fin 4,A J (s i) i) initialJet :=
    Finset.analyticAt_fun_prod _ (fun i hi=>h (s i) i)
  simp only [Units.smul_def,zsmul_eq_mul]
  have hh:=((analyticAt_const : AnalyticAt ℂ (fun _ : Jet=>((Equiv.Perm.sign s:ℤ):ℂ)) initialJet).mul hp)
  change AnalyticAt ℂ (fun J=>((Equiv.Perm.sign s:ℤ):ℂ)*∏ i:Fin 4,A J (s i) i) initialJet at hh
  exact hh

def normalForm (A:Jet→Matrix (Fin 4) (Fin 4) ℂ) (b:Jet→X) (J:Jet) : X :=
    fun i=> -((A J).updateCol i (b J)).det/(A J).det

theorem normal_form_analytic (A:Jet→Matrix (Fin 4) (Fin 4) ℂ) (b:Jet→X)
    (ha:∀ i j,AnalyticAt ℂ (fun J=>A J i j) initialJet)
    (hb:∀ i,AnalyticAt ℂ (fun J=>b J i) initialJet)
    (hd:(A initialJet).det≠0) :
    AnalyticAt ℂ (normalForm A b) initialJet := by
  apply AnalyticAt.pi
  intro i
  have hu (j k:Fin 4) : AnalyticAt ℂ (fun J=>(A J).updateCol i (b J) j k) initialJet := by
    by_cases hk:k=i
    · subst k
      simp only [Matrix.updateCol_self]
      exact hb j
    · simp only [Matrix.updateCol_ne hk]
      exact ha j k
  exact ((analytic_det_entries _ hu).neg).div (analytic_det_entries A ha) hd

theorem normal_form_solves (A:Jet→Matrix (Fin 4) (Fin 4) ℂ) (b:Jet→X) (J:Jet)
    (hd:(A J).det≠0) : A J *ᵥ normalForm A b J+b J=0 := by
  have he:normalForm A b J=(-(A J).det⁻¹) • (Matrix.cramer (A J) (b J)) := by
    funext i
    simp [normalForm,Matrix.cramer_apply,Pi.smul_apply,div_eq_mul_inv]
    ring
  rw [he,Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul]
  rw [show (-(A J).det⁻¹)*(A J).det=(-1:ℂ) by rw [neg_mul,inv_mul_cancel₀ hd]]
  simp

theorem actual_jet_continuous (phi:X→X) (hphi:AnalyticAt ℂ phi 0) :
    ContinuousAt (jetAt phi) 0 := by
  have h2 : ContDiffAt ℂ 2 phi 0 := hphi.contDiffAt
  have h1 : ContDiffAt ℂ 1 (fderiv ℂ phi) 0:=h2.fderiv_right (by decide)
  have hd1 : ContinuousAt (fderiv ℂ phi) 0:=h1.continuousAt
  have h00 : ContDiffAt ℂ 0 (fderiv ℂ (fderiv ℂ phi)) 0:=h1.fderiv_right (by decide)
  have hd2 : ContinuousAt (fderiv ℂ (fderiv ℂ phi)) 0:=h00.continuousAt
  have hd (i:Fin 4):ContinuousAt (fun x=>first phi x i) 0 :=
    hd1.clm_apply continuousAt_const
  have hdd (i j:Fin 4):ContinuousAt (fun x=>second phi x i j) 0 :=
    (hd2.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hfirst : ContinuousAt (fun x=>first phi x) 0 := continuousAt_pi.2 hd
  have hmixed : ContinuousAt (fun x=>fun i:Fin 3=>second phi x 0 i.succ) 0 :=
    continuousAt_pi.2 (fun i=>hdd 0 i.succ)
  have hspatial : ContinuousAt (fun x=>fun i j:Fin 3=>second phi x i.succ j.succ) 0 :=
    continuousAt_pi.2 (fun i=>continuousAt_pi.2 (fun j=>hdd i.succ j.succ))
  have htail := hmixed.prodMk hspatial
  have htail2 := hfirst.prodMk htail
  have htail3 := hphi.continuousAt.prodMk htail2
  exact continuousAt_id.prodMk htail3

/-- Apply the explicit standard external CK theorem to the actual
native combined C0+i gamma S2 coefficient fields of the prior analytic
proof. The time-principal at the real reference jet is derived from
its archived optical/Regge rectangles, rather than postulated
noncharacteristic. The normal form is constructed and proved
holomorphic using the literal determinant and Cramer numerators.
The source is the original lower-jet coefficient field, not a newly
chosen source for a surrogate equation. -/
theorem actual_native_complex_placement
    (CK:ComplexAnalyticCK)
    (optical geometric:Jet→Matrix (Fin 4) (Fin 4) ℂ) (source:Jet→X)
    (regge0:Matrix (Fin 4) (Fin 4) ℝ)
    (hOpt:∀ i j,(opticalRect i j).Contains (optical initialJet i j))
    (hReg:∀ i j,|regge0 i j-(reggeMid i j:ℝ)|≤(reggeRad i j:ℝ))
    (hReal:∀ i j,geometric initialJet i j=(regge0 i j:ℂ))
    (hO:∀ i j,AnalyticAt ℂ (fun J=>optical J i j) initialJet)
    (hG:∀ i j,AnalyticAt ℂ (fun J=>geometric J i j) initialJet)
    (hS:∀ i,AnalyticAt ℂ (fun J=>source J i) initialJet) :
    ∃ (phi:X→X) (U:Set X),
      IsOpen U ∧ 0∈U ∧ AnalyticOnNhd ℂ phi U ∧ jetAt phi 0=initialJet ∧
      (∀ x∈U,x 0=0→phi x=x ∧ first phi x 0=direction 0) ∧
      (∀ x∈U,(cPrincipal optical geometric (jetAt phi x)).det≠0 ∧
        cPrincipal optical geometric (jetAt phi x) *ᵥ second phi x 0 0+source (jetAt phi x)=0) := by
  let A:=cPrincipal optical geometric
  have hd:(A initialJet).det≠0:=actual_coefficient_noncharacteristic optical geometric regge0 hOpt hReg hReal
  have ha (i j:Fin 4):AnalyticAt ℂ (fun J=>A J i j) initialJet := by
    unfold A cPrincipal
    exact (hO i j).add ((analyticAt_const : AnalyticAt ℂ (fun _ : Jet=>Complex.I*((gamma:Rat):ℂ)) initialJet).mul (hG i j))
  have hNF:=normal_form_analytic A source ha hS hd
  obtain ⟨phi,U,hU,hzero,hphi,hJ,hdata,heq⟩ := CK (normalForm A source) hNF
  have hcont:=actual_jet_continuous phi (hphi 0 hzero)
  have hdet:=analytic_det_entries A ha
  have hc:ContinuousAt (fun x=>(A (jetAt phi x)).det) 0 := by
    have hp:ContinuousAt (fun J=>(A J).det) (jetAt phi 0) := by rw [hJ]; exact hdet.continuousAt
    exact hp.comp hcont
  have hn0:(A (jetAt phi 0)).det≠0:= by rw [hJ]; exact hd
  have hn:=hc.eventually_ne hn0
  obtain ⟨W,hsub,hopen,hW⟩ := mem_nhds_iff.mp hn
  refine ⟨phi,U∩W,hU.inter hopen,⟨hzero,hW⟩,?_,hJ,?_,?_⟩
  · intro x hx
    exact hphi x hx.1
  · intro x hx ht
    exact hdata x hx.1 ht
  · intro x hx
    have hdetx : (A (jetAt phi x)).det≠0 := hsub hx.2
    refine ⟨hdetx,?_⟩
    rw [heq x hx.1]
    exact normal_form_solves A source (jetAt phi x) hdetx

#print axioms actual_coefficient_noncharacteristic
#print axioms normal_form_analytic
#print axioms actual_native_complex_placement
end
end LQG.Continuum.EPRLNativePlacementCK
