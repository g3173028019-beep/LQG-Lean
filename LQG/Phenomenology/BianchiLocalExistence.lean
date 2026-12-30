import LQG.Phenomenology.BianchiStiffCharge
import Mathlib.Analysis.ODE.ExistUnique

/-! # Existence on the actual six-dimensional Hamiltonian sheet
The smooth Hamiltonian is the Bianchi-I sine/cosine expression with
massless scalar matter energy pφ²/(2V), in log-triad/charge coordinates.
The vector field is its full symplectic gradient, not interpolated
sample trajectories. The Hamiltonian is conserved on each local flow.
Completeness in proper time is a distinct step.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann
open LQG.Phenomenology.HamiltonFlow LQG.Phenomenology.StiffCharge
open Real Set
open scoped BigOperators
noncomputable section

abbrev Vec := Fin 3→ℝ
abbrev Chart := Vec×Vec
def eU (i : Fin 3) : Chart := (Pi.single i 1,0)
def eZ (i : Fin 3) : Chart := (0,Pi.single i 1)
def bracketScale (M : Model) := 8*Real.pi*M.G*M.γ
def H (M : Model) (p : ℝ) (v : Chart) := chartHamiltonian M (energy p) v.1 v.2

theorem vol_smooth (n : ℕ) : ContDiff ℝ n (fun v:Chart=>chartVolume v.1) := by
  unfold chartVolume;fun_prop

theorem phase_smooth (M : Model) (i : Fin 3) (n : ℕ) :
    ContDiff ℝ n (fun v : Chart=>holonomyPhase M v.1 v.2 i) := by
  apply ContDiff.div (g:=fun v:Chart=>chartVolume v.1) (f:=fun v:Chart=>M.lam*v.2 i)
    (by fun_prop) (vol_smooth n)
  exact fun _=>(exp_pos _).ne'

theorem H_smooth (M : Model) (p : ℝ) (n : ℕ) : ContDiff ℝ n (H M p) := by
  have hv:=vol_smooth n
  have HE : ContDiff ℝ n (fun v:Chart=>energy p (chartVolume v.1)) := by
    unfold energy
    apply ContDiff.div contDiff_const (contDiff_const.mul hv)
    intro v;exact mul_ne_zero (by norm_num) (exp_pos _).ne'
  have hpair (i j l : Fin 3) : ContDiff ℝ n (fun v:Chart=>pairTerm M
      (holonomyPhase M v.1 v.2 i) (holonomyPhase M v.1 v.2 j)
      (holonomyPhase M v.1 v.2 l)) := by
    unfold pairTerm
    have hi:=phase_smooth M i n
    have hj:=phase_smooth M j n
    have hl:=phase_smooth M l n
    exact (hi.sin.mul hj.sin).mul (contDiff_const.sub
      ((contDiff_const.mul (hi.cos.add hl.cos)).mul (hj.cos.add hl.cos)))
  unfold H chartHamiltonian anisotropicConstraint F
  exact ((hv.mul ((hpair 0 1 2).add (hpair 1 2 0) |>.add (hpair 2 0 1))).div_const _).add HE

def drift (M : Model) (p : ℝ) (v : Chart) : Chart :=
  ∑i : Fin 3, (((-(bracketScale M)*(fderiv ℝ (H M p) v) (eZ i)) • eU i)+
      ((bracketScale M*(fderiv ℝ (H M p) v) (eU i)) • eZ i))

theorem smooth_drift (M : Model) (p : ℝ) : ContDiff ℝ 1 (drift M p) := by
  have hg : ContDiff ℝ 1 (fderiv ℝ (H M p)) := (H_smooth M p 2).fderiv_right (by norm_num)
  have hdir (v : Chart) : ContDiff ℝ 1 (fun x:Chart=>(fderiv ℝ (H M p) x) v) :=
    hg.clm_apply contDiff_const
  unfold drift
  apply ContDiff.sum
  intro i _
  exact ((contDiff_const.mul (hdir (eZ i))).smul contDiff_const).add
    ((contDiff_const.mul (hdir (eU i))).smul contDiff_const)

theorem conserved_differential (M : Model) (p : ℝ) (v : Chart) :
    fderiv ℝ (H M p) v (drift M p v)=0 := by
  simp only [drift,map_sum,map_add,map_smul,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  ring

theorem H_along {M : Model} {p t : ℝ} {f : ℝ→Chart}
    (h : HasDerivAt f (drift M p (f t)) t) :
    HasDerivAt ((H M p)∘f) 0 t := by
  have hH := ((H_smooth M p 1).differentiable_one (f t)).hasFDerivAt
  simpa [conserved_differential] using hH.comp_hasDerivAt t h

theorem local_solution (M : Model) (p t₀ : ℝ) (v : Chart) :
    ∃ f : ℝ→Chart, f t₀=v ∧ ∃ ε>0, ∀t∈Ioo (t₀-ε) (t₀+ε),
      HasDerivAt f (drift M p (f t)) t ∧ H M p (f t)=H M p v := by
  obtain ⟨f,hf,ε,hε,hd⟩:=(smooth_drift M p).contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (x₀:=v) t₀
  let I:=Ioo (t₀-ε) (t₀+ε)
  have hC (x) (hx:x∈I) : HasDerivAt (H M p ∘ f) 0 x:=H_along (hd x hx)
  refine ⟨f,hf,ε,hε,?_⟩
  intro t ht
  refine ⟨hd t ht,?_⟩
  have h0 : t₀∈I:=⟨by linarith,by linarith⟩
  have hdiff : DifferentiableOn ℝ (H M p∘f) I := fun x hx=>(hC x hx).differentiableAt.differentiableWithinAt
  have hD (x) (hx:x∈I) : derivWithin (H M p ∘ f) I x=0 :=
    (hC x hx).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hx)
  have he := (convex_Ioo (t₀-ε) (t₀+ε)).is_const_of_fderivWithin_eq_zero hdiff
    (fun x hx=>by simpa using (hC x hx).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hx))
    ht h0
  simpa [hf,Function.comp_def] using he

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.local_solution
