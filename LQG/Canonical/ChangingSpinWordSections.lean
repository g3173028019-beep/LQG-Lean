import LQG.Canonical.ChangingSpinPhysicalLaw

/-! Scalar Born laws for a specified creation history, not necessarily the bare
graph. The principal cut includes the ket and all its neighbors even at n=0.
The second moment is the actual unlimited tree column norm. -/
namespace LQG.Canonical.ChangingSpinTree.WordLaw
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology InnerProductSpace

def cut (p:Word) (n:ℕ) := depthCut (p.length+n)
theorem contains (p:Word) (n:ℕ) : p∈cut p n :=
  (cut_depth p _).mpr (by omega)
def basisKet (p:Word) (n:ℕ) : wordSpace (cut p n) :=
  ⟨ket p,kept_mem (contains p n)⟩
def finiteLaw (g:ℝ) (p:Word) (n:ℕ) : ProbabilityMeasure ℝ :=
  ⟨FiniteBorn.law (eigen g (cut p n)) (levels g (cut p n)) (basisKet p n),
   FiniteBorn.normalized _ _ _ (ket_norm p)⟩
theorem keeps_column (g:ℝ) (p:Word) (n:ℕ) :
    sectionH g (cut p n) (ket p)=column g p := by
  let s:=cut p n
  have yes(q:Word)(h:q.length≤p.length+1): q∈s :=
    (cut_depth q _).mpr (by omega)
  have pt:wordCut s (parent p)=parent p:=by
    cases p with
    | nil=>simp [parent]
    | cons b q=>
      change wordCut _ ((hop q b:ℂ) •ket q)=_
      rw [map_smul,cut_kept _ q (yes q (by simp))]
  change wordCut s (precut g s (ket p))=_
  rw [precut_kept g s p (yes p (by omega)),column]
  simp only [map_add,map_smul,cut_kept s p (yes p (by omega)),
    cut_kept s (true::p) (yes _ (by simp)),cut_kept s (false::p) (yes _ (by simp)),pt]
theorem poisson_row (g c r:ℝ) (hr:0<r) (p:Word) (n:ℕ) :
    (∫t,poisson c r t ∂(finiteLaw g p n:Measure ℝ))=
      (finiteGreen g (cut p n) (spectralZ c r) (ket p) p).im := by
  let s:=cut p n;let z:=spectralZ c r;let u:=finiteGreen g s z (ket p)
  have eq:sectionH g s u=z •u+ket p:=finite_eq g c r hr s _
  have nz:z≠0:=fun h'=> (show z.im≠0 by simp [z,spectralZ,hr.ne']) (by rw [h'];rfl)
  have mu:u∈wordSpace s:=by
    apply ((wordSpace s).smul_mem_iff nz).mp
    have a:sectionH g s u-ket p∈wordSpace s:=(wordSpace s).sub_mem (cut_mem s _) (kept_mem (contains p n))
    simpa only [eq,add_sub_cancel_right] using a
  let v:wordSpace s:=⟨u,mu⟩
  have er:restricted g s v=z •v+basisKet p n:=Subtype.ext eq
  have rows(i:Dim s):inner (E:=wordSpace s) ℂ (eigen g s i) (basisKet p n)=
      ((levels g s i:ℂ)-z)*inner (E:=wordSpace s) ℂ (eigen g s i) v:=by
    have lin:inner (E:=wordSpace s) ℂ (eigen g s i) (z •v)=
        z*inner (E:=wordSpace s) ℂ (eigen g s i) v:=inner_smul_right _ _ _
    have e:=diagonal g s v i;rw [er,inner_add_right,lin] at e;linear_combination e
  have im:=finite_im g c r s u
  change (inner ℂ (sectionH g s u-z •u) u).im=_ at im
  rw [eq,add_sub_cancel_left,ket_eval] at im
  exact (FiniteBorn.poisson_eval (eigen g s) (levels g s) v (basisKet p n) c r hr rows).trans im.symm
theorem second (g:ℝ) (p:Word) (n:ℕ) :
    (∫t,t^2 ∂(finiteLaw g p n:Measure ℝ))=‖column g p‖^2:=by
  have e:=FiniteBorn.moment2 (eigen g (cut p n)) (levels g (cut p n))
    (restricted g (cut p n) (basisKet p n)) (basisKet p n) (diagonal g (cut p n) (basisKet p n))
  change (∫t,t^2 ∂(finiteLaw g p n:Measure ℝ))=‖sectionH g (cut p n) (ket p)‖^2 at e
  rwa [keeps_column] at e
#print axioms poisson_row
#print axioms second
end
end LQG.Canonical.ChangingSpinTree.WordLaw
