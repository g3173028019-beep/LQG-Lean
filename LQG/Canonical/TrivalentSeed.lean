import LQG.Canonical.TrivalentGauss
import LQG.Geometry.VertexGaugeFlow
import LQG.SpinFoam.AllowedLevels

/-! The Gauss seed required by the adapted open holonomy statement
exists exactly for trivalent triangle- and parity-admissible colours.
Compute the rank from the true SU(2) Haar projector, compact-group spin
characters and their multiplicity-one fusion, not from bracket algebra. -/
namespace LQG.Canonical.ThreeSeed
noncomputable section
open Matrix Finset MeasureTheory
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.VertexGaugeFlow
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.Edge LQG.Canonical.ThreeGauss
set_option backward.isDefEq.respectTransparency false

def space (n:Fin 3→ℕ):Submodule ℂ (Z n) where
  carrier:={v|∀g,LQG.Geometry.VertexGaugeFlow.net n g*ᵥv=v}
  zero_mem' g:=Matrix.mulVec_zero _
  add_mem' ha hb g:=by rw [mulVec_add,ha g,hb g]
  smul_mem' z v hv g:=by rw [mulVec_smul,hv g]

def P (n:Fin 3→ℕ):Mat (SpinBasis n):=fun p q=>∫g,LQG.Geometry.VertexGaugeFlow.net n g p q ∂H

theorem entry_cont (n:Fin 3→ℕ) (p q:SpinBasis n) :
  Continuous (fun g:SU2=>LQG.Geometry.VertexGaugeFlow.net n g p q):=
  continuous_finsetProd _ (fun i _=>(Dc (n i)).matrix_elem (p i) (q i))

theorem left_fix (n:Fin 3→ℕ) (h:SU2):LQG.Geometry.VertexGaugeFlow.net n h*P n=P n:=by
  ext p q
  change (∑u,LQG.Geometry.VertexGaugeFlow.net n h p u*(∫g,LQG.Geometry.VertexGaugeFlow.net n g u q ∂H))=_
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum (f:=fun u g=> LQG.Geometry.VertexGaugeFlow.net n h p u*LQG.Geometry.VertexGaugeFlow.net n g u q) univ
     (fun u _=>(continuous_const.mul (entry_cont n u q)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have e (g:SU2): (∑u,LQG.Geometry.VertexGaugeFlow.net n h p u*LQG.Geometry.VertexGaugeFlow.net n g u q)=LQG.Geometry.VertexGaugeFlow.net n (h*g) p q:=by
    rw [net_mul,Matrix.mul_apply]
  simp_rw [e];exact integral_mul_left_eq_self (μ:=H) (fun g=>LQG.Geometry.VertexGaugeFlow.net n g p q) h

theorem proj (n:Fin 3→ℕ):LinearMap.IsProj (space n) (P n).mulVecLin:=by
  constructor
  · intro v g;change LQG.Geometry.VertexGaugeFlow.net n g*ᵥ(P n*ᵥv)=_
    rw [mulVec_mulVec,left_fix];rfl
  · intro v hv
    funext p
    change (∑q,(∫g,LQG.Geometry.VertexGaugeFlow.net n g p q ∂H)*v q)=v p
    simp_rw [←integral_mul_const]
    rw [←integral_finsetSum (f:=fun q g=> LQG.Geometry.VertexGaugeFlow.net n g p q*v q) univ
      (fun q _=>((entry_cont n p q).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have e (g:SU2): (∑q,LQG.Geometry.VertexGaugeFlow.net n g p q*v q)=v p:=congrFun (hv g) p
    simp_rw [e];simp

theorem trace_char (n:Fin 3→ℕ) (g:SU2): (LQG.Geometry.VertexGaugeFlow.net n g).trace=∏i,character (n i) g:=by
  change (∑p:SpinBasis n,∏i, D (n i) g (p i) (p i))=_
  rw [←Fintype.prod_sum (fun (i:Fin 3) (p:Fin (n i+1))=>D (n i) g p p)];rfl

theorem rank_char (n:Fin 3→ℕ) : (Module.finrank ℂ (space n):ℂ)=∫g,∏i,character (n i) g ∂H:=by
  rw [←(proj n).trace,Matrix.trace_mulVecLin_eq]
  simp_rw [←trace_char]
  unfold P; simp only [Matrix.trace,Matrix.diag_apply]
  exact (integral_finsetSum (f:=fun p g=>LQG.Geometry.VertexGaugeFlow.net n g p p) univ
    (fun p _=>(entry_cont n p p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

private theorem channel_weight (a b c:ℕ) [Decidable (admissibleTriple a b c)]:
    (∫g,(character a g*character b g)*character c g ∂H)=
      (if admissibleTriple a b c then 1 else 0 :ℂ):=by
  classical
  have integrable (k:Channel a b) : Integrable (fun g=>character (sizeAt a b k) g*character c g) H:=
    ((char_cont _).mul (char_cont _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [character_fusion a b,Finset.sum_mul]
  rw [integral_finsetSum (f:=fun (k:Channel a b) g=>character (sizeAt a b k) g*character c g) univ (fun k _=>integrable k)]
  have mom (k:Channel a b): (∫g,character (sizeAt a b k) g*character c g ∂H)=if sizeAt a b k=c then 1 else 0:=by
    simpa only [real_character] using character_orthonormal (sizeAt a b k) c
  simp_rw [mom]
  by_cases h:admissibleTriple a b c
  · let k:=indexAt a b c h
    have hk:sizeAt a b k=c:=indexAt_size _ _ _ h
    have e (j:Channel a b):(sizeAt a b j=c)↔j=k:=by rw [←hk];exact (unique_size a b).eq_iff
    simp [h,e]
  · have none (k:Channel a b):sizeAt a b k≠c:=fun e=>h ((channel_iff a b c).mp ⟨k,e⟩)
    simp [h,none]

theorem rank_exact (n:Fin 3→ℕ) [Decidable (admissibleTriple (n 0) (n 1) (n 2))]:
    Module.finrank ℂ (space n)=if admissibleTriple (n 0) (n 1) (n 2) then 1 else 0:=by
  have e:=rank_char n
  simp only [Fin.prod_univ_three] at e
  try simp_rw [←mul_assoc] at e
  rw [channel_weight] at e
  by_cases h:admissibleTriple (n 0) (n 1) (n 2)
  · rw [if_pos h] at e ⊢;exact_mod_cast e
  · rw [if_neg h] at e ⊢;exact_mod_cast e

theorem actual_seed (n:Fin 3→ℕ) (h:admissibleTriple (n 0) (n 1) (n 2)):
    ∃v:Z n,v≠0∧gauss (geomLegs n) v:=by
  classical
  have hr:0<Module.finrank ℂ (space n):=by rw [rank_exact,if_pos h];decide
  have hh:Nontrivial (space n):=Module.nontrivial_of_finrank_pos hr
  obtain ⟨v,hv⟩:=exists_ne (0:space n)
  exact ⟨v.val,fun e=>hv (Subtype.ext e),fixed_group_gauss n v.val v.property⟩

#print axioms rank_exact
#print axioms actual_seed
end
end LQG.Canonical.ThreeSeed
