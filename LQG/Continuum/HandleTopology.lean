import LQG.Continuum.MatrixFourier
/-! A real surface topology test beyond a straight chain of plaquettes:
integrate the four-letter commutator word of one orientable handle over
two independent normalized SU(2) Haar edge holonomies. Compare Witten,
Commun. Math. Phys. 141 (1991), DOI 10.1007/BF02100009 (2D Yang–Mills).
No 4D constrained EPRL handle amplitude is identified with this Haar word. -/
noncomputable section
open MeasureTheory Matrix
open scoped Matrix
namespace LQG.Continuum.MatrixClass
open LQG.Kinematics.Graph

def handleWord (x y:SU2) := (x*y*x⁻¹)*y⁻¹
def handle (f:SU2→ℂ) (a:SU2) := ∫ y:SU2,(∫ x:SU2,f (a*handleWord x y) ∂H) ∂H

theorem handle_inner (n:ℕ) (a y:SU2) :
    Spin.mean (m:=n) (n:=n) (fun x:SU2=>Spin.D n (a*handleWord x y)) =
      (Spin.character n y/(n+1:ℂ)) • (Spin.D n a*Spin.D n y⁻¹) := by
  let F:=fun x:SU2=>Spin.D n (a*(x*y*x⁻¹))
  have he (x:SU2) : F x=Spin.D n a*Spin.conjugate (Spin.D n y) x := by dsimp [F];rw [Spin.Dmul,D_conjugate]
  have hc : Continuous F :=
    (continuous_const.matrix_mul (Spin.conjugate_continuous (Spin.D n y))).congr (fun x=>(he x).symm)
  have e (x:SU2) : Spin.D n (a*handleWord x y)=F x*Spin.D n y⁻¹ := by
    unfold handleWord; rw [←mul_assoc,Spin.Dmul]
  rw [funext e,Spin.mean_right _ hc,show Spin.mean F=_ from orbit_mean n a y]
  rw [←scalar_character,Matrix.smul_mul];rfl

theorem traced_schur (n:ℕ) (i j:Spin.I n) :
    (∫ u:SU2,Spin.character n u*star (Spin.D n u j i) ∂H) =
      if i=j then (n+1:ℂ)⁻¹ else 0 := by
  have e (u:SU2) : Spin.character n u*star (Spin.D n u j i)=
      ∑ k:Spin.I n,Spin.D n u k k*star (Spin.D n u j i) := Finset.sum_mul _ _ _
  simp_rw [e]
  rw [integral_finsetSum (f:=fun (k:Spin.I n) (u:SU2)=>Spin.D n u k k*star (Spin.D n u j i)) Finset.univ
    (fun k _=>(((Spin.Dc n).matrix_elem k k).mul ((Spin.Dc n).matrix_elem j i).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  change (∑ k:Spin.I n,Spin.moment k k j i)=_
  simp_rw [Spin.schur_same]
  by_cases h:i=j
  · subst j;simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero;intro k hk
    exact if_neg (fun ⟨h1,h2⟩=>h (h2.symm.trans h1))

theorem traced_inverse (n:ℕ) :
    Spin.mean (m:=n) (n:=n) (fun y:SU2=>(Spin.character n y/(n+1:ℂ)) • Spin.D n y⁻¹)=((n+1:ℂ)⁻¹^2) • 1 := by
  ext i j
  have e (y:SU2): ((Spin.character n y/(n+1:ℂ)) • Spin.D n y⁻¹) i j =
      (n+1:ℂ)⁻¹*(Spin.character n y*star (Spin.D n y j i)) := by
    rw [D_inv];simp only [Matrix.smul_apply,Matrix.conjTranspose_apply,smul_eq_mul];ring
  change (∫ y:SU2,((Spin.character n y/(n+1:ℂ)) • Spin.D n y⁻¹) i j ∂H)=_
  simp_rw [e];rw [integral_const_mul,traced_schur]
  by_cases h:i=j <;> simp [h,Matrix.smul_apply,Matrix.one_apply,pow_two]

def invWeight (n:ℕ) (u:SU2) := (Spin.character n u/(n+1:ℂ)) • Spin.D n u⁻¹
theorem invWeight_cont (n:ℕ) : Continuous (invWeight n) := by
  have hI:Continuous (fun y:SU2=>Spin.D n y⁻¹) :=
    (Spin.Dc n).matrix_conjTranspose.congr (fun y=>(D_inv n y).symm)
  have hc : Continuous (fun u:SU2=>Spin.character n u/(n+1:ℂ)) := (character_continuous n).div_const _
  exact hc.smul hI

theorem inner_factor (n:ℕ) (a y:SU2) :
    Spin.mean (m:=n) (n:=n) (fun x:SU2=>Spin.D n (a*handleWord x y))=Spin.D n a*invWeight n y := by
  rw [handle_inner]
  exact (Matrix.mul_smul _ _ _).symm

theorem outer_factor (n:ℕ) (a:SU2) :
    Spin.mean (m:=n) (n:=n) (fun y:SU2=>Spin.mean (m:=n) (n:=n) (fun x:SU2=>Spin.D n (a*handleWord x y)))=
       Spin.D n a*Spin.mean (invWeight n) := by
  calc _ = Spin.mean (m:=n) (n:=n) (fun y:SU2=>Spin.D n a*invWeight n y) :=
          congrArg (Spin.mean (m:=n) (n:=n)) (funext (inner_factor n a))
       _ = _ := Spin.mean_left (Spin.D n a) (invWeight_cont n)

theorem handle_matrix (n:ℕ) (a:SU2) :
    Spin.mean (m:=n) (n:=n) (fun y:SU2=>Spin.mean (m:=n) (n:=n) (fun x:SU2=>Spin.D n (a*handleWord x y))) =
      ((n+1:ℂ)⁻¹^2) • Spin.D n a := by
  rw [outer_factor,show Spin.mean (invWeight n)=_ from traced_inverse n,Matrix.mul_smul,Matrix.mul_one]

theorem handle_entry (n:ℕ) (i j:Spin.I n) (a:SU2) :
    handle (fun u=>Spin.D n u i j) a=(n+1:ℂ)⁻¹^2*Spin.D n a i j :=
  congrArg (fun M:Matrix (Spin.I n) (Spin.I n) ℂ=>M i j) (handle_matrix n a)

def handles (g:ℕ) (f:SU2→ℂ) : SU2→ℂ :=
  match g with | 0=>f | v+1=>handle (handles v f)

theorem handle_scalar (c:ℂ) (f:SU2→ℂ) (a:SU2) :
    handle (fun u=>c*f u) a=c*handle f a := by
  unfold handle;simp_rw [integral_const_mul]

theorem handles_entry (g n:ℕ) (i j:Spin.I n) (a:SU2) :
    handles g (fun u=>Spin.D n u i j) a=((n+1:ℂ)⁻¹^2)^g*Spin.D n a i j := by
  induction g generalizing a with
  | zero=>simp [handles]
  | succ g ih=> change handle (handles g (fun u=>Spin.D n u i j)) a=_
                rw [funext ih,handle_scalar,handle_entry,pow_succ];ring
#print axioms handle_entry
#print axioms handles_entry
end LQG.Continuum.MatrixClass
