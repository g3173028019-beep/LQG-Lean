import LQG.Kinematics.SeparatingAreaGap
import LQG.SpinFoam.EdgeCharacterFusion
/-! Sharpness for a concrete graph: two triangular spin-1/2 rings on
opposite sides, joined by a spin-1 transverse link. Every bivalent or
trivalent vertex has precisely one intertwiner. Hence the physical
eigenmode at κ√2 has norm one and occurs on the maximal Gauss domain. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.Cut.DoubleTriangle
open MeasureTheory Finset Block Area Matrix
open LQG.SpinFoam.Edge
set_option backward.isDefEq.respectTransparency false

def net : Graph (Fin 6) (Fin 7) := ⟨![0,1,2,3,4,5,0],![1,2,0,4,5,3,3]⟩
def side (v:Fin 6) := decide (3≤v.val)
def spin (e:Fin 7) := if e=6 then 2 else 1
theorem crossing : partition net side={6} := by decide
private theorem two (g:SU2) : character 1 g*character 1 g=character 2 g+character 0 g := by
  have h:=character_fusion 1 1 g
  change _ = ∑ k : Fin 2,character (sizeAt 1 1 k) g at h
  rw [Fin.sum_univ_two] at h
  exact h

private theorem mom (m n:ℕ) : (∫ g, character m g * character n g ∂H)=if m=n then 1 else 0 := by
  simpa only [real_character] using character_orthonormal m n
private theorem cubic :
    (∫ g,character 1 g*character 1 g*character 2 g ∂H)=1 := by
  simp_rw [two,add_mul]
  have integrable (m:ℕ) : Integrable (fun g=>character m g*character 2 g) H :=
    (((Dc m).matrix_trace.mul (Dc 2).matrix_trace)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add (integrable 2) (integrable 0),mom,mom]; norm_num

theorem vertices (v:Fin 6) : (∫ g,vertexCharacter net spin v g ∂H)=1 := by
  have eq (g:SU2) : vertexCharacter net spin v g=
      if v=0 ∨ v=3 then character 1 g*character 1 g*character 2 g else character 1 g*character 1 g := by
    fin_cases v <;> simp [vertexCharacter,Fin.prod_univ_seven,net,spin,real_character] <;> ring
  by_cases v0:v=0 ∨ v=3
  · simpa only [eq,if_pos v0] using cubic
  · simpa only [eq,if_neg v0,ite_true,true_and,eq_self] using mom 1 1

theorem multiplicity : Module.finrank ℂ (sector net spin)=1 := by
  have h:=number_at_spins net spin
  simp only [vertices,Finset.prod_const_one,Fintype.card_fin] at h
  exact_mod_cast h

def index : Index net := ⟨spin,⟨0,by change 0<Module.finrank ℂ (sector net spin); rw [multiplicity]; decide⟩⟩
theorem weight (k:ℝ) : areaValue (partition net side) k index.1=k*Real.sqrt 2 := by
  have r : rad 2=2 := by norm_num [rad]
  simp [crossing,index,areaValue,spin,r]
theorem sharp (k:ℝ) : ∃ v:(gaussArea net (partition net side) k).domain,
    ‖v.val‖=1 ∧ gaussArea net (partition net side) k v=((k*Real.sqrt 2:ℝ):ℂ) • v.val := by
  let A := gaussArea net (partition net side) k
  let w := fun i:Index net=>areaValue (partition net side) k i.1
  let v : A.domain := ⟨gaussBasis net index,LQG.Kinematics.Diagonal.mode_mem _ w index⟩
  refine ⟨v,(gaussBasis net).orthonormal.norm_eq_one index,?_⟩
  have hh:=LQG.Kinematics.Diagonal.mode_eval (gaussBasis net) w index
  change A v=((k*Real.sqrt 2:ℝ):ℂ) • gaussBasis net index
  rw [←weight k]
  exact hh

#print axioms multiplicity
#print axioms sharp
end LQG.Kinematics.Graph.Spin.Cut.DoubleTriangle
