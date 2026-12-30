import LQG.Continuum.EPRLTetraFiveShapeReadout

/-! Polarized actual tetrahedron Gram first jets. The original
physical flux closure, four face-area derivatives and five selected
normalized Gram entries fix the complete symmetric flux Gram jet;
this remains valid for the complex Bloch linearization. -/
namespace LQG.Continuum.EPRLTetraShapeReconstruction
noncomputable section
open Matrix Finset
open scoped Matrix BigOperators

/-- The two real coefficient identities are the diagonal A² and
 off-diagonal Ai Aj Sij derivative formulas. They extend linearly to
 complex Fourier amplitudes. The closure derivative supplies the
 missing (2,3) entry. -/
theorem polarized_five_gram_complete (a:Fin 4→ℝ) (S0:Fin 4→Fin 4→ℝ)
    (da:Fin 4→ℂ) (ds:Fin 5→ℂ) (G H:Fin 4→Fin 4→ℂ)
    (symG:∀ i j,G i j=G j i) (symH:∀ i j,H i j=H j i)
    (clG:∀ i,∑j:Fin 4,G i j=0) (clH:∀ i,∑j:Fin 4,H i j=0)
    (diagG:∀ i,G i i=2*(a i:ℂ)*da i) (diagH:∀ i,H i i=2*(a i:ℂ)*da i)
    (offG:∀ k:Fin 5,let i:=(shapePair k).1; let j:=(shapePair k).2;
      G i j=(a i:ℂ)*(a j:ℂ)*ds k+(S0 i j:ℂ)*(da i*(a j:ℂ)+(a i:ℂ)*da j))
    (offH:∀ k:Fin 5,let i:=(shapePair k).1; let j:=(shapePair k).2;
      H i j=(a i:ℂ)*(a j:ℂ)*ds k+(S0 i j:ℂ)*(da i*(a j:ℂ)+(a i:ℂ)*da j)) :
    G=H := by
  have hd (i:Fin 4):G i i=H i i:=(diagG i).trans (diagH i).symm
  have hp(k:Fin 5):G (shapePair k).1 (shapePair k).2=H (shapePair k).1 (shapePair k).2 :=
    (offG k).trans (offH k).symm
  have h01:G 0 1=H 0 1:=hp 0
  have h02:G 0 2=H 0 2:=hp 1
  have h03:G 0 3=H 0 3:=hp 2
  have h12:G 1 2=H 1 2:=hp 3
  have h13:G 1 3=H 1 3:=hp 4
  have h10:G 1 0=H 1 0:=by rw [symG 1 0,symH 1 0,h01]
  have h20:G 2 0=H 2 0:=by rw [symG 2 0,symH 2 0,h02]
  have h30:G 3 0=H 3 0:=by rw [symG 3 0,symH 3 0,h03]
  have h21:G 2 1=H 2 1:=by rw [symG 2 1,symH 2 1,h12]
  have h31:G 3 1=H 3 1:=by rw [symG 3 1,symH 3 1,h13]
  have hrow:= (clG 2).trans (clH 2).symm
  rw [Fin.sum_univ_four,Fin.sum_univ_four,h20,h21,hd 2] at hrow
  have h23:G 2 3=H 2 3:=add_left_cancel hrow
  have h32:G 3 2=H 3 2:=by rw [symG 3 2,symH 3 2,h23]
  funext i j
  fin_cases i <;> fin_cases j <;> (first | assumption | exact hd _)

#print axioms polarized_five_gram_complete
end
end LQG.Continuum.EPRLTetraShapeReconstruction
