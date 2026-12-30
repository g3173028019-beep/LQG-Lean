import LQG.SpinFoam.SecondIntertwiner

/-! The two compact boundary sewings are genuine dual pairings on both
four-spin spaces. Crucially the shared strand carries the *same* triangle
spin at its two ends while its two magnetic indices are independent. -/
namespace LQG.SpinFoam.Edge
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

theorem read_by_probes (s:Spins) (p:Ix s) :
    ∃ b:Directions→₀ℂ,∀ F:Directions→ℂ,hasMagnetic s F → readMag s p F=∑ u∈b.support,b u*F u := by
  obtain ⟨b,hb⟩:=finite_probes s p
  refine ⟨b,?_⟩
  rintro F ⟨a,ha⟩
  have he : F=fun u=>∑ q,a q*coherentBasis s u q := funext ha
  rw [he,read_expansion,eval_probes _ _ hb]

def rowAt (s:Spins) (p:Ix s) (F:Directions×Directions→ℂ) (v:Directions):=readMag s p (fun u=>F (u,v))

theorem row_cont (s:Spins) (p:Ix s) (F:Directions×Directions→ℂ) (hf:Continuous F)
    (hs:∀ v,hasMagnetic s (fun u=> F (u,v))) : Continuous (rowAt s p F) := by
  obtain ⟨b,hb⟩:=read_by_probes s p
  have he : rowAt s p F=fun v=>∑ u∈b.support,b u*F (u,v) := funext (fun v=>hb _ (hs v))
  rw [he]
  exact continuous_finsetSum _ (fun u _=>continuous_const.mul (hf.comp (continuous_const.prodMk continuous_id)))

theorem row_magnetic (s t:Spins) (p:Ix s) (F:Directions×Directions→ℂ)
    (hs:∀ v,hasMagnetic s (fun u=>F (u,v))) (ht:∀ u,hasMagnetic t (fun v=>F (u,v))) :
    hasMagnetic t (rowAt s p F) := by
  classical
  obtain ⟨b,hb⟩:=read_by_probes s p
  choose a ha using ht
  refine ⟨fun q=>∑ u∈b.support,b u*a u q,fun v=>?_⟩
  rw [rowAt,hb _ (hs v)]
  simp_rw [ha _ v,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro q _
  rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro u _;ring

theorem sector_zero (γ:ℝ) (D:Boundary) (c:ℕ) (v:Directions) : hasMagnetic (localSpins D) (fun u=> doubleValue γ D c (u,v)) :=
  vertex_magnetic γ (secondJoint D v) c

theorem sector_one (γ:ℝ) (D:Boundary) (c:ℕ) (u:Directions) : hasMagnetic (secondSpins D) (fun v=> doubleValue γ D c (u,v)) := by
  change hasMagnetic (secondSpins D) (fun v=>finiteVertex γ (atJoint (secondJoint D v) u) c)
  simp_rw [commute_joints]
  exact second_magnetic γ (atJoint D u) c

def doubleRead (s t:Spins) (F:Directions×Directions→ℂ) (p:Ix s) (q:Ix t) :=
  readMag t q (rowAt s p F)

theorem twin_magnetic_contraction (γ:ℝ) (A B:Boundary) (ca cb:ℕ) (h0:localSpins A=localSpins B) (h1:secondSpins A=secondSpins B) :
    twoTetraSew γ A B ca cb h0 h1=∑ p,∑ q,conj (doubleRead (localSpins A) (secondSpins A) (doubleValue γ A ca) p q)*
      doubleRead (localSpins A) (secondSpins A) (doubleValue γ B cb) p q := by
  let s:=localSpins A
  let t:=secondSpins A
  let F:=doubleValue γ A ca
  let G:=doubleValue γ B cb
  have hf : ∀ v,hasMagnetic s (fun u=>F (u,v)):=sector_zero γ A ca
  have hg : ∀ v,hasMagnetic s (fun u=>G (u,v)):=by dsimp [s,G];rw [h0];exact sector_zero γ B cb
  have ctF (p:Ix s) : Continuous (rowAt s p F):=row_cont _ _ _ (double_cont γ A ca) hf
  have ctG (p:Ix s) : Continuous (rowAt s p G):=row_cont _ _ _ (double_cont γ B cb) hg
  have hentry (v:Directions) : sew γ (secondJoint A v) (secondJoint B v) ca cb h0=
      ∑ p,conj (rowAt s p F v)*rowAt s p G v := sew_is_magnetic_sum ..
  have hI (p:Ix s) : Integrable (fun v=>conj (rowAt s p F v)*rowAt s p G v) Ω :=
    (((Complex.continuous_conj.comp (ctF p)).mul (ctG p)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [double_iterated]
  simp_rw [hentry]
  rw [integral_finsetSum (f:=fun p v=>conj (rowAt s p F v)*rowAt s p G v) univ (fun p _=>hI p),Finset.mul_sum]
  apply Finset.sum_congr rfl;intro p _
  exact magnetic_pairing t (rowAt s p F) (rowAt s p G) (row_magnetic s t p F hf (sector_one γ A ca)) (ctG p)

#print axioms twin_magnetic_contraction
end
end LQG.SpinFoam.Edge
