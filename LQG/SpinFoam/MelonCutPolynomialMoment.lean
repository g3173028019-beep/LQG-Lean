import LQG.SpinFoam.MelonReducedResolvent

/-! Exact rational moment evaluation after any nonnegative affine
spin-coordinate transformation. The six physical internal dimensions
are cubic after Schur integration. Expand their eighteen linear
factors into independent geometric moments of the chart coordinates;
each moment is a finite Eulerian/Stirling rational function. This uses
a finite product of abstract choices, not enumeration of all (d+1)^18
terms. Its possible poles depend on the chart multipliers w_j=1. -/
namespace LQG.SpinFoam.Melon
open Complex Finset MeasureTheory Filter
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

def geometricMoment (k : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ range (k+1), (Nat.stirlingSecond k j:ℂ)*(j.factorial:ℂ)*w^j/(1-w)^(j+1)

lemma moment_series (k : ℕ) {w : ℂ} (hw : ‖w‖<1) :
    HasSum (fun n : ℕ => (n:ℂ)^k*w^n) (geometricMoment k w) :=
  hasSum_pow_mul_geometric_of_norm_lt_one k hw

lemma independent_moments (m : J→ℕ) (w : J→ℂ) (hw : ∀j,‖w j‖<1) :
    HasSum (fun x : J→ℕ => ∏j,(x j:ℂ)^(m j)*w j^(x j))
      (∏j,geometricMoment (m j) (w j)) := by
  let f(j:J)(n:ℕ) := (n:ℂ)^(m j)*w j^n
  have I(j:J):Integrable (f j) Measure.count := by
    rw [integrable_count_iff]
    exact (moment_series (m j) (hw j)).summable.norm
  have E : Measure.pi (fun _:J=>(Measure.count:Measure ℕ))=Measure.count :=
    Measure.ext_of_singleton fun _=>by simp
  have P := Integrable.fintype_prod (μ:=fun _:J=>(Measure.count:Measure ℕ)) I
  rw [E] at P
  have Ip := integral_countable P
  simp [measureReal_def] at Ip
  have C : (∑'x:J→ℕ,∏j,f j (x j)) = ∏j,geometricMoment (m j) (w j) := by
    rw [←Ip,←E,integral_fintype_prod_eq_prod]
    apply prod_congr rfl
    intro j _
    have h := integral_countable (I j)
    simp [measureReal_def] at h
    rw [h]
    exact (moment_series (m j) (hw j)).tsum_eq
  exact C ▸ (summable_norm_iff.mp (integrable_count_iff.mp P)).hasSum

abbrev Factors := Internal × Fin 3
abbrev Selection (J : Type*) := Factors → Option J

def affineLabel (c : Internal→ℕ) (A : Internal→J→ℕ) (x : J→ℕ) (e : Internal) :=
  c e+∑j,A e j*x j

def choiceCoefficient (c : Internal→ℕ) (A : Internal→J→ℕ) (p : Factors) (j : Option J) : ℂ :=
  j.elim ((c p.1:ℂ)+1) (fun k=>(A p.1 k:ℂ))

def choicePower (x : J→ℕ) (j : Option J) : ℂ := j.elim 1 (fun k=>(x k:ℂ))

def coefficient (c : Internal→ℕ) (A : Internal→J→ℕ) (σ : Selection J) : ℂ :=
  ∏p:Factors,choiceCoefficient c A p (σ p)

def multiplicity (σ : Selection J) (j : J) : ℕ :=
  (univ.filter (fun p:Factors=>σ p=some j)).card

lemma count_order (σ : Selection J) (j : J) : multiplicity σ j≤18 := by
  simpa only [multiplicity,Fintype.card_prod,Fintype.card_fin,counts.1,card_univ] using
    (card_filter_le (s:=(univ:Finset Factors)) (p:=fun p=>σ p=some j))

lemma regroup_power (x : J→ℕ) (σ : Selection J) :
    (∏p:Factors,choicePower x (σ p))=∏ j:J,(x j:ℂ)^multiplicity σ j := by
  rw [←Finset.prod_fiberwise' (univ:Finset Factors) σ (choicePower x)]
  simp only [Fintype.prod_option,choicePower,Option.elim_none,Option.elim_some,prod_const,one_pow,one_mul,multiplicity]

lemma affine_expansion (c : Internal→ℕ) (A : Internal→J→ℕ) (x : J→ℕ) :
    (∏ e:Internal,((affineLabel c A x e:ℂ)+1)^3)=
      ∑ σ:Selection J,coefficient c A σ*∏j,(x j:ℂ)^multiplicity σ j := by
  have one (p : Factors) :
      ((affineLabel c A x p.1:ℂ)+1)=
        ∑ j:Option J,choiceCoefficient c A p j*choicePower x j := by
    rw [Fintype.sum_option]
    unfold choiceCoefficient choicePower affineLabel
    simp only [Option.elim_none,Option.elim_some,mul_one,Nat.cast_add,Nat.cast_sum,Nat.cast_mul]
    ring
  rw [←show (∏p:Factors,((affineLabel c A x p.1:ℂ)+1))=
      ∏e:Internal,((affineLabel c A x e:ℂ)+1)^3 by
        simp [Fintype.prod_prod_type,prod_const,card_univ,Fintype.card_fin]]
  simp_rw [one]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro σ _
  rw [prod_mul_distrib,regroup_power,coefficient]

def sectorRational (c : Internal→ℕ) (A : Internal→J→ℕ) (w : J→ℂ) : ℂ :=
  ∑ σ:Selection J,coefficient c A σ*∏j,geometricMoment (multiplicity σ j) (w j)

theorem sector_moment (c : Internal→ℕ) (A : Internal→J→ℕ) (w : J→ℂ)
    (h : ∀j,‖w j‖<1) :
    HasSum (fun x : J→ℕ => (∏e:Internal,((affineLabel c A x e:ℂ)+1)^3)*∏j,w j^(x j))
      (sectorRational c A w) := by
  have H := hasSum_sum (s:=(univ:Finset (Selection J)))
      (fun σ _ => (independent_moments (multiplicity σ) w h).mul_left (coefficient c A σ))
  convert H using 1
  ext x
  rw [affine_expansion,Finset.sum_mul]
  apply sum_congr rfl
  intro σ _
  rw [prod_mul_distrib]
  ring

#print axioms sector_moment
#print axioms count_order
end
end LQG.SpinFoam.Melon
