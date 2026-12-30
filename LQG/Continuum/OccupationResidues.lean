import LQG.Continuum.FiniteModeTannery
/-! Fubini link between the full geometric occupation tower and the three
residue transfer. Appending a genuine Casimir level adds the residue of its
energy times occupancy. Neutral levels are proved to cancel after normalization. -/
noncomputable section
open Filter Real Fin.NatCast
open scoped BigOperators Topology
namespace LQG.Continuum.CenterResidue

def measureFactor {D:ℕ} (q:Fin D→ℝ) := ∏ i, (1-q i)
def expect {D:ℕ} (E:Fin D→ℕ) (q:Fin D→ℝ) (f:Triple) (r:Fin 3) :=
  measureFactor q * ∑' n:Fin D→ℕ, productWeight q n * f (r+residue (totalEnergy E n))

private theorem bounded3 (f:Triple) (r:Fin 3) : |f r|≤∑ i:Fin 3,|f i| :=
  Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_univ r)

theorem weight_probe_summable {D:ℕ} (E:Fin D→ℕ) (q:Fin D→ℝ)
    (hq:∀i,0≤q i ∧ q i<1) (f:Triple) (r:Fin 3) :
    Summable (fun n => productWeight q n*f (r+residue (totalEnergy E n))) := by
  apply Summable.of_norm_bounded ((summable_weight D q hq).mul_right (∑ i:Fin 3,|f i|))
  intro n
  have hp : 0≤productWeight q n := Finset.prod_nonneg (fun i _ => pow_nonneg (hq _).1 _)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (bounded3 f _) hp

theorem residue_add_mul (x y a:ℕ) : residue (x+y*a)=residue x+residue y*(a:Fin 3) := by
  apply Fin.ext
  change (2*(x+y*a))%3=((2*x)%3+(((2*y)%3*(a%3))%3))%3
  rw [show 2*(x+y*a)=2*x+(2*y)*a by ring,Nat.add_mod (2*x) ((2*y)*a) 3,Nat.mul_mod (2*y) a 3]

private theorem snoc_probe {D:ℕ} (E:Fin (D+1)→ℕ) (q:Fin (D+1)→ℝ)
    (f:Triple) (r:Fin 3) (a:ℕ) (n:Fin D→ℕ) :
    productWeight q (Fin.snoc n a)*f (r+residue (totalEnergy E (Fin.snoc n a))) =
    q (Fin.last D)^a*(productWeight (fun i=>q i.castSucc) n *
      f ((r+residue (E (Fin.last D))*(a:Fin 3))+residue (totalEnergy (fun i=>E i.castSucc) n))) := by
  unfold productWeight totalEnergy
  rw [Fin.prod_univ_castSucc,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,residue_add_mul]
  rw [add_right_comm]
  simp only [add_assoc]
  ring

theorem expect_snoc {D:ℕ} (E:Fin (D+1)→ℕ) (q:Fin (D+1)→ℝ) (hq:∀i,0≤q i ∧ q i<1)
    (f:Triple) (r:Fin 3) :
    expect E q f r =
      (1-q (Fin.last D)) * ∑' a:ℕ, q (Fin.last D)^a * expect (fun i => E i.castSucc)
        (fun i => q i.castSucc) f (r+residue (E (Fin.last D))*(a:Fin 3)) := by
  let e := Fin.snocEquiv (fun _:Fin (D+1)=>ℕ)
  let F := fun n:Fin (D+1)→ℕ => productWeight q n*f (r+residue (totalEnergy E n))
  have he : Summable (F ∘ e) := e.summable_iff.2 (weight_probe_summable E q hq f r)
  change measureFactor q*(∑' n,F n) = _
  have hc : Summable (fun p=>F (e p)) := he
  rw [← e.tsum_eq F,hc.tsum_prod]
  change measureFactor q * (∑' a:ℕ,∑' n:Fin D→ℕ,
      productWeight q (Fin.snoc n a)*f (r+residue (totalEnergy E (Fin.snoc n a))))=_
  simp_rw [snoc_probe,tsum_mul_left]
  unfold expect measureFactor
  rw [Fin.prod_univ_castSucc (fun i=>1-q i)]
  rw [mul_assoc, mul_left_comm (∏ i:Fin D, (1-q i.castSucc))]
  congr 1
  rw [←tsum_mul_left]
  apply tsum_congr;intro a;ring

theorem expect_neutral {D:ℕ} (E:Fin (D+1)→ℕ) (q:Fin (D+1)→ℝ) (hq:∀i,0≤q i ∧ q i<1)
    (hE:residue (E (Fin.last D))=0) (f:Triple) (r:Fin 3) :
    expect E q f r=expect (fun i=>E i.castSucc) (fun i=>q i.castSucc) f r := by
  rw [expect_snoc E q hq,hE]
  simp only [zero_mul,add_zero]
  exact neutral_geometric (hq _).1 (hq _).2 _

theorem expect_active {D:ℕ} (E:Fin (D+1)→ℕ) (q:Fin (D+1)→ℝ) (hq:∀i,0≤q i ∧ q i<1)
    (hE:residue (E (Fin.last D))=1) (f:Triple) (r:Fin 3) :
    expect E q f r=step (q (Fin.last D)) (expect (fun i=>E i.castSucc) (fun i=>q i.castSucc) f) r := by
  rw [expect_snoc E q hq,hE]
  simp only [one_mul]
  apply step_geometric (hq _).1 (hq _).2
  exact bounded3 _

theorem expect_empty (E:Fin 0→ℕ) (q:Fin 0→ℝ) (f:Triple) (r:Fin 3) :
    expect E q f r=f r := by
  letI : Unique (Fin 0→ℕ) := ⟨⟨fun _=>0⟩,fun f=>funext (fun x=>Fin.elim0 x)⟩
  simp [expect,measureFactor,productWeight,totalEnergy,residue]

#print axioms expect_snoc
#print axioms expect_neutral
#print axioms expect_active
end LQG.Continuum.CenterResidue
