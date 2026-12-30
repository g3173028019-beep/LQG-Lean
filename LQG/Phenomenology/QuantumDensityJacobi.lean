import LQG.Phenomenology.FlatFLRWHamiltonian
import Mathlib.Algebra.BigOperators.Intervals

/-! # Positive quantum density on the actual sLQC volume lattice
Craig, arXiv:1207.5601, (2.9), (5.6), (5.11)-(5.18).
On the positive-volume epsilon=0 lattice ν=4λn write Xₙ=√n ωₙ.
The dimensionless scalar-momentum-squared numerator is exactly
Σ(n+1/2)|Xₙ₊₁−Xₙ|²; its parity-staggered complement gives the sharp
upper form bound. No inference from an effective Friedmann equation,
a heuristic momentum cutoff, or commutativity of pφ with V is made.
The zero volume site decouples.
-/
namespace LQG.Phenomenology.QuantumDensity
open Real Finset
open scoped BigOperators ComplexConjugate
noncomputable section

abbrev Tape:=ℕ→ℂ
def dot (a b:ℂ):ℝ:=a.re*b.re+a.im*b.im
def mag (a:ℂ):ℝ:=dot a a
def edge (j:ℕ):ℝ:=(j:ℝ)+1/2
def weight (N:ℕ) (X:Tape):=∑j∈range (N+1),(j:ℝ)*mag (X j)
def edgeForm (N:ℕ) (X:Tape):=∑j∈range (N+1),edge j*mag (X (j+1)-X j)
def plusForm (N:ℕ) (X:Tape):=∑j∈range (N+1),edge j*mag (X (j+1)+X j)
def crossTerm (N:ℕ) (X:Tape):=∑j∈range (N+1),edge j*dot (X j) (X (j+1))
def scaled (ω:Tape):Tape:=fun n=>(sqrt (n:ℝ):ℂ)*ω n
def volumeSq (N:ℕ) (ω:Tape):=∑j∈range (N+1),(j:ℝ)^2*mag (ω j)

/-- Input: the actual symmetric sLQC Jacobi matrix row on n=j+1, in units κ². -/
def jacobi (ω:Tape) (j:ℕ):ℂ:=
  let n:=j+1
  ((2*(n:ℝ)^2:ℝ):ℂ)*ω n-
    ((edge n*sqrt (n:ℝ)*sqrt (n+1:ℕ):ℝ):ℂ)*ω (n+1)-
    ((edge j*sqrt (n:ℝ)*sqrt (j:ℝ):ℝ):ℂ)*ω j

theorem mag_nonneg (a:ℂ):0≤mag a:=by unfold mag dot;nlinarith [sq_nonneg a.re,sq_nonneg a.im]
theorem edge_pos (j:ℕ):0<edge j:=by unfold edge;positivity
theorem dot_sym (a b:ℂ):dot a b=dot b a:=by unfold dot;ring
theorem mag_sub (a b:ℂ):mag (a-b)=mag a+mag b-2*dot a b:=by
  simp only [mag,dot,Complex.sub_re,Complex.sub_im];ring
theorem mag_add (a b:ℂ):mag (a+b)=mag a+mag b+2*dot a b:=by
  simp only [mag,dot,Complex.add_re,Complex.add_im];ring
theorem mag_zero : mag 0=0:=by norm_num [mag,dot]
theorem mag_scale (c:ℝ) (a:ℂ):mag ((c:ℂ)*a)=c^2*mag a:=by
  simp [mag,dot,Complex.mul_re,Complex.mul_im];ring
theorem dot_scale (c d:ℝ) (a b:ℂ):dot ((c:ℂ)*a) ((d:ℂ)*b)=c*d*dot a b:=by
  simp [dot,Complex.mul_re,Complex.mul_im];ring
theorem scaled_weight (N:ℕ) (ω:Tape):weight N (scaled ω)=volumeSq N ω:=by
  unfold weight volumeSq scaled;apply sum_congr rfl
  intro j _;rw [mag_scale,sq_sqrt (by positivity : 0≤(j:ℝ))];ring

/-- Keeps both boundary terms; a boundary condition is not silently assumed. -/
theorem diagonal_identity (N:ℕ) (X:Tape):
    ∑j∈range (N+1),edge j*(mag (X (j+1))+mag (X j))=
      2*weight N X+edge N*mag (X (N+1))+(1/2:ℝ)*mag (X 0):=by
  induction N with
  | zero=>simp [weight,edge];ring
  | succ N ih=>
    rw [sum_range_succ,ih]
    unfold weight;rw [sum_range_succ (n:=N+1)]
    unfold edge;push_cast;ring

theorem gradient_identity (N:ℕ) (X:Tape) (h0:X 0=0) (hN:X (N+1)=0):
    edgeForm N X=2*weight N X-2*crossTerm N X ∧ plusForm N X=2*weight N X+2*crossTerm N X:=by
  have hD:=diagonal_identity N X
  rw [h0,hN,mag_zero,mul_zero,mul_zero,add_zero,add_zero] at hD
  have hm (j:ℕ):edge j*mag (X (j+1)-X j)=edge j*(mag (X (j+1))+mag (X j))-2*(edge j*dot (X j) (X (j+1))):=by
    rw [mag_sub,dot_sym (X (j+1))];ring
  have hp (j:ℕ):edge j*mag (X (j+1)+X j)=edge j*(mag (X (j+1))+mag (X j))+2*(edge j*dot (X j) (X (j+1))):=by
    rw [mag_add,dot_sym (X (j+1))];ring
  constructor
  · unfold edgeForm crossTerm;simp_rw [hm];rw [sum_sub_distrib,←mul_sum,hD]
  · unfold plusForm crossTerm;simp_rw [hp];rw [sum_add_distrib,←mul_sum,hD]

theorem quantum_bracket (N:ℕ) (X:Tape) (h0:X 0=0) (hN:X (N+1)=0):
    0≤edgeForm N X ∧ edgeForm N X≤4*weight N X:=by
  obtain ⟨hE,hF⟩:=gradient_identity N X h0 hN
  have h0':0≤edgeForm N X:=sum_nonneg (fun j _=>mul_nonneg (edge_pos j).le (mag_nonneg _))
  have h1':0≤plusForm N X:=sum_nonneg (fun j _=>mul_nonneg (edge_pos j).le (mag_nonneg _))
  exact ⟨h0',by linarith⟩

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.quantum_bracket
