import LQG.SpinFoam.MelonUncutMeasure
import LQG.SpinFoam.ReggeSpinLiftSigns
import LQG.SpinFoam.MelonIntegerParity

/-! The center selection rule of the actual unwindowed, finite-spin EPRL
vertex. The four integrated SL(2,C) frame sign changes are independent
right Haar transformations: no estimate based solely on an abstract
intertwiner space is substituted for the Lorentzian amplitude. -/
namespace LQG.SpinFoam.Melon
open SpinLift Complex Finset MeasureTheory
noncomputable section

def centreAt (i : Fin 4) : Groups := fun j => centralFrame (decide (j=i))

def centreProfile (i : Fin 4) (a : Tet) : Bool := decide (a=i.castSucc)

lemma centre_frame (G : Groups) (i : Fin 4) (a : Tet) :
    fixLast (G*centreAt i) a = fixLast G a * centralFrame (centreProfile i a) := by
  induction a using Fin.lastCases with
  | last => simp [fixLast,centreProfile,centralFrame]
  | cast j => simp [fixLast,centreAt,centreProfile]

lemma centre_wedge (γ : ℝ) (n : ℕ) (X Y : Frame) (ξ η : Spinor)
    (u : ℂ) (s t : Bool) :
    chartDensity γ n (X*centralFrame s) (Y*centralFrame t) ξ η u =
      (sign s*sign t)^n * chartDensity γ n X Y ξ η u := by
  unfold chartDensity eprlIntegrand
  rw [transport_mul_frame,transport_mul_frame,both_signs]
  simp only [central_transport_size]
  ring

lemma centre_propagator (γ : ℝ) (D : Boundary) (G : Groups) (i : Fin 4) (e : Face) :
    propagator γ D (G*centreAt i) e =
      (sign (centreProfile i e.1.1)*sign (centreProfile i e.1.2))^(D.twoSpin e) *
        propagator γ D G e := by
  rw [propagator,propagator,←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  simp only [weightedFace,centre_frame,centre_wedge]
  ring

lemma centre_character (n : Face→ℕ) (i : Fin 4) :
    liftCharacter n (centreProfile i) = (-1:ℂ)^(degree n i.castSucc) := by
  rw [node_factorization,prod_eq_single i.castSucc]
  · simp [centreProfile,sign]
  · intro a _ hn
    simp [centreProfile,hn,sign]
  · simp

theorem odd_node_zero (γ : ℝ) (D : Boundary) (c : ℕ) (i : Fin 4)
    (h : Odd (degree D.twoSpin i.castSucc)) :
    finiteVertex γ D c = 0 := by
  letI : Measure.IsMulRightInvariant (Measure.haar : Measure Frame) :=
    LightlikePort.SL2C.haar_isMulRightInvariant
  letI : Measure.IsMulRightInvariant gaugeHaar := by unfold gaugeHaar;infer_instance
  let k := fun G : Groups => ∏e, propagator γ D G e
  have tr := integral_mul_right_eq_self (μ := gaugeHaar) k (centreAt i)
  have E (G : Groups) : k (G*centreAt i) = - k G := by
    unfold k
    simp only [centre_propagator,prod_mul_distrib,←liftCharacter,centre_character,h.neg_one_pow,neg_one_mul]
  simp_rw [E,integral_neg] at tr
  have z : (∫G,k G ∂gaugeHaar)=0 := by linear_combination -(1/2:ℂ)*tr
  unfold finiteVertex vertexAmplitude
  change (-1:ℂ)^c*(∫G,k G ∂gaugeHaar)=0
  rw [z,mul_zero]

end

/-! Attach the binary/integer lattice to the exact incidence of the
project's existing six and four face labels. The twelve/three-valent
semiclassical approximation plays no role. -/
noncomputable section
def f01 : Internal := ⟨⟨(0,1),by decide⟩,by decide⟩
def f02 : Internal := ⟨⟨(0,2),by decide⟩,by decide⟩
def f03 : Internal := ⟨⟨(0,3),by decide⟩,by decide⟩
def f12 : Internal := ⟨⟨(1,2),by decide⟩,by decide⟩
def f13 : Internal := ⟨⟨(1,3),by decide⟩,by decide⟩
def f23 : Internal := ⟨⟨(2,3),by decide⟩,by decide⟩
def f04 : External := ⟨⟨(0,4),by decide⟩,by decide⟩
def f14 : External := ⟨⟨(1,4),by decide⟩,by decide⟩
def f24 : External := ⟨⟨(2,4),by decide⟩,by decide⟩
def f34 : External := ⟨⟨(3,4),by decide⟩,by decide⟩

def integerLabels (n : Spins) : BulkParity.Labels :=
  ⟨n f01,n f02,n f03,n f12,n f13,n f23⟩

def integerBoundary (b : External→ℕ) : BulkParity.ExteriorLabels :=
  ⟨b f04,b f14,b f24,b f34⟩

private lemma face_enum :
    (univ:Finset Face)={f01.val,f02.val,f03.val,f12.val,f13.val,f23.val,
      f04.val,f14.val,f24.val,f34.val} := by decide

lemma degree_table (n : Spins) (b : External→ℕ) :
    degree (degreeAt n b) (0:Tet) = n f01+n f02+n f03+b f04 ∧
    degree (degreeAt n b) (1:Tet) = n f01+n f12+n f13+b f14 ∧
    degree (degreeAt n b) (2:Tet) = n f02+n f12+n f23+b f24 ∧
    degree (degreeAt n b) (3:Tet) = n f03+n f13+n f23+b f34 := by
  unfold degree
  rw [face_enum]
  simp only [degree_in,degree_out]
  norm_num [f01,f02,f03,f12,f13,f23,f04,f14,f24,f34,degreeAt,inside] <;> omega

lemma necessary_nodes (γ : ℝ) (b : External→ℕ) (A B : Boundary) (ca cb : ℕ) (n : Spins)
    (h : pairTerm γ b A B ca cb n ≠ 0) :
    BulkParity.nodeEven (integerBoundary b) (integerLabels n) := by
  have H (i : Fin 4) : (degree (degreeAt n b) i.castSucc)%2=0 := by
    by_contra hn
    have odd : Odd (degree (degreeAt n b) i.castSucc) := by
      rw [Nat.odd_iff]
      omega
    have Z (u : Rays) : finiteVertex γ (boundary n b A u) ca = 0 :=
      odd_node_zero γ (boundary n b A u) ca i odd
    apply h
    unfold pairTerm
    simp only [Z,map_zero,zero_mul,integral_zero,mul_zero]
  obtain ⟨h0,h1,h2,h3⟩ := degree_table n b
  unfold BulkParity.nodeEven integerBoundary integerLabels
  exact ⟨by simpa only [show (0:Fin 4).castSucc=0 from rfl,h0] using H 0,
    by simpa only [show (1:Fin 4).castSucc=1 from rfl,h1] using H 1,
    by simpa only [show (2:Fin 4).castSucc=2 from rfl,h2] using H 2,
    by simpa only [show (3:Fin 4).castSucc=3 from rfl,h3] using H 3⟩

theorem actual_parity_support (γ : ℝ) (b : External→ℕ) (A B : Boundary) (ca cb : ℕ) (n : Spins)
    (h : pairTerm γ b A B ca cb n ≠ 0) :
    BulkParity.parityOf (integerLabels n) ∈ BulkParity.allowed (BulkParity.exteriorOf (integerBoundary b)) :=
  (BulkParity.allowed_exact _ _).mpr
    ((BulkParity.integer_parity _ _).mp (necessary_nodes γ b A B ca cb n h))

theorem odd_exterior_zero (γ : ℝ) (b : External→ℕ) (A B : Boundary) (ca cb : ℕ) (n : Spins)
    (odd : (b f04+b f14+b f24+b f34)%2 = 1) :
    pairTerm γ b A B ca cb n = 0 := by
  by_contra h
  have P := actual_parity_support γ b A B ca cb n h
  have Q := ((BulkParity.affine_lattice _ _).mp ((BulkParity.allowed_exact _ _).mp P)).1
  have H := (BulkParity.exterior_even_iff (integerBoundary b)).mp Q
  exact (Nat.zero_ne_one) (H.symm.trans odd)

#print axioms odd_node_zero
#print axioms actual_parity_support
#print axioms odd_exterior_zero
end
end LQG.SpinFoam.Melon
