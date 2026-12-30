import LQG.Canonical.CubicDustFiniteAuditMatrix

/-! Exact complex-rational Hermitian realification for the original
finite spin audit, reducing genuine complex PSD/factor certificates
to the already kernel-checked arbitrary-dimensional real algebra. -/
namespace LQG.Canonical.CubicDustComplexAuditMatrix
open LQG.Canonical.CubicDustFiniteAuditMatrix

/-- Split a finite sum into consecutive declared index blocks. -/
theorem rsSplit (n m : Nat) (f : Vec) :
    rs (n+m) f=rs n f+rs m (fun j=>f (n+j)) := by
  induction m with
  | zero =>
    change rs n f=rs n f+0
    grind
  | succ m ih =>
    change rs (n+m) f+f (n+m)=rs n f+(rs m (fun j=>f (n+j))+f (n+m))
    rw [ih]
    grind

def concat (n : Nat) (x y : Vec) : Vec := fun i=>if i<n then x i else y (i-n)

/-- Block real matrix of R+iI. Real and imaginary parts are exact
rational matrices on the SAME declared n-dimensional complex input. -/
def realify (n : Nat) (R I : Mat) : Mat := fun i j =>
  if i<n then
    if j<n then R i j else -I i (j-n)
  else
    if j<n then I (i-n) j else R (i-n) (j-n)

def realAct (n : Nat) (R I : Mat) (x y : Vec) : Vec := sub (mv n R x) (mv n I y)
def imagAct (n : Nat) (R I : Mat) (x y : Vec) : Vec := add (mv n I x) (mv n R y)

theorem realifyFirst (n : Nat) (R I : Mat) (x y : Vec) (i : Nat) (hi : i<n) :
    mv (n+n) (realify n R I) (concat n x y) i=realAct n R I x y i := by
  unfold mv
  rw [rsSplit]
  have h1 : rs n (fun j=>realify n R I i j*concat n x y j)=rs n (fun j=>R i j*x j) := by
    apply rsCongr
    intro j hj
    simp [realify,concat,hi,hj]
  have h2 : rs n (fun j=>realify n R I i (n+j)*concat n x y (n+j))=
      -rs n (fun j=>I i j*y j) := by
    calc
      _ = rs n (fun j=> (-1)*(I i j*y j)) := by
        apply rsCongr
        intro j hj
        have hge : ¬n+j<n := by omega
        have hsub : n+j-n=j := by omega
        simp [realify,concat,hi,hge,hsub]
        grind
      _ = _ := by rw [rsScale]; grind
  rw [h1,h2]
  unfold realAct sub mv
  grind

theorem realifySecond (n : Nat) (R I : Mat) (x y : Vec) (i : Nat) :
    mv (n+n) (realify n R I) (concat n x y) (n+i)=imagAct n R I x y i := by
  unfold mv
  rw [rsSplit]
  have h1 : rs n (fun j=>realify n R I (n+i) j*concat n x y j)=rs n (fun j=>I i j*x j) := by
    apply rsCongr
    intro j hj
    have hge : ¬n+i<n := by omega
    have hsub : n+i-n=i := by omega
    simp [realify,concat,hge,hsub,hj]
  have h2 : rs n (fun j=>realify n R I (n+i) (n+j)*concat n x y (n+j))=
      rs n (fun j=>R i j*y j) := by
    apply rsCongr
    intro j hj
    have hge : ¬n+i<n := by omega
    have hge2 : ¬n+j<n := by omega
    have hsub : n+i-n=i := by omega
    have hsub2 : n+j-n=j := by omega
    simp [realify,concat,hge,hge2,hsub,hsub2]
  rw [h1,h2]
  rfl

/-- Complex inner product real and imaginary components after matrix
application, using exact rational real/imaginary arithmetic. -/
def complexQReal (n : Nat) (R I : Mat) (x y : Vec) : Rat :=
  dot n x (realAct n R I x y)+dot n y (imagAct n R I x y)
def complexQImag (n : Nat) (R I : Mat) (x y : Vec) : Rat :=
  dot n x (imagAct n R I x y)-dot n y (realAct n R I x y)

theorem realBlockQuad (n : Nat) (R I : Mat) (x y : Vec) :
    quad (n+n) (realify n R I) (concat n x y)=complexQReal n R I x y := by
  unfold quad dot complexQReal
  rw [rsSplit]
  have h1 : rs n (fun i=>concat n x y i*mv (n+n) (realify n R I) (concat n x y) i)=
      rs n (fun i=>x i*realAct n R I x y i) := by
    apply rsCongr
    intro i hi
    rw [realifyFirst n R I x y i hi]
    simp [concat,hi]
  have h2 : rs n (fun i=>concat n x y (n+i)*mv (n+n) (realify n R I) (concat n x y) (n+i))=
      rs n (fun i=>y i*imagAct n R I x y i) := by
    apply rsCongr
    intro i hi
    rw [realifySecond n R I x y i]
    have hge : ¬n+i<n := by omega
    have hsub : n+i-n=i := by omega
    simp [concat,hge,hsub]
  rw [h1,h2]
  rfl

theorem realBlockNorm (n : Nat) (x y : Vec) :
    dot (n+n) (concat n x y) (concat n x y)=dot n x x+dot n y y := by
  unfold dot
  rw [rsSplit]
  have h1 : rs n (fun i=>concat n x y i*concat n x y i)=rs n (fun i=>x i*x i) := by
    apply rsCongr
    intro i hi
    simp [concat,hi]
  have h2 : rs n (fun i=>concat n x y (n+i)*concat n x y (n+i))=rs n (fun i=>y i*y i) := by
    apply rsCongr
    intro i hi
    have hge : ¬n+i<n := by omega
    have hsub : n+i-n=i := by omega
    simp [concat,hge,hsub]
  rw [h1,h2]

def Skew (n : Nat) (I : Mat) : Prop := ∀ i<n,∀ j<n,I i j= -I j i

def Hermitian (n : Nat) (R I : Mat) : Prop := Sym n R ∧ Skew n I

theorem hermitianRealSym (n : Nat) (R I : Mat) (h : Hermitian n R I) :
    Sym (n+n) (realify n R I) := by
  intro i hi j hj
  have hR := h.1
  have hI := h.2
  by_cases a : i<n <;> by_cases b : j<n
  · simp [realify,a,b]
    exact hR i a j b
  · simp [realify,a,b]
    have h0:=hI i a (j-n) (by omega)
    grind
  · simp [realify,a,b]
    exact hI (i-n) (by omega) j b
  · simp [realify,a,b]
    exact hR (i-n) (by omega) (j-n) (by omega)

theorem skewBilinear (n : Nat) (I : Mat) (h : Skew n I) (x y : Vec) :
    dot n x (mv n I y)= -dot n y (mv n I x) := by
  have hj : ∀ i<n, mv n I y i=smul (-1) (mv n (trans I) y) i := by
    intro i hi
    unfold mv smul CubicDustFiniteAuditMatrix.trans
    rw [←rsScale]
    apply rsCongr
    intro j hj
    rw [h i hi j hj]
    grind
  rw [dotCongrR n x _ _ hj,dotScaleR,rectangularAdjoint n n I x y,dotComm]
  grind

theorem skewQuadZero (n : Nat) (I : Mat) (h : Skew n I) (x : Vec) :
    dot n x (mv n I x)=0 := by
  have hc:=skewBilinear n I h x x
  grind

/-- Hermitian finite complex input has exactly real quadratic form. -/
theorem hermitianQuadraticReal (n : Nat) (R I : Mat) (h : Hermitian n R I) (x y : Vec) :
    complexQImag n R I x y=0 := by
  unfold complexQImag realAct imagAct
  rw [dotAddR,dotSubR,skewQuadZero n I h.2 x,skewQuadZero n I h.2 y,
    symmetricBilinear n R h.1 x y]
  grind

def ComplexPSD (n : Nat) (R I : Mat) : Prop := ∀ x y : Vec,0≤complexQReal n R I x y

/-- A finite rational real-block certificate gives the exact
complex positive quadratic form needed by the actual finite audit. -/
theorem positiveRealification (n : Nat) (R I : Mat) (h : PSD (n+n) (realify n R I)) :
    ComplexPSD n R I := by
  intro x y
  rw [←realBlockQuad]
  exact h _

theorem quadCongrVec (n : Nat) (M : Mat) (x y : Vec) (h : ∀ i<n,x i=y i) :
    quad n M x=quad n M y := by
  unfold quad dot mv
  apply rsCongr
  intro i hi
  rw [h i hi]
  have h1 : rs n (fun j=>M i j*x j)=rs n (fun j=>M i j*y j) := by
    apply rsCongr
    intro j hj
    rw [h j hj]
  rw [h1]

theorem complexPositiveRealBlock (n : Nat) (R I : Mat) (h : ComplexPSD n R I) :
    PSD (n+n) (realify n R I) := by
  intro v
  let x : Vec :=fun i=>v i
  let y : Vec :=fun i=>v (n+i)
  have he : ∀ i<n+n,v i=concat n x y i := by
    intro i hi
    by_cases h0 : i<n
    · simp [concat,h0,x]
    · simp [concat,h0,y]
      congr 1
      omega
  rw [quadCongrVec (n+n) _ v _ he,realBlockQuad]
  exact h x y

/-- The full complex Hermitian positivity test is exactly the real
block positive matrix test, to which the certified factor proof applies. -/
theorem complexPSD_iff (n : Nat) (R I : Mat) :
    ComplexPSD n R I ↔ PSD (n+n) (realify n R I) :=
  ⟨complexPositiveRealBlock n R I,positiveRealification n R I⟩

theorem complexFactorCertificate (m n : Nat) (R I F : Mat) (d : Vec)
    (hd : ∀ i<m,0≤d i)
    (hf : ∀ i<n+n,∀ j<n+n,realify n R I i j=weightedGram m F d i j) :
    ComplexPSD n R I := by
  apply positiveRealification
  exact verifiedFactorPSD m (n+n) (realify n R I) F d hd hf

#print axioms rsSplit
#print axioms realifyFirst
#print axioms realifySecond
#print axioms realBlockQuad
#print axioms realBlockNorm
#print axioms hermitianRealSym
#print axioms hermitianQuadraticReal
#print axioms complexPSD_iff
#print axioms complexFactorCertificate
end LQG.Canonical.CubicDustComplexAuditMatrix
