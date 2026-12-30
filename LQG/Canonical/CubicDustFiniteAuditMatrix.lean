import Std

/-! Dimension-independent exact rational finite-matrix certificate
algebra for the original rectangular clock/master audit. Entries are
functions of natural indices, and EVERY sum is explicitly restricted
to its stated dimension; no zero-extension is silently imposed. -/
namespace LQG.Canonical.CubicDustFiniteAuditMatrix

abbrev Vec := Nat → Rat
abbrev Mat := Nat → Nat → Rat

def rs : Nat → Vec → Rat
  | 0, _ => 0
  | n+1, f => rs n f + f n

theorem rsCongr (n : Nat) (f g : Vec) (h : ∀ i<n, f i=g i) :
    rs n f=rs n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rs n f+f n=rs n g+g n
    rw [ih (fun i hi => h i (by omega)),h n (by omega)]

theorem rsAdd (n : Nat) (f g : Vec) :
    rs n (fun i => f i+g i)=rs n f+rs n g := by
  induction n with
  | zero => simp [rs] <;> grind
  | succ n ih =>
    change rs n (fun i => f i+g i)+(f n+g n)=(rs n f+f n)+(rs n g+g n)
    rw [ih]
    grind

theorem rsScale (n : Nat) (c : Rat) (f : Vec) :
    rs n (fun i => c*f i)=c*rs n f := by
  induction n with
  | zero => simp [rs] <;> grind
  | succ n ih =>
    change rs n (fun i => c*f i)+c*f n=c*(rs n f+f n)
    rw [ih]
    grind

theorem rsSub (n : Nat) (f g : Vec) :
    rs n (fun i => f i-g i)=rs n f-rs n g := by
  induction n with
  | zero => simp [rs] <;> grind
  | succ n ih =>
    change rs n (fun i => f i-g i)+(f n-g n)=(rs n f+f n)-(rs n g+g n)
    rw [ih]
    grind

theorem rsNonneg (n : Nat) (f : Vec) (h : ∀ i<n, 0≤f i) : 0≤rs n f := by
  induction n with
  | zero => simp [rs] <;> grind
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    change 0≤rs n f+f n
    grind

theorem rsMono (n : Nat) (f g : Vec) (h : ∀ i<n, f i≤g i) : rs n f≤rs n g := by
  induction n with
  | zero => simp [rs] <;> grind
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    change rs n f+f n≤rs n g+g n
    grind

theorem rsMonoLength (k n : Nat) (f : Vec) (hkn : k≤n)
    (hp : ∀ i<n, 0≤f i) : rs k f≤rs n f := by
  induction n generalizing k with
  | zero =>
    have h0 : k=0 := by omega
    rw [h0]
    exact Rat.le_refl
  | succ n ih =>
    by_cases h0 : k=n+1
    · subst k
      exact Rat.le_refl
    · have h1 := ih k (by omega) (fun i hi => hp i (by omega))
      have h2 := hp n (by omega)
      change rs k f≤rs n f+f n
      grind

theorem rsSwap (m n : Nat) (f : Nat → Nat → Rat) :
    rs m (fun i => rs n (fun j=>f i j)) =
    rs n (fun j => rs m (fun i=>f i j)) := by
  induction m with
  | zero =>
    change 0=rs n (fun _=>0)
    induction n with
    | zero => rfl
    | succ n ih =>
      change 0=rs n (fun _=>0)+0
      grind
  | succ m ih =>
    change rs m (fun i => rs n (fun j=>f i j))+rs n (fun j=>f m j)=
      rs n (fun j => rs m (fun i=>f i j)+f m j)
    rw [ih,rsAdd]

def dot (n : Nat) (x y : Vec) : Rat := rs n (fun i=>x i*y i)
def add (x y : Vec) : Vec := fun i=>x i+y i
def sub (x y : Vec) : Vec := fun i=>x i-y i
def smul (c : Rat) (x : Vec) : Vec := fun i=>c*x i
def mv (n : Nat) (A : Mat) (x : Vec) : Vec := fun i=>rs n (fun j=>A i j*x j)
def trans (A : Mat) : Mat := fun i j=>A j i
def gram (m : Nat) (A : Mat) : Mat := fun i j=>rs m (fun k=>A k i*A k j)
def weightedGram (m : Nat) (A : Mat) (d : Vec) : Mat :=
  fun i j=>rs m (fun k=>A k i*d k*A k j)
def quad (n : Nat) (M : Mat) (x : Vec) : Rat := dot n x (mv n M x)
def PSD (n : Nat) (M : Mat) : Prop := ∀ x : Vec, 0≤quad n M x
def Sym (n : Nat) (M : Mat) : Prop := ∀ i<n, ∀ j<n, M i j=M j i

/-- True finite Euclidean norm squares are nonnegative. -/
theorem normSqPos (n : Nat) (x : Vec) : 0≤dot n x x := by
  unfold dot
  apply rsNonneg
  intro i hi
  by_cases hx : 0≤x i
  · exact Rat.mul_nonneg hx hx
  · have hp : 0≤ -x i := by grind
    have h := Rat.mul_nonneg hp hp
    grind

theorem dotComm (n : Nat) (x y : Vec) : dot n x y=dot n y x := by
  unfold dot
  apply rsCongr
  intro i hi
  grind

theorem dotCongrR (n : Nat) (x y z : Vec) (h : ∀ i<n,y i=z i) :
    dot n x y=dot n x z := by
  unfold dot
  apply rsCongr
  intro i hi
  rw [h i hi]

theorem dotAddR (n : Nat) (x y z : Vec) : dot n x (add y z)=dot n x y+dot n x z := by
  unfold dot add
  rw [←rsAdd]
  apply rsCongr
  intro i hi
  grind

theorem dotSubR (n : Nat) (x y z : Vec) : dot n x (sub y z)=dot n x y-dot n x z := by
  unfold dot sub
  rw [←rsSub]
  apply rsCongr
  intro i hi
  grind

theorem dotSubL (n : Nat) (x y z : Vec) : dot n (sub x y) z=dot n x z-dot n y z := by
  rw [dotComm n (sub x y) z,dotSubR,dotComm n z x,dotComm n z y]

theorem dotScaleR (n : Nat) (c : Rat) (x y : Vec) : dot n x (smul c y)=c*dot n x y := by
  unfold dot smul
  rw [←rsScale]
  apply rsCongr
  intro i hi
  grind

theorem dotScaleL (n : Nat) (c : Rat) (x y : Vec) : dot n (smul c x) y=c*dot n x y := by
  rw [dotComm n (smul c x) y,dotScaleR,dotComm n y x]

theorem mvSub (n : Nat) (M : Mat) (x y : Vec) (i : Nat) :
    mv n M (sub x y) i=mv n M x i-mv n M y i := by
  unfold mv sub
  rw [←rsSub]
  apply rsCongr
  intro j hj
  grind

/-- The rectangular finite adjoint identity, with arbitrary input
and output dimensions. -/
theorem rectangularAdjoint (m n : Nat) (A : Mat) (x y : Vec) :
    dot n x (mv m (trans A) y)=dot m (mv n A x) y := by
  unfold dot mv trans
  calc
    _ = rs n (fun i=>rs m (fun j=>x i*(A j i*y j))) := by
      apply rsCongr
      intro i hi
      rw [rsScale]
    _ = rs m (fun j=>rs n (fun i=>x i*(A j i*y j))) := rsSwap n m _
    _ = rs m (fun j=>rs n (fun i=>A j i*x i)*y j) := by
      apply rsCongr
      intro j hj
      rw [show rs n (fun i=>A j i*x i)*y j=y j*rs n (fun i=>A j i*x i) by grind,←rsScale]
      apply rsCongr
      intro i hi
      grind

theorem gramAction (m n : Nat) (A : Mat) (x : Vec) (i : Nat) :
    mv n (gram m A) x i=mv m (trans A) (mv n A x) i := by
  unfold mv gram trans
  calc
    _ = rs n (fun j=>rs m (fun k=>(A k i*A k j)*x j)) := by
      apply rsCongr
      intro j hj
      rw [show rs m (fun k=>A k i*A k j)*x j=x j*rs m (fun k=>A k i*A k j) by grind,←rsScale]
      apply rsCongr
      intro k hk
      grind
    _ = rs m (fun k=>rs n (fun j=>(A k i*A k j)*x j)) := rsSwap n m _
    _ = rs m (fun k=>A k i*rs n (fun j=>A k j*x j)) := by
      apply rsCongr
      intro k hk
      rw [←rsScale]
      apply rsCongr
      intro j hj
      grind

theorem gramQuadratic (m n : Nat) (A : Mat) (x : Vec) :
    quad n (gram m A) x=dot m (mv n A x) (mv n A x) := by
  unfold quad
  calc
    _ = dot n x (mv m (trans A) (mv n A x)) := dotCongrR n _ _ _ (fun i _=>gramAction m n A x i)
    _ = _ := rectangularAdjoint m n A x (mv n A x)

theorem gramPSD (m n : Nat) (A : Mat) : PSD n (gram m A) := by
  intro x
  rw [gramQuadratic]
  exact normSqPos _ _

theorem gramSym (m n : Nat) (A : Mat) : Sym n (gram m A) := by
  intro i hi j hj
  unfold gram
  apply rsCongr
  intro k hk
  grind

/-- Keeping more genuine output rows increases the rectangular
Gram form in Loewner order for all finite input vectors. -/
theorem outputRowsMonotone (k m n : Nat) (A : Mat) (x : Vec) (h : k≤m) :
    quad n (gram k A) x≤quad n (gram m A) x := by
  rw [gramQuadratic,gramQuadratic]
  unfold dot
  apply rsMonoLength _ _ _ h
  intro i hi
  by_cases hx : 0≤mv n A x i
  · exact Rat.mul_nonneg hx hx
  · have hp : 0≤ -mv n A x i := by grind
    have hm:=Rat.mul_nonneg hp hp
    grind

/-- Physical diagonal weights, e.g. a finite spectral inverse output
volume or a rational positive LDLᵀ weight. -/
def weighted (d y : Vec) : Vec := fun i=>d i*y i

theorem weightedGramAction (m n : Nat) (A : Mat) (d x : Vec) (i : Nat) :
    mv n (weightedGram m A d) x i=mv m (trans A) (weighted d (mv n A x)) i := by
  unfold mv weightedGram weighted trans
  calc
    _ = rs n (fun j=>rs m (fun k=>(A k i*d k*A k j)*x j)) := by
      apply rsCongr
      intro j hj
      rw [show rs m (fun k=>A k i*d k*A k j)*x j=x j*rs m (fun k=>A k i*d k*A k j) by grind,←rsScale]
      apply rsCongr
      intro k hk
      grind
    _ = rs m (fun k=>rs n (fun j=>(A k i*d k*A k j)*x j)) := rsSwap n m _
    _ = rs m (fun k=>A k i*(d k*rs n (fun j=>A k j*x j))) := by
      apply rsCongr
      intro k hk
      rw [show A k i*(d k*rs n (fun j=>A k j*x j))=(A k i*d k)*rs n (fun j=>A k j*x j) by grind,←rsScale]
      apply rsCongr
      intro j hj
      grind

theorem weightedGramQuadratic (m n : Nat) (A : Mat) (d x : Vec) :
    quad n (weightedGram m A d) x=dot m (mv n A x) (weighted d (mv n A x)) := by
  unfold quad
  calc
    _ = dot n x (mv m (trans A) (weighted d (mv n A x))) :=
      dotCongrR n _ _ _ (fun i _=>weightedGramAction m n A d x i)
    _ = _ := rectangularAdjoint m n A x (weighted d (mv n A x))

theorem weightedGramPSD (m n : Nat) (A : Mat) (d : Vec) (hd : ∀ i<m, 0≤d i) :
    PSD n (weightedGram m A d) := by
  intro x
  rw [weightedGramQuadratic]
  unfold dot weighted
  apply rsNonneg
  intro i hi
  have hsq : 0≤(mv n A x i)*(mv n A x i) := by
    by_cases h0 : 0≤mv n A x i
    · exact Rat.mul_nonneg h0 h0
    · have h1 : 0≤ -mv n A x i := by grind
      have h2:=Rat.mul_nonneg h1 h1
      grind
  have h := Rat.mul_nonneg (hd i hi) hsq
  grind

theorem weightedGramSym (m n : Nat) (A : Mat) (d : Vec) : Sym n (weightedGram m A d) := by
  intro i hi j hj
  unfold weightedGram
  apply rsCongr
  intro k hk
  grind

/-- A computed entrywise factorization M=Aᵀ diag(d) A with d≥0
is a rigorous finite PSD certificate (no approximate eigenvalues). -/
theorem verifiedFactorPSD (m n : Nat) (M A : Mat) (d : Vec)
    (hd : ∀ i<m, 0≤d i)
    (hf : ∀ i<n, ∀ j<n, M i j=weightedGram m A d i j) : PSD n M := by
  intro x
  have he : quad n M x=quad n (weightedGram m A d) x := by
    unfold quad
    apply dotCongrR
    intro i hi
    unfold mv
    apply rsCongr
    intro j hj
    rw [hf i hi j hj]
  rw [he]
  exact weightedGramPSD m n A d hd x

/-- Symmetry of an arbitrary stated finite matrix gives the complete
bilinear transposition identity on the declared dimension. -/
theorem symmetricBilinear (n : Nat) (M : Mat) (h : Sym n M) (x y : Vec) :
    dot n x (mv n M y)=dot n y (mv n M x) := by
  have hj : ∀ i<n, mv n M y i=mv n (trans M) y i := by
    intro i hi
    unfold mv trans
    apply rsCongr
    intro j hj
    rw [h i hi j hj]
  rw [dotCongrR n x _ _ hj,rectangularAdjoint n n M x y,dotComm]

theorem quadSub (n : Nat) (M : Mat) (h : Sym n M) (x y : Vec) :
    quad n M (sub x y)=quad n M x+quad n M y-2*dot n x (mv n M y) := by
  unfold quad
  rw [dotCongrR n (sub x y) _ (sub (mv n M x) (mv n M y)) (fun i _=>mvSub n M x y i)]
  rw [dotSubR,dotSubL,dotSubL,symmetricBilinear n M h y x]
  grind

/-- Exact finite variational completion. The target equations need
only hold on the actual prescribed finite dimension. -/
theorem variationalCompletion (n : Nat) (M : Mat) (h : Sym n M) (f x y : Vec)
    (solve : ∀ i<n, mv n M y i=f i) :
    dot n f y-(2*dot n f x-quad n M x)=quad n M (sub x y) := by
  rw [quadSub n M h x y]
  have hy : quad n M y=dot n f y := by
    unfold quad
    rw [dotCongrR n y _ f solve,dotComm]
  rw [hy,dotCongrR n x _ f solve,dotComm n x f]
  grind

theorem variationalMaximum (n : Nat) (M : Mat) (hs : Sym n M) (hp : PSD n M) (f x y : Vec)
    (solve : ∀ i<n,mv n M y i=f i) :
    2*dot n f x-quad n M x≤dot n f y := by
  have h := variationalCompletion n M hs f x y solve
  have hq := hp (sub x y)
  grind

/-- Young's inequality from an actual finite vector norm square,
not by postulating a scalar Rayleigh bound. -/
theorem finiteYoung (n : Nat) (r e : Vec) (s : Rat) :
    2*s*dot n r e≤dot n r r+s^2*dot n e e := by
  have hp := normSqPos n (sub r (smul s e))
  rw [dotSubL,dotSubR,dotSubR,dotScaleR,dotScaleL,dotScaleL,dotScaleR,dotComm n e r] at hp
  grind

/-- Shifted positive form at the exact real resolvent parameter s. -/
def applyShift (n : Nat) (M : Mat) (s : Rat) (x : Vec) : Vec :=
  add (mv n M x) (smul s x)
def shiftedQuad (n : Nat) (M : Mat) (s : Rat) (x : Vec) : Rat :=
  dot n x (applyShift n M s x)

theorem shiftedQuadSplit (n : Nat) (M : Mat) (s : Rat) (x : Vec) :
    shiftedQuad n M s x=quad n M x+s*dot n x x := by
  unfold shiftedQuad applyShift quad
  rw [dotAddR,dotScaleR]

theorem shiftSub (n : Nat) (M : Mat) (s : Rat) (x y : Vec) (i : Nat) :
    applyShift n M s (sub x y) i=applyShift n M s x i-applyShift n M s y i := by
  unfold applyShift add smul
  rw [mvSub]
  unfold sub
  grind

theorem shiftedCoercive (n : Nat) (M : Mat) (s : Rat) (hp : PSD n M) (x : Vec) :
    s*dot n x x≤shiftedQuad n M s x := by
  rw [shiftedQuadSplit]
  have h := hp x
  grind

/-- Actual finite a posteriori resolvent residual certificate:
if x is an exact solution of the shifted system and y is a trial,
then s times its entire shifted form error is bounded by the true
finite residual norm square. -/
theorem residualCertificate (n : Nat) (M : Mat) (s : Rat) (f x y : Vec)
    (hs : 0<s) (hp : PSD n M)
    (solve : ∀ i<n, applyShift n M s x i=f i) :
    s*shiftedQuad n M s (sub x y) ≤
      dot n (sub f (applyShift n M s y)) (sub f (applyShift n M s y)) := by
  let e := sub x y
  let r := sub f (applyShift n M s y)
  have he : ∀ i<n, applyShift n M s e i=r i := by
    intro i hi
    unfold e r
    rw [shiftSub,solve i hi]
    rfl
  have hq : shiftedQuad n M s e=dot n r e := by
    unfold shiftedQuad
    rw [dotCongrR n e _ r he,dotComm]
  have hY := finiteYoung n r e s
  have hC := shiftedCoercive n M s hp e
  have hmul := Rat.mul_le_mul_of_nonneg_left hC (Rat.le_of_lt hs)
  change s*shiftedQuad n M s e≤dot n r r
  grind

/-- An entry of a nonnegative finite sum is bounded by the total. -/
theorem positiveTerm (n i : Nat) (f : Vec) (hi : i<n) (hp : ∀ j<n,0≤f j) :
    f i≤rs n f := by
  have h1:=rsMonoLength (i+1) n f (by omega) hp
  have h2:=rsNonneg i f (fun j hj=>hp j (by omega))
  change rs i f+f i≤rs n f at h1
  grind

theorem normZeroComponents (n : Nat) (x : Vec) (h : dot n x x=0) : ∀ i<n, x i=0 := by
  intro i hi
  have hp : ∀ j<n, 0≤x j*x j := by
    intro j hj
    by_cases h0 : 0≤x j
    · exact Rat.mul_nonneg h0 h0
    · have h1 : 0≤ -x j := by grind
      have h2:=Rat.mul_nonneg h1 h1
      grind
  have hterm:=positiveTerm n i (fun j=>x j*x j) hi hp
  unfold dot at h
  have hzero : x i*x i=0 := by have h0:=hp i hi; grind
  by_cases heq : x i=0
  · exact heq
  · by_cases hpos : 0<x i
    · have h1:=Rat.mul_pos hpos hpos
      rw [hzero] at h1
      grind
    · have hn : 0< -x i := by grind
      have hp2:=Rat.mul_pos hn hn
      have hp3 : (-x i)*(-x i)=x i*x i := by grind
      rw [hp3,hzero] at hp2
      grind

theorem rsZero (n : Nat) : rs n (fun _=>0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rs n (fun _=>0)+0=0
    rw [ih]
    grind

/-- At strictly positive s the finite shifted positive system
has at most one solution on its declared input dimension. -/
theorem shiftedUnique (n : Nat) (M : Mat) (s : Rat) (f x y : Vec)
    (hs : 0<s) (hp : PSD n M)
    (hx : ∀ i<n, applyShift n M s x i=f i)
    (hy : ∀ i<n, applyShift n M s y i=f i) :
    ∀ i<n, x i=y i := by
  let e:=sub x y
  let r:=sub f (applyShift n M s y)
  have hr : ∀ i<n, r i=0 := by
    intro i hi
    unfold r sub
    rw [hy i hi]
    grind
  have hz : dot n r r=0 := by
    unfold dot
    have he : rs n (fun i=>r i*r i)=rs n (fun _=>0) := by
      apply rsCongr
      intro i hi
      rw [hr i hi]
      grind
    rw [he,rsZero]
  have hR:=residualCertificate n M s f x y hs hp hx
  change s*shiftedQuad n M s e≤dot n r r at hR
  rw [hz] at hR
  have hq : shiftedQuad n M s e≤0 := by
    have hr0 : s*shiftedQuad n M s e≤s*0 := by grind
    exact Rat.le_of_mul_le_mul_left hr0 hs
  have hC:=shiftedCoercive n M s hp e
  have hn:=normSqPos n e
  have he0 : dot n e e=0 := by
    have hh : s*dot n e e≤s*0 := by grind
    have hzero:=Rat.le_of_mul_le_mul_left hh hs
    grind
  have eq:=normZeroComponents n e he0
  intro i hi
  have h:=eq i hi
  unfold e sub at h
  grind

#print axioms rsSwap
#print axioms rectangularAdjoint
#print axioms gramPSD
#print axioms weightedGramPSD
#print axioms verifiedFactorPSD
#print axioms outputRowsMonotone
#print axioms symmetricBilinear
#print axioms variationalCompletion
#print axioms variationalMaximum
#print axioms finiteYoung
#print axioms residualCertificate
#print axioms shiftedUnique
end LQG.Canonical.CubicDustFiniteAuditMatrix
