import LQG.Canonical.CubicDustFiniteAuditMatrix

/-! Arbitrary-dimensional exact rational interval matrix certification
for the true original finite spin matrices. A symmetric componentwise
error box is paid by a diagonal radius; an exact weighted Gram factor
of the remaining midpoint certifies positivity throughout the box. -/
namespace LQG.Canonical.CubicDustIntervalAuditMatrix
open LQG.Canonical.CubicDustFiniteAuditMatrix

def matAdd (A B : Mat) : Mat := fun i j=>A i j+B i j
def matSub (A B : Mat) : Mat := fun i j=>A i j-B i j
def negMat (A : Mat) : Mat := fun i j=> -A i j

def diag (d : Vec) : Mat := fun i j=>if i=j then d i else 0

def Envelope (n : Nat) (E rad : Mat) : Prop :=
  ∀ i<n,∀ j<n,0≤rad i j ∧ -rad i j≤E i j ∧ E i j≤rad i j

def rowRadius (n : Nat) (rad : Mat) : Vec := fun i=>rs n (rad i)

/-- The scalar two-sided component error can be paid by the actual
quadratic Young bound regardless of signs of the vector entries. -/
theorem entryUpper (u v e eps : Rat) (hp : 0≤eps)
    (hl : -eps≤e) (hh : e≤eps) :
    e*u*v≤eps*(u*u+v*v)/2 := by
  by_cases huv : 0≤u*v
  · have h1:=Rat.mul_le_mul_of_nonneg_right hh huv
    have hs : 0≤(u-v)*(u-v) := by
      by_cases h0 : 0≤u-v
      · exact Rat.mul_nonneg h0 h0
      · have ha:0≤v-u := by grind
        have hb:=Rat.mul_nonneg ha ha
        grind
    have h2:=Rat.mul_nonneg hp hs
    grind
  · have hnp : 0≤ -(u*v) := by grind
    have h1:=Rat.mul_le_mul_of_nonneg_right hl hnp
    have hs : 0≤(u+v)*(u+v) := by
      by_cases h0 : 0≤u+v
      · exact Rat.mul_nonneg h0 h0
      · have ha:0≤ -(u+v) := by grind
        have hb:=Rat.mul_nonneg ha ha
        grind
    have h2:=Rat.mul_nonneg hp hs
    grind

theorem entriesQuad (n : Nat) (E : Mat) (x : Vec) :
    quad n E x=rs n (fun i=>rs n (fun j=>E i j*x i*x j)) := by
  unfold quad dot mv
  apply rsCongr
  intro i hi
  rw [←rsScale]
  apply rsCongr
  intro j hj
  grind

/-- The symmetric row-radius quadratic equality is exact for any
finite dimension; off-diagonal error is never simply dropped. -/
theorem radiusIdentity (n : Nat) (rad : Mat) (hs : Sym n rad) (x : Vec) :
    rs n (fun i=>rs n (fun j=>rad i j*(x i*x i+x j*x j)/2)) =
      rs n (fun i=>rowRadius n rad i*(x i*x i)) := by
  let f : Vec := fun i=>rs n (fun j=>rad i j*x i*x i/2)
  let g : Vec := fun i=>rs n (fun j=>rad i j*x j*x j/2)
  have hsplit : rs n (fun i=>rs n (fun j=>rad i j*(x i*x i+x j*x j)/2))=
      rs n f+rs n g := by
    rw [←rsAdd]
    apply rsCongr
    intro i hi
    unfold f g
    rw [←rsAdd]
    apply rsCongr
    intro j hj
    grind
  have hgf : rs n g=rs n f := by
    unfold f g
    rw [rsSwap n n (fun i j=>rad i j*x j*x j/2)]
    apply rsCongr
    intro i hi
    apply rsCongr
    intro j hj
    rw [hs j hj i hi]
  have hf : ∀ i<n, f i=(x i*x i/2)*rowRadius n rad i := by
    intro i hi
    unfold f rowRadius
    rw [←rsScale]
    apply rsCongr
    intro j hj
    grind
  rw [hsplit,hgf,←rsAdd]
  apply rsCongr
  intro i hi
  rw [hf i hi]
  grind

theorem envelopeUpper (n : Nat) (E rad : Mat) (hr : Sym n rad)
    (h : Envelope n E rad) (x : Vec) :
    quad n E x≤rs n (fun i=>rowRadius n rad i*(x i*x i)) := by
  rw [entriesQuad,←radiusIdentity n rad hr x]
  apply rsMono
  intro i hi
  apply rsMono
  intro j hj
  have h0:=h i hi j hj
  exact entryUpper (x i) (x j) _ _ h0.1 h0.2.1 h0.2.2

theorem negativeEnvelope (n : Nat) (E rad : Mat) (h : Envelope n E rad) :
    Envelope n (negMat E) rad := by
  intro i hi j hj
  have h0:=h i hi j hj
  unfold negMat
  grind

theorem negQuad (n : Nat) (E : Mat) (x : Vec) : quad n (negMat E) x= -quad n E x := by
  rw [entriesQuad,entriesQuad]
  rw [show -rs n (fun i=>rs n (fun j=>E i j*x i*x j)) =(-1)*rs n (fun i=>rs n (fun j=>E i j*x i*x j)) by grind,←rsScale]
  apply rsCongr
  intro i hi
  rw [←rsScale]
  apply rsCongr
  intro j hj
  unfold negMat
  grind

theorem envelopeLower (n : Nat) (E rad : Mat) (hr : Sym n rad)
    (h : Envelope n E rad) (x : Vec) :
    -rs n (fun i=>rowRadius n rad i*(x i*x i))≤quad n E x := by
  have h1:=envelopeUpper n (negMat E) rad hr (negativeEnvelope n E rad h) x
  rw [negQuad] at h1
  grind

/-- Diagonal block coordinate extraction with explicit finite bound. -/
theorem rsDelta (n i : Nat) (f : Vec) (hi : i<n) :
    rs n (fun j=>if j=i then f j else 0)=f i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases h0 : i=n
    · subst i
      change rs n (fun j=>if j=n then f j else 0)+(if n=n then f n else 0)=f n
      have hz : rs n (fun j=>if j=n then f j else 0)=rs n (fun _=>0) := by
        apply rsCongr
        intro j hj
        have hne : j≠n := by omega
        simp [hne]
      rw [hz,rsZero]
      simp
      grind
    · change rs n (fun j=>if j=i then f j else 0)+(if n=i then f n else 0)=f i
      rw [ih i (by omega)]
      have hne : n≠i := by omega
      simp [hne]
      grind

theorem diagAction (n : Nat) (d x : Vec) (i : Nat) (hi : i<n) :
    mv n (diag d) x i=d i*x i := by
  unfold mv
  calc
    _ = rs n (fun j=>if j=i then d i*x j else 0) := by
      apply rsCongr
      intro j hj
      unfold diag
      by_cases h0 : i=j
      · subst j; simp
      · have h1 : j≠i := by omega
        simp [h0,h1]
    _ = _ := rsDelta n i _ hi

theorem diagQuad (n : Nat) (d x : Vec) :
    quad n (diag d) x=rs n (fun i=>d i*(x i*x i)) := by
  unfold quad dot
  apply rsCongr
  intro i hi
  rw [diagAction n d x i hi]
  grind

theorem quadAdd (n : Nat) (A B : Mat) (x : Vec) :
    quad n (matAdd A B) x=quad n A x+quad n B x := by
  rw [entriesQuad,entriesQuad,entriesQuad,←rsAdd]
  apply rsCongr
  intro i hi
  rw [←rsAdd]
  apply rsCongr
  intro j hj
  unfold matAdd
  grind

theorem quadSubMat (n : Nat) (A B : Mat) (x : Vec) :
    quad n (matSub A B) x=quad n A x-quad n B x := by
  rw [entriesQuad,entriesQuad,entriesQuad,←rsSub]
  apply rsCongr
  intro i hi
  rw [←rsSub]
  apply rsCongr
  intro j hj
  unfold matSub
  grind

/-- Robust finite positive certificate throughout the actual
componentwise uncertainty box. -/
theorem intervalPSD (n : Nat) (A midpoint rad : Mat) (hr : Sym n rad)
    (he : Envelope n (matSub A midpoint) rad)
    (hp : PSD n (matSub midpoint (diag (rowRadius n rad)))) : PSD n A := by
  intro x
  have h1:=envelopeLower n (matSub A midpoint) rad hr he x
  rw [quadSubMat] at h1
  have h2:=hp x
  rw [quadSubMat,diagQuad] at h2
  grind

/-- A verified exact weighted Gram of the radius-corrected midpoint
supplies the full interval certificate with no floating eigenvalue premise. -/
theorem intervalFactorPSD (m n : Nat) (A midpoint rad F : Mat) (d : Vec)
    (hr : Sym n rad) (he : Envelope n (matSub A midpoint) rad)
    (hd : ∀ i<m,0≤d i)
    (hf : ∀ i<n,∀ j<n,
      matSub midpoint (diag (rowRadius n rad)) i j=weightedGram m F d i j) : PSD n A :=
  intervalPSD n A midpoint rad hr he
    (verifiedFactorPSD m n (matSub midpoint (diag (rowRadius n rad))) F d hd hf)

#print axioms entryUpper
#print axioms radiusIdentity
#print axioms envelopeUpper
#print axioms envelopeLower
#print axioms diagQuad
#print axioms intervalPSD
#print axioms intervalFactorPSD
end LQG.Canonical.CubicDustIntervalAuditMatrix
