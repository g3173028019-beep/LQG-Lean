import Lean
/- Finite-ray/jet rigidity used to eliminate the spurious high graph-
   symmetry escape in the original ALM arbitrary special-loop tower.
   Exact ordered-field jet arithmetic and finite order proof. -/
namespace LQG.Geometry.ALM2015AnalyticRayGraphRigidity

/-- A finite linearly ordered germ set cannot have a nonidentity
    strictly order-preserving permutation. In fact any strictly
    increasing self-map of Fin n is the identity. -/
theorem increasingFinLower (n : Nat) (f : Fin n → Fin n)
    (hf : ∀ i j, i.val < j.val → (f i).val < (f j).val) :
    ∀ k (hk : k<n), k≤(f ⟨k,hk⟩).val := by
  intro k
  induction k with
  | zero =>
      intro hk
      omega
  | succ k ih =>
      intro hk
      have hk0 : k<n := by omega
      have h0 := ih hk0
      have h1 := hf ⟨k,hk0⟩ ⟨k+1,hk⟩ (by change k<k+1; omega)
      omega

theorem increasingFinGap (n : Nat) (f : Fin n → Fin n)
    (hf : ∀ i j, i.val < j.val → (f i).val < (f j).val)
    (a : Nat) (ha : a<n) :
    ∀ k (hk : a+k<n),
        (f ⟨a,ha⟩).val+k≤(f ⟨a+k,hk⟩).val := by
  intro k
  induction k with
  | zero =>
      intro hk
      simp
  | succ k ih =>
      intro hk
      have hk0 : a+k<n := by omega
      have h0 := ih hk0
      have h1 := hf ⟨a+k,hk0⟩ ⟨a+(k+1),hk⟩ (by change a+k<a+(k+1); omega)
      omega

theorem increasingFinIdentity (n : Nat) (f : Fin n → Fin n)
    (hf : ∀ i j, i.val < j.val → (f i).val < (f j).val) (i : Fin n) :
    f i = i := by
  rcases i with ⟨a,ha⟩
  have hlow := increasingFinLower n f hf a ha
  have hn : a+(n-1-a)<n := by omega
  have hgap := increasingFinGap n f hf a ha (n-1-a) hn
  have htop := (f ⟨a+(n-1-a),hn⟩).isLt
  apply Fin.ext
  change (f ⟨a,ha⟩).val=a
  omega

/-- Positive diagonal scalars cannot make a genuine finite
    projective period between different eigenvalues. Rat is used
    for exact ordered algebra; the analytic argument is the same
    positive-power strict monotonicity over the reals. -/
theorem ratPowPos (a : Rat) (ha : 0<a) (m : Nat) : 0<a^m :=
  Rat.pow_pos ha

private theorem ratLtTrans {a b c : Rat} (hab : a<b) (hbc : b<c) : a<c := by
  apply Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt hab) (Rat.le_of_lt hbc))
  intro h
  subst c
  exact (Rat.not_lt.mpr (Rat.le_of_lt hab)) hbc

theorem ratPowStrict (a b : Rat) (ha : 0<a) (hab : a<b) :
    ∀ m : Nat, a^(m+1)<b^(m+1) := by
  intro m
  induction m with
  | zero => simpa using hab
  | succ m ih =>
      have hb : 0<b := ratLtTrans ha hab
      calc
        a^(m+1+1)=a^(m+1)*a := Rat.pow_succ a (m+1)
        _ < b^(m+1)*a := Rat.mul_lt_mul_of_pos_right ih ha
        _ < b^(m+1)*b := Rat.mul_lt_mul_of_pos_left hab (ratPowPos b hb (m+1))
        _ = b^(m+1+1) := (Rat.pow_succ b (m+1)).symm

theorem positivePeriodEqual (a b : Rat) (ha : 0<a) (hb : 0<b)
    (m : Nat) (h : a^(m+1)=b^(m+1)) : a=b := by
  rcases (Rat.le_total : a≤b ∨ b≤a) with hle | hge
  · rcases Rat.le_iff_lt_or_eq.mp hle with hab | he
    · have hh := ratPowStrict a b ha hab m
      rw [h] at hh
      exact (Rat.lt_irrefl hh).elim
    · exact he
  · rcases Rat.le_iff_lt_or_eq.mp hge with hba | he
    · have hh := ratPowStrict b a hb hba m
      rw [h] at hh
      exact (Rat.lt_irrefl hh).elim
    · exact he.symm

/-- A nonzero pair of coordinates in a periodic ray has equal
    positive diagonal multipliers. Once the common projective
    multiplier cancels, this is exact arithmetic. -/
theorem periodicTwoCoordinates
    (a b μ x y : Rat) (ha : 0<a) (hb : 0<b)
    (hx : x≠0) (hy : y≠0)
    (m : Nat)
    (hxa : a^(m+1)*x=μ*x) (hyb : b^(m+1)*y=μ*y) : a=b := by
  have ax : a^(m+1)=μ := by
    have hx1 := congrArg (fun z : Rat => z/x) hxa
    simpa only [Rat.mul_div_cancel hx] using hx1
  have byy : b^(m+1)=μ := by
    have hy1 := congrArg (fun z : Rat => z/y) hyb
    simpa only [Rat.mul_div_cancel hy] using hy1
  exact positivePeriodEqual a b ha hb m (ax.trans byy.symm)

abbrev Jet := Nat → Rat
def AgreeBelow (r : Nat) (u v : Jet) : Prop :=
  ∀ i<r, u i=v i
def coeffProd (u v : Jet) (n : Nat) : Rat :=
  ((List.range (n+1)).map (fun i=>u i*v (n-i))).foldl (·+·) 0

/-- For two vanishing coordinate germs, differences beginning in
    degree r cannot affect any product of two coordinates through
    degree r. This is the exact coefficient step that removes all
    nonlinear terms of a local diffeomorphism's Taylor expansion. -/
theorem productTermSame (r n i : Nat) (hn : n≤r) (hi : i≤n)
    (u u' v v' : Jet)
    (u0 : u 0=0) (u'0 : u' 0=0) (v0 : v 0=0) (v'0 : v' 0=0)
    (hu : AgreeBelow r u u') (hv : AgreeBelow r v v') :
    u i*v (n-i)=u' i*v' (n-i) := by
  by_cases hir : i<r
  · by_cases hjr : n-i<r
    · rw [hu i hir,hv (n-i) hjr]
    · have hiz : i=0 := by omega
      simp [hiz,u0,u'0]
  · have hjz : n-i=0 := by omega
    simp [hjz,v0,v'0]

theorem polynomialQuadraticStable (r n : Nat) (hn : n≤r)
    (u u' v v' : Jet)
    (u0 : u 0=0) (u'0 : u' 0=0) (v0 : v 0=0) (v'0 : v' 0=0)
    (hu : AgreeBelow r u u') (hv : AgreeBelow r v v') :
    coeffProd u v n=coeffProd u' v' n := by
  unfold coeffProd
  have hmap :
    (List.range (n+1)).map (fun i=>u i*v (n-i)) =
    (List.range (n+1)).map (fun i=>u' i*v' (n-i)) := by
    apply List.map_congr_left
    intro i hmem
    have hi : i≤n := by
      have hm := List.mem_range.mp hmem
      omega
    exact productTermSame r n i hn hi u u' v v' u0 u'0 v0 v'0 hu hv
  rw [hmap]

theorem productAtZero (u v : Jet) (u0 : u 0=0) (v0 : v 0=0) :
    coeffProd u v 0=0 := by
  simp [coeffProd,v0,Rat.zero_add]

/-- Iterating the product step covers Taylor monomials of *every*
    nonlinear degree; not just quadratic terms. -/
def monomialJet : List Jet → Jet
| [] => fun i=>if i=0 then 1 else 0
| u::us => coeffProd u (monomialJet us)

-- A formulation using nonempty monomials starts with the leading factor.
def nonemptyProduct (u : Jet) : List Jet → Jet
| [] => u
| v::vs => nonemptyProduct (coeffProd u v) vs

theorem nonemptyPreservation (r : Nat) (u u' : Jet)
    (u0 : u 0=0) (u'0 : u' 0=0)
    (hu : AgreeBelow r u u')
    (vs : List (Jet×Jet))
    (hz : ∀ v∈vs, v.1 0=0 ∧ v.2 0=0 ∧ AgreeBelow r v.1 v.2) :
    AgreeBelow r (nonemptyProduct u (vs.map Prod.fst))
                      (nonemptyProduct u' (vs.map Prod.snd)) := by
  induction vs generalizing u u' with
  | nil =>
      exact hu
  | cons v vs ih =>
      have hv := hz v (by simp)
      have htail : ∀ w∈vs, w.1 0=0 ∧ w.2 0=0 ∧ AgreeBelow r w.1 w.2 := by
        intro w hw
        exact hz w (by simp [hw])
      simp only [List.map_cons,nonemptyProduct]
      apply ih (coeffProd u v.1) (coeffProd u' v.2)
        (productAtZero _ _ u0 hv.1)
        (productAtZero _ _ u'0 hv.2.1)
      · intro n hn
        exact polynomialQuadraticStable r n (by omega) u u' v.1 v.2
          u0 u'0 hv.1 hv.2.1 hu hv.2.2
      · exact htail

/-- For degree at least two, the stronger equality through the
    first differing order r holds through all subsequent products. -/
theorem nonlinearMonomialStable (r : Nat) (u u' v v' : Jet)
    (u0 : u 0=0) (u'0 : u' 0=0) (v0 : v 0=0) (v'0 : v' 0=0)
    (hu : AgreeBelow r u u') (hv : AgreeBelow r v v')
    (vs : List (Jet×Jet))
    (hz : ∀ w∈vs, w.1 0=0 ∧ w.2 0=0 ∧ AgreeBelow r w.1 w.2) :
    AgreeBelow (r+1)
      (nonemptyProduct (coeffProd u v) (vs.map Prod.fst))
      (nonemptyProduct (coeffProd u' v') (vs.map Prod.snd)) := by
  induction vs generalizing u u' v v' with
  | nil =>
      intro n hn
      exact polynomialQuadraticStable r n (by omega) u u' v v'
        u0 u'0 v0 v'0 hu hv
  | cons w ws ih =>
      have hw:=hz w (by simp)
      have htail : ∀ z∈ws, z.1 0=0 ∧ z.2 0=0 ∧ AgreeBelow r z.1 z.2 := by
        intro z hz0
        exact hz z (by simp [hz0])
      simp only [List.map_cons,nonemptyProduct]
      apply ih (coeffProd u v) (coeffProd u' v') w.1 w.2
        (productAtZero _ _ u0 v0) (productAtZero _ _ u'0 v'0)
        hw.1 hw.2.1
      · intro n hn
        exact polynomialQuadraticStable r n (by omega) u u' v v'
          u0 u'0 v0 v'0 hu hv
      · exact hw.2.2
      · exact htail

/-- The first difference after a positive diagonal linear part
    plus arbitrary Taylor-nonlinear terms has the same sign; the
    latter coefficients are equal by nonlinearMonomialStable. -/
theorem leadingLinearPart (a x y p q : Rat) (h : p=q) :
    (a*x+p)-(a*y+q)=a*(x-y) := by
  rw [h]
  grind

def lexPos (x y : Rat) : Prop := 0<x ∨ (x=0 ∧ 0<y)

/-- The transverse first-nonzero coefficient's lexicographic
    sign is unchanged by any two positive diagonal factors. -/
theorem lexSignPositiveDiagonal (a b x y : Rat) (ha : 0<a) (hb : 0<b) :
    lexPos (a*x) (b*y) ↔ lexPos x y := by
  unfold lexPos
  have he : a*x=0 ↔ x=0 := by
    constructor
    · intro hh
      exact (Rat.mul_eq_zero.mp hh).resolve_left (Rat.ne_of_gt ha)
    · intro hh
      simp [hh]
  rw [Rat.mul_pos_iff_of_pos_left ha,Rat.mul_pos_iff_of_pos_left hb,he]

/-- Reparameterization contributes a positive scalar power:
    division by lambda^r cannot reverse the leading order. -/
theorem lexSignAfterReparam (lam a b x y : Rat)
    (hlam : 0<lam) (ha : 0<a) (hb : 0<b) (r : Nat) :
    lexPos ((a/lam^r)*x) ((b/lam^r)*y) ↔ lexPos x y := by
  apply lexSignPositiveDiagonal _ _ _ _
  · apply (Rat.lt_div_iff (ratPowPos lam hlam r)).mpr
    simpa [Rat.zero_mul] using ha
  · apply (Rat.lt_div_iff (ratPowPos lam hlam r)).mpr
    simpa [Rat.zero_mul] using hb

/-- The edge-permutation action is faithful once each finite
    ordered germ set in each fixed ray is preserved. This
    combines the nonidentity exclusion with an edge action
    determined by its incident germs. -/
theorem allRayOrdersFixed
    {Ray : Type} (n : Ray→Nat)
    (mapGerm : ∀ r : Ray, Fin (n r)→Fin (n r))
    (h : ∀ (r : Ray) i j, i.val<j.val →
      (mapGerm r i).val<(mapGerm r j).val) :
    ∀ r i, mapGerm r i=i := by
  intro r i
  exact increasingFinIdentity (n r) (mapGerm r) (h r) i

theorem edgeActionFaithful
    {Ray Edge : Type} (n : Ray→Nat)
    (place : Edge → Sigma (fun r=>Fin (n r)))
    (hinj : Function.Injective place)
    (mapGerm : ∀ r, Fin (n r)→Fin (n r))
    (edgeMap : Edge→Edge)
    (h : ∀ (r : Ray) i j, i.val<j.val →
      (mapGerm r i).val<(mapGerm r j).val)
    (hinc : ∀ e, place (edgeMap e) =
       ⟨(place e).1,mapGerm (place e).1 (place e).2⟩) :
    ∀ e, edgeMap e=e := by
  intro e
  apply hinj
  rw [hinc,allRayOrdersFixed n mapGerm h]

#print axioms increasingFinIdentity
#print axioms positivePeriodEqual
#print axioms nonlinearMonomialStable
#print axioms lexSignAfterReparam
#print axioms edgeActionFaithful
end LQG.Geometry.ALM2015AnalyticRayGraphRigidity
