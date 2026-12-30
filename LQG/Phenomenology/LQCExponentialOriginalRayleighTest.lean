import LQG.Phenomenology.LQCExponentialDyadicRampEnergy

/-! A literal, compactly supported, moving Rayleigh test: its source
volume norm grows as at least k³/2 but its link energy is exactly 3k.
No interval continuum, boundary replacement, or integral estimate. -/
namespace LQG.Phenomenology.ExponentialOriginalRayleighTest
open Lean.Grind
open LQG.Phenomenology.ExponentialOriginalGapWindow
open LQG.Phenomenology.ExponentialDyadicPhysicalWeights
open LQG.Phenomenology.ExponentialDyadicRampEnergy

def rise (k : Nat) : List Rat := List.replicate k 1
def flat (k : Nat) : List Rat := List.replicate k 0
def fall (k : Nat) : List Rat := List.replicate k (-1)
def profile (k : Nat) : List Rat := rise k ++ (flat k ++ fall k)
def state (k n : Nat) : Rat := trial 1 0 (profile k) n
def lastSite (k : Nat) : Nat := stop 1 (profile k)
def weight (k n : Nat) : Rat := mass n*(state k n)^2
def totalMass (k : Nat) : Rat := sumSites (weight k) 1 (lastSite k-1)
def totalLinks (k : Nat) : Rat := sumSites (linkEnergy (state k)) 1 (lastSite k-1)

private theorem cast_s (k : Nat) : (↑(k+1):Rat)=(k:Rat)+1 := by
  rw [Rat.natCast_add]; rfl

theorem sum_repeat (k : Nat) (h : Rat) : (List.replicate k h).sum=(k:Rat)*h := by
  induction k with
  | zero => simp
  | succ k ih => simp only [List.replicate_succ,List.sum_cons,ih,cast_s]; grind

theorem slopes_append (l r : List Rat) : slopes (l++r)=slopes l+slopes r := by
  simp [slopes,List.map_append,List.sum_append]

theorem slope_repeat (k : Nat) (d : Rat) : slopes (List.replicate k d)=(k:Rat)*(d*d) := by
  simp [slopes,List.map_replicate,sum_repeat]

theorem stop_append (M : Nat) (l r : List Rat) :
    stop M (l++r)=stop (stop M l) r := by
  induction l generalizing M with
  | nil => simp [stop]
  | cons d l ih => simpa only [List.cons_append,stop] using ih (2*M)

theorem skip_prefix (M : Nat) (h : Rat) (l r : List Rat) (n : Nat)
    (hn : stop M l≤n) : trial M h (l++r) n=trial (stop M l) (h+l.sum) r n := by
  induction l generalizing M h with
  | nil => simp [stop]; congr 1 <;> grind
  | cons d l ih =>
    have head := stop_le (2*M) l
    have ht : 2*M≤n := by simp only [stop] at hn; omega
    simp only [List.cons_append,stop,List.sum_cons]
    rw [tail_value M h d _ n ht,ih (2*M) (h+d) hn]
    congr 1 <;> grind

theorem within_flat (M k n : Nat) (h : Rat) (r : List Rat)
    (lo : M≤n) (hn : n<stop M (flat k)) : trial M h (flat k++r) n=h := by
  induction k generalizing M with
  | zero => simp only [flat,List.replicate_zero,stop] at hn; omega
  | succ k ih =>
    simp only [flat,List.replicate_succ,stop] at hn
    by_cases hi : n<2*M
    · simp [flat,List.replicate_succ,trial,hi] <;> grind
    · have eqh : h+0=h := by grind
      simpa [flat,List.replicate_succ,trial,hi,eqh] using ih (2*M) (by omega) hn

theorem real_plateau (k n : Nat)
    (lo : stop 1 (rise k)≤n) (hi : n<stop (stop 1 (rise k)) (flat k)) :
    state k n=(k:Rat) := by
  unfold state profile
  rw [skip_prefix 1 0 (rise k) _ n lo]
  rw [within_flat _ _ _ _ _ lo hi]
  simp only [rise,sum_repeat]; grind

theorem state_vanishes (k n : Nat) (hi : lastSite k≤n) : state k n=0 := by
  have skip := skip_prefix 1 0 (profile k) [] n hi
  simp only [List.append_nil,trial] at skip
  unfold state; rw [skip]
  simp only [profile,rise,flat,fall,List.sum_append,sum_repeat]; grind

theorem support_length (k : Nat) : lastSite k=2^(3*k) := by
  simp only [lastSite,stop_power,profile,List.length_append,rise,flat,fall,List.length_replicate,
    Nat.one_mul]
  congr 1 <;> omega

theorem original_energy_exact (k : Nat) : totalLinks k=3*(k:Rat) := by
  unfold totalLinks state lastSite
  rw [full_ramp_energy 1 (by decide)]
  simp only [profile,rise,flat,fall,slopes_append,slope_repeat]; grind

/-- Lower bound on the harmonic mass of *any* stretch of k complete
physical dyadic bands. -/
theorem band_mass_lower (M k : Nat) (hm : 0<M) :
    (k:Rat)/2≤sumSites mass M (stop M (flat k)-M) := by
  induction k generalizing M with
  | zero => simp [flat,stop,sumSites] <;> grind
  | succ k ih =>
    have tail := ih (2*M) (by omega)
    have hstop := stop_le (2*M) (flat k)
    have hlen : stop M (flat (k+1))-M=M+(stop (2*M) (flat k)-2*M) := by
      simp only [flat,List.replicate_succ,stop] at hstop ⊢; omega
    have loc : M+M=2*M := by omega
    rw [hlen,sum_split,loc,cast_s]
    have b := (dyadic_band M hm).1
    grind

private theorem partial_sites (f : Nat → Rat) (s e L : Nat)
    (hs : 1≤s) (he : s≤e) (hE : e≤L) (hp : ∀i,0≤f i) :
    sumSites f s (e-s)≤sumSites f 1 (L-1) := by
  have lens : L-1=(s-1)+((e-s)+(L-e)) := by omega
  have si : 1+(s-1)=s := by omega
  have ei : s+(e-s)=e := by omega
  rw [lens,sum_split,si,sum_split,ei]
  have t := sumSites_nonneg f 1 (s-1) hp
  have s := sumSites_nonneg f e (L-e) hp
  grind

theorem mass_lower (k : Nat) : (k:Rat)^3/2≤totalMass k := by
  let S := stop 1 (rise k)
  let E := stop S (flat k)
  have hs : 1≤S := stop_le .. 
  have he : S≤E := stop_le ..
  have endEq : lastSite k=stop E (fall k) := by simp only [lastSite,profile,stop_append,S,E]
  have eL : E≤lastSite k := by rw [endEq]; apply stop_le
  have part := partial_sites (weight k) S E (lastSite k) hs he eL (by
    intro n; exact Rat.mul_nonneg (mass_nonnegative n) (OrderedRing.sq_nonneg (a:=state k n)))
  have eq := sum_same (weight k) (fun n=>mass n*(k:Rat)^2) S (E-S) (by
    intro i hlo hhi
    have hi : i<E := by omega
    unfold weight; rw [real_plateau k i hlo hi])
  rw [eq,sum_factor] at part
  have b := Rat.mul_le_mul_of_nonneg_right (band_mass_lower S k (by omega))
    (OrderedRing.sq_nonneg (a:=(k:Rat)))
  change (k:Rat)/2*(k:Rat)^2≤sumSites mass S (E-S)*(k:Rat)^2 at b
  unfold totalMass; grind

private theorem point_sum_le (f g : Nat → Rat) (n m : Nat)
    (h : ∀i,n≤i → i<n+m → f i≤g i) : sumSites f n m≤sumSites g n m := by
  induction m generalizing n with
  | zero => simp [sumSites]
  | succ m ih =>
    have p := h n (by omega) (by omega)
    have r := ih (n+1) (by intro i a b; exact h i (by omega) (by omega))
    simp only [sumSites]; grind

/-- Rayleigh numerator of the original (unrescaled) half-line form.
A is the positive geometric coefficient 12πG. P is its true
diagonal wall (domination by any available rational upper wall
suffices). The n=1 amplitude and the tail are genuinely zero. -/
theorem source_rayleigh_bound (k : Nat) (A : Rat) (hA : 0≤A) (P : Nat → Rat)
    (hp : ∀i,1≤i → i<lastSite k → (k:Rat)^2*(P i)≤1) :
    (k:Rat)^2*(A*totalLinks k+sumSites (fun i=>P i*weight k i) 1 (lastSite k-1))
      ≤(6*A+1)*totalMass k := by
  have ks : 1≤lastSite k := stop_le 1 (profile k)
  have hmass := mass_lower k
  have ea := Rat.mul_le_mul_of_nonneg_left (show 3*(k:Rat)^3≤6*totalMass k by grind) hA
  have per := point_sum_le (fun i=>(P i*weight k i)*(k:Rat)^2) (weight k) 1 (lastSite k-1) (by
    intro i il ih
    have hp' := Rat.mul_le_mul_of_nonneg_right (hp i il (by omega))
      (Rat.mul_nonneg (mass_nonnegative i) (OrderedRing.sq_nonneg (a:=state k i)))
    change ((k:Rat)^2*P i)*weight k i≤1*weight k i at hp'
    grind)
  rw [sum_factor] at per
  change _≤totalMass k at per
  rw [original_energy_exact]
  grind

end LQG.Phenomenology.ExponentialOriginalRayleighTest
