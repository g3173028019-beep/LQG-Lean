import LQG.Phenomenology.LQCExponentialVolumeLinkHardy

/-! Exact outer-anchor Poincaré estimate for every physical finite
complex-volume array. This is the chain ingredient that controls the
moving potential's gap in the no-zero-atom proof; no Taylor or
continuum substitution appears. -/
namespace LQG.Phenomenology.ExponentialOriginalGapWindow
open Lean.Grind
open LQG.Phenomenology.ExponentialVolumeLinkHardy

section Ordered
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

def sumSites (f : Nat → R) (n m : Nat) : R :=
  match m with
  | 0 => 0
  | k+1 => f n+sumSites f (n+1) k

theorem sumSites_nonneg (f : Nat → R) (n m : Nat) (hf : ∀i,0≤f i) :
    0≤sumSites f n m := by
  induction m generalizing n with
  | zero => simp [sumSites] <;> grind
  | succ k ih => have a := hf n; have b := ih (n+1); simp only [sumSites]; grind

private theorem norm_nonneg (x y : R) : 0≤norm2 x y := by
  have h1 := OrderedRing.sq_nonneg (a:=x)
  have h2 := OrderedRing.sq_nonneg (a:=y)
  unfold norm2; grind

theorem true_chain_nonneg (w s X Y : Nat → R) (n m : Nat)
    (hw : ∀i,0≤w i) (hs : ∀i,0≤s i) :
    0≤dist (chain w s X Y n m) ∧ 0≤energy (chain w s X Y n m) := by
  induction m generalizing n with
  | zero => simp [chain,dist,energy]
  | succ k ih =>
    have tail := ih (n+1)
    have t := hs n
    have z := OrderedRing.mul_nonneg (hw n) (norm_nonneg (X (n+1)-X n) (Y (n+1)-Y n))
    simp only [chain,dist,energy]
    grind

private theorem norm_anchor (x y X Y E : R)
    (diff : norm2 (X-x) (Y-y)≤E) : norm2 x y≤2*(norm2 X Y+E) := by
  have a := OrderedRing.sq_nonneg (a:=x-2*X)
  have b := OrderedRing.sq_nonneg (a:=y-2*Y)
  unfold norm2 at *
  grind

private theorem product_extension (D E s w L : R)
    (hd : 0≤D) (he : 0≤E) (hs : 0≤s) (hw : 0≤w) (hL : 0≤L) :
    D*E≤(s+D)*(w*L+E) := by
  have q := OrderedRing.mul_nonneg hw hL
  have q1 := OrderedRing.mul_nonneg hs he
  have q2 := OrderedRing.mul_nonneg hd q
  have q3 := OrderedRing.mul_nonneg hs q
  grind

/-- Keep the actual sum Σ b(k)|u(k)|², not an unweighted pointwise
jump. The anchor is the true terminal-site field u(n+m), and may lie
in the high-volume potential band rather than at the small-volume
boundary. Site mass and both link weights are arbitrary nonnegative. -/
theorem weighted_window (w s b X Y : Nat → R) (n m : Nat)
    (wi : ∀i,0≤w i) (si : ∀i,0≤s i) (bi : ∀i,0≤b i)
    (inv : ∀i,s i*w i=1) :
    sumSites (fun i => b i*norm2 (X i) (Y i)) n m ≤
      2*sumSites b n m*
      (norm2 (X (n+m)) (Y (n+m))+
        dist (chain w s X Y n m)*energy (chain w s X Y n m)) := by
  induction m generalizing n with
  | zero => simp [sumSites] <;> grind
  | succ k ih =>
    have htail := ih (n+1)
    have hdiff := actual_window w s X Y n (k+1) inv si
    have hsite := norm_anchor (X n) (Y n) (X (n+(k+1))) (Y (n+(k+1)))
      (dist (chain w s X Y n (k+1))*energy (chain w s X Y n (k+1))) hdiff
    have hb := bi n
    have mass := sumSites_nonneg b (n+1) k bi
    have ht0 := true_chain_nonneg w s X Y (n+1) k wi si
    have ix : n+1+k=n+(k+1) := by omega
    rw [ix] at htail
    let d := dist (chain w s X Y (n+1) k)
    let e := energy (chain w s X Y (n+1) k)
    let l := norm2 (X (n+1)-X n) (Y (n+1)-Y n)
    have pc : d*e≤(s n+d)*(w n*l+e) :=
      product_extension d e (s n) (w n) l ht0.1 ht0.2 (si n) (wi n) (norm_nonneg _ _)
    change sumSites (fun i => b i*norm2 (X i) (Y i)) (n+1) k ≤
      2*sumSites b (n+1) k*(norm2 (X (n+(k+1))) (Y (n+(k+1)))+d*e) at htail
    change norm2 (X n) (Y n)≤2*(norm2 (X (n+(k+1))) (Y (n+(k+1)))+
      (s n+d)*(w n*l+e)) at hsite
    have eps := OrderedRing.mul_nonneg mass (show 0≤(s n+d)*(w n*l+e)-d*e by grind)
    have ep := OrderedRing.mul_nonneg hb (show 0≤2*(norm2 (X (n+(k+1)))
      (Y (n+(k+1)))+(s n+d)*(w n*l+e))-norm2 (X n) (Y n) by grind)
    change b n*norm2 (X n) (Y n)+sumSites (fun i => b i*norm2 (X i) (Y i)) (n+1) k ≤
      2*(b n+sumSites b (n+1) k)*(norm2 (X (n+(k+1))) (Y (n+(k+1)))+
        (s n+d)*(w n*l+e))
    grind

/-- Select a true small-amplitude anchor in any nonempty finite
band: weighted minimum times total band mass lies below total
weighted band amplitude. No assumed preferred site is hidden. -/
private theorem min_site (f : Nat → R) (ids : List Nat) (ne : ids≠[]) :
    ∃j∈ids, ∀k∈ids, f j≤f k := by
  induction ids with
  | nil => contradiction
  | cons i is ih =>
    by_cases empty : is=[]
    · subst is; exact ⟨i,by simp,by simp⟩
    · obtain ⟨j,hj,hmin⟩ := ih empty
      by_cases horder : f i≤f j
      · refine ⟨i, by simp, ?_⟩
        intro k hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · grind
        · have t := hmin k hk; grind
      · refine ⟨j, by simp [hj], ?_⟩
        intro k hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · grind
        · exact hmin k hk

private theorem weight_min (f b : Nat → R) (j : Nat) (ids : List Nat)
    (hb : ∀k,0≤b k) (hmin : ∀k∈ids, f j≤f k) :
    (ids.map b).sum*f j≤(ids.map (fun k => b k*f k)).sum := by
  induction ids with
  | nil => simp <;> grind
  | cons k ks ih =>
    have hk := hmin k (by simp)
    have ht : ∀i∈ks, f j≤f i := fun i hi => hmin i (by simp [hi])
    have hh := ih ht
    have extra := OrderedRing.mul_nonneg (hb k) (show 0≤f k-f j by grind)
    simp only [List.map_cons,List.sum_cons]
    grind

theorem exists_outer_anchor (f b : Nat → R) (ids : List Nat)
    (ne : ids≠[]) (hb : ∀k,0≤b k) :
    ∃j∈ids, (ids.map b).sum*f j ≤(ids.map (fun k => b k*f k)).sum := by
  obtain ⟨j,hj,hm⟩ := min_site f ids ne
  exact ⟨j,hj,weight_min f b j ids hb hm⟩

end Ordered
end LQG.Phenomenology.ExponentialOriginalGapWindow
