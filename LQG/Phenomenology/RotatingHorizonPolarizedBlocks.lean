import Std

/-! # Actual SU(2)_k paths at fixed extensive rotating-horizon charge
This finite construction supplies the lower bound for the exact polarized
all-colour entropy rate. No subtraction of almost equal magnetic
multiplicities is assumed. Each legal path is an ordered set of labelled
punctures and its channel heights. The pressure/area limit is analytic
in notes/phenomenology/horizon-exact-rotating-rate.md. -/
namespace LQG.Phenomenology.RotatingPolarizedBlocks

structure Letter where
  color : Int
  mag : Int
  positive : 0 < color
  lo : -color ≤ mag
  hi : mag ≤ color
  parity : (color+mag)%2=0

/-- Actual doubled-label SU(2)_k fusion rule, including both the affine
wall and ordinary spin triangle, rather than just a magnetic walk. -/
def Fusion (k h a t : Int) : Prop :=
  0≤h ∧ h≤k ∧ 0<a ∧ a≤k ∧ 0≤t ∧ t≤k ∧ h≤a+t ∧ a≤h+t ∧
    t≤h+a ∧ h+a+t≤2*k ∧ (h+a+t)%2=0

def legal (k h : Int) : List Letter → Prop
  | [] => True
  | a::as => Fusion k h a.color (h+a.mag) ∧ legal k (h+a.mag) as

def budget : List Letter → Int
  | [] => 0
  | a::as => a.color+budget as
def net : List Letter → Int
  | [] => 0
  | a::as => a.mag+net as

theorem budget_nonneg (w : List Letter) : 0 ≤ budget w := by
  induction w with
  | nil => decide
  | cons a as ih => have h:=a.positive; simp only [budget]; omega

theorem honest_step (k h : Int) (a : Letter) (bot : a.color≤h)
    (top : h+a.color≤k) : Fusion k h a.color (h+a.mag) := by
  have lo:=a.lo; have hi:=a.hi; have pos:=a.positive; have par:=a.parity
  unfold Fusion
  omega

/-- All prefix fluctuations are absorbed by their own still-unspent
colour budget. Thus *every* microscopic permutation in the type class
is admissible, without throwing away near-wall trajectories. -/
theorem buffered (k h : Int) (w : List Letter)
    (bottom : budget w≤h) (top : h+budget w≤k) : legal k h w := by
  induction w generalizing h with
  | nil => trivial
  | cons a as ih =>
    have b:=budget_nonneg as
    have l:=a.lo; have r:=a.hi
    simp only [budget] at bottom top
    exact ⟨honest_step k h a (by omega) (by omega),
           ih (h+a.mag) (by omega) (by omega)⟩

theorem perm_data {w v : List Letter} (p : w.Perm v) :
    budget w=budget v ∧ net w=net v := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons a _ ih => simp only [budget,net]; omega
  | swap a b l => simp only [budget,net]; omega
  | trans _ _ x y => omega

theorem append_net (w v : List Letter) : net (w++v)=net w+net v := by
  induction w with
  | nil => simp [net]
  | cons a as ih => simp only [List.cons_append,net]; omega

theorem append_legal (k h : Int) (w v : List Letter) (hw : legal k h w)
    (hv : legal k (h+net w) v) : legal k h (w++v) := by
  induction w generalizing h with
  | nil => simpa [net] using hv
  | cons a as ih =>
    simp only [List.cons_append,legal] at hw ⊢
    refine ⟨hw.1,ih (h+a.mag) hw.2 ?_⟩
    simpa [net,Int.add_assoc] using hv

def blocksOf (base : List Letter) (ws : List (List Letter)) : Prop :=
  ∀ w, w∈ws → w.Perm base

theorem blocks_net (base : List Letter) (ws : List (List Letter))
    (hp : blocksOf base ws) : net ws.flatten = (ws.length:Int)*net base := by
  induction ws with
  | nil => simp [net]
  | cons w ws ih =>
    have h:=(perm_data (hp w (by simp))).2
    have hh:blocksOf base ws := fun z hz => hp z (by simp [hz])
    have t:=ih hh
    simp only [List.flatten_cons,List.length_cons,append_net]
    push_cast; grind

theorem blocks_legal (k h : Int) (base : List Letter) (ws : List (List Letter))
    (hp : blocksOf base ws) (forward : 0≤net base)
    (lo : budget base≤h) (hi : h+(ws.length:Int)*net base+budget base≤k) :
    legal k h ws.flatten := by
  induction ws generalizing h with
  | nil => trivial
  | cons w ws ih =>
    have hdata:=perm_data (hp w (by simp))
    have hh:blocksOf base ws := fun z hz => hp z (by simp [hz])
    have clen : 0≤(ws.length:Int) := by omega
    have z:=Int.mul_nonneg clen forward
    simp only [List.length_cons] at hi
    push_cast at hi
    simp only [List.flatten_cons]
    apply append_legal
    · apply buffered <;> grind
    · apply ih (h+net w) hh <;> grind

def upward (a : Int) (ha : 0<a) : Letter :=
  ⟨a,a,ha,by omega,by omega,by omega⟩

theorem maximal_channel (k h a : Int) (ha : 0<a) (hh : 0≤h) (top : h+a≤k) :
    Fusion k h a (h+a) := by unfold Fusion; omega

/-- Head puncture creates the buffer, the final single puncture finishes
the desired exact charge, including c=k. No extra geometric area is
assigned to that *external* charge c. -/
theorem actual_marked_word (k c : Int) (base : List Letter)
    (ws : List (List Letter)) (hp : blocksOf base ws)
    (positive : 0<budget base) (forward : 0≤net base)
    (room : 2*budget base+(ws.length:Int)*net base≤c) (wall : c≤k) :
    let B := budget base
    let d := c-B-(ws.length:Int)*net base
    ∃ hd : 0<d, legal k 0 (upward B positive :: (ws.flatten++[upward d hd])) ∧
      net (upward B positive :: (ws.flatten++[upward d hd]))=c := by
  dsimp only
  have len0 : 0≤(ws.length:Int) := by omega
  have disp:=Int.mul_nonneg len0 forward
  have hnet:=blocks_net base ws hp
  have dpos : 0<c-budget base-(ws.length:Int)*net base := by omega
  refine ⟨dpos,?_⟩
  constructor
  · simp only [legal,upward,Int.zero_add]
    refine ⟨by simpa only [Int.zero_add] using (maximal_channel k 0 (budget base) positive (by omega) (by omega)),?_⟩
    apply append_legal
    · apply blocks_legal k (budget base) base ws hp forward <;> omega
    · simp only [legal,and_true]
      apply maximal_channel <;> omega
  · simp only [net,upward,append_net,Int.add_zero]
    omega

/-- Injectivity of the block part of the path encoding. The same
ordered list of (colour, magnetic increment) determines each
intermediate charge. Equal-length cuts recover all block choices
even if several punctures carry the same colour. -/
theorem flatten_injective {α : Type} (L : Nat) (ws vs : List (List α))
    (hw : ∀ w, w∈ws → w.length=L) (hv : ∀ w, w∈vs → w.length=L)
    (count : ws.length=vs.length) (same : ws.flatten=vs.flatten) : ws=vs := by
  induction ws generalizing vs with
  | nil => simpa using count.symm
  | cons w xs ih =>
    cases vs with
    | nil => simp at count
    | cons v ys =>
      have wl:=hw w (by simp); have vl:=hv v (by simp)
      simp only [List.flatten_cons] at same
      have h:=List.append_inj same (wl.trans vl.symm)
      have hxs:=ih ys (fun z hz=>hw z (by simp [hz]))
           (fun z hz=>hv z (by simp [hz])) (by simpa using count) h.2
      rw [h.1,hxs]

end LQG.Phenomenology.RotatingPolarizedBlocks
#print axioms LQG.Phenomenology.RotatingPolarizedBlocks.buffered
#print axioms LQG.Phenomenology.RotatingPolarizedBlocks.actual_marked_word
#print axioms LQG.Phenomenology.RotatingPolarizedBlocks.flatten_injective
