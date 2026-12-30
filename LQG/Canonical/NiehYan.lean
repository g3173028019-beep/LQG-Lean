import LQG.Canonical.LorentzCurrent

/-! The Nieh–Yan identity in a general Lorentzian Riemann-Cartan chart.
Source: H. T. Nieh and M. L. Yan, J. Math. Phys. 23 (1982), 373–374,
doi:10.1063/1.525379. All derivatives below are actual chart derivatives. -/
namespace LQG.Canonical.Cartan4
noncomputable section

def dCurrent (W : Conn) (e : EField) (x : V) (a b c d : Idx) :=
  deriv (fun t=>current W e b c d (line x a t)) 0 -
  deriv (fun t=>current W e a c d (line x b t)) 0 +
  deriv (fun t=>current W e a b d (line x c t)) 0 -
  deriv (fun t=>current W e a b c (line x d t)) 0

/-- Two copies of each of the three complementary two-form pairings, since
the degree of the torsion two-form is even. -/
def torsionSquare (W : Conn) (e : EField) (x : V) (a b c d : Idx) :=
  2*(eta (tor W e a b x) (tor W e c d x)
     -eta (tor W e a c x) (tor W e b d x)
     +eta (tor W e a d x) (tor W e b c x))

def rWedge (W : Conn) (e : EField) (x : V) (a b c : Idx) : V :=
  curv W a b x (e c x)-curv W a c x (e b x)+curv W b c x (e a x)

def holst4 (W : Conn) (e : EField) (x : V) (a b c d : Idx) :=
  eta (e a x) (rWedge W e x b c d)-eta (e b x) (rWedge W e x a c d)+
  eta (e c x) (rWedge W e x a b d)-eta (e d x) (rWedge W e x a b c)

theorem bianchi_alt (W : Conn) (e : EField) (x : V)
    (hw : ∀ i,DifferentiableAt ℝ (W i) x) (he : ∀ i,ContDiff ℝ 2 (e i)) (a b c : Idx) :
    rWedge W e x a b c =
      nab W a (tor W e b c) x-nab W b (tor W e a c) x+nab W c (tor W e a b) x := by
  have h:=first_bianchi W e x a b c hw he
  have sk : tor W e c a=(fun y=>-tor W e a c y) := funext (fun y=>tor_skew W e a c y)
  have negN (f : V→V) : nab W b (fun y=>-f y) x= -nab W b f x := by
    simp only [nab,pD,fderiv_fun_neg,map_neg]; change -(pD b f x) + -(W b x (f x)) = -(pD b f x+W b x (f x)); abel
  have rc : curv W c a x (e b x)= -curv W a c x (e b x) := by
    change pD c (W a) x (e b x)-pD a (W c) x (e b x)+W c x (W a x (e b x))-
      W a x (W c x (e b x)) = -(pD a (W c) x (e b x)-pD c (W a) x (e b x)+
      W a x (W c x (e b x))-W c x (W a x (e b x))); abel
  rw [sk,negN,rc] at h
  unfold rWedge
  trans curv W a b x (e c x)+curv W b c x (e a x)+ -curv W a c x (e b x)
  · abel
  · rw [←h]; abel

/-- Pointwise off shell, including torsion: d(eᴵ∧T_I)=Tᴵ∧T_I−eᴵ∧R_IJ∧eᴶ. -/
theorem nieh_yan (W : Conn) (e : EField) (x : V) (hh : MetricConnectionAt W x)
    (hw : ∀ i,DifferentiableAt ℝ (W i) x) (he : ∀ i,ContDiff ℝ 2 (e i)) (a b c d : Idx) :
    dCurrent W e x a b c d=torsionSquare W e x a b c d-holst4 W e x a b c d := by
  have z:=current_jet W e x hh hw he
  simp only [dCurrent,(z _ _ _ _).deriv,pairRate,holst4,bianchi_alt W e x hw he,eta_sub_r,eta_add_r]
  have h (i j k l : Idx) :
      eta (nab W i (e j) x) (tor W e k l x)-eta (nab W j (e i) x) (tor W e k l x)
        = eta (tor W e i j x) (tor W e k l x) := (eta_sub_l _ _ _).symm
  unfold torsionSquare
  linarith only [h a b c d,h a c b d,h a d b c,h b c a d,h b d a c,h c d a b,
    eta_symm (tor W e a b x) (tor W e c d x),eta_symm (tor W e a c x) (tor W e b d x),
    eta_symm (tor W e a d x) (tor W e b c x)]

theorem holst4_zero_of_no_torsion (W : Conn) (e : EField) (x : V)
    (hw : ∀ i,DifferentiableAt ℝ (W i) x) (he : ∀ i,ContDiff ℝ 2 (e i))
    (hT : ∀ a b,tor W e a b=0) (a b c d : Idx) : holst4 W e x a b c d=0 := by
  have rz (i j k : Idx) : rWedge W e x i j k=0 := by
    rw [bianchi_alt W e x hw he,hT,hT,hT]
    simp [nab,pD]
  simp [holst4,rz,eta]

#print axioms nieh_yan
#print axioms holst4_zero_of_no_torsion
end
end LQG.Canonical.Cartan4
