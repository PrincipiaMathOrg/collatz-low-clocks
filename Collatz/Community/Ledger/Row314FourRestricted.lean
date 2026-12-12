import Collatz.Community.Ledger.Row314FourIntervalCore

namespace CollatzConjecture.Row314FourRestricted
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314SparseForward (Four Pivot value_at)
open Row314CriticalTransfer (Inv)
open Row314FourIntervalCore (Gate Tree run route clock_label sub sub_value money tower)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 50000
set_option maxHeartbeats 25000000

/-- Pointwise test for a class of allowed Four indices. -/
structure Menu where
  accepts : ℕ → Prop
  check : Form → Bool
  valid : ∀ f, check f=true → ∀ t, accepts (value f t)

def Clean (R : Menu) : Tree → Bool
  | .leaf _ _ _ gs => gs.all (fun g => R.check g.atIndex)
  | .fork l r => Clean R l && Clean R r
  | .thirds l c r => Clean R l && Clean R c && Clean R r

def Credit (R : Menu) (P : ℕ → Prop) (amount : ℕ) : Prop :=
  ∀ v, 0<v → v≤amount → R.accepts v → Four P v

variable {R : Menu} {P : ℕ → Prop} {cash x y : Form} {t : ℕ}

private theorem labels (inv : Inv P) (haveF : Credit R P (value cash t)) {g : Gate}
    (ok : g.fits cash) (test : R.check g.atIndex=true) :
    P (value g.enter t) ↔ P (value g.exit t) := by
  obtain ⟨pos,dv,b,s⟩ := ok
  have gp : 0<value g.atIndex t := by unfold value; omega
  have le : value g.atIndex t≤value cash t := Nat.add_le_add b (Nat.mul_le_mul_right t s)
  obtain ⟨low,high⟩ := value_at inv gp
  have pair := low.symm.trans ((haveF _ gp le (R.valid _ test t)).trans high)
  have l := clock_label inv (upper g.atIndex) g.clock t (dvd_mul_of_dvd_right dv 9)
  have r := clock_label inv (tower g.atIndex) g.clock t (dvd_mul_of_dvd_right dv 729)
  rw [upper_value g.atIndex t pos] at l
  have tv : value (tower g.atIndex) t=729*value g.atIndex t-1 := by
    unfold value tower
    dsimp only
    rw [Nat.mul_add 729,← Nat.mul_assoc 729]
    omega
  rw [tv] at r
  have both := l.symm.trans (pair.trans r)
  unfold Gate.enter Gate.exit
  cases g.reverse
  · exact both
  · exact both.symm

private theorem run_sound (inv : Inv P) (haveF : Credit R P (value cash t)) {gs}
    (ok : run cash y x gs=true) (clean : gs.all (fun g => R.check g.atIndex)=true) :
    P (value x t) ↔ P (value y t) := by
  induction gs generalizing x with
  | nil =>
    have eq : x=y := of_decide_eq_true ok
    rw [eq]
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨fit,rfl⟩ := of_decide_eq_true head
    rw [List.all_cons] at clean
    obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp clean
    exact (labels inv haveF fit yes).trans (ih tail rest)

theorem route_sound (inv : Inv P) (haveF : Credit R P (value cash t)) {i j gs}
    (ok : route cash x y i j gs=true) (clean : gs.all (fun g => R.check g.atIndex)=true) :
    P (value x t) ↔ P (value y t) := by
  obtain ⟨dvd,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b⟩ := of_decide_eq_true dvd
  exact (clock_label inv x i t a).trans
    ((run_sound inv haveF ok clean).trans (clock_label inv y j t b).symm)

def Descent (R : Menu) (P : ℕ → Prop) (C n : ℕ) : Prop :=
  Credit R P (C*n) → ∃ z, 0<z ∧ z<n ∧ (P n ↔ P z)

theorem descend (inv : Inv P) {C : ℕ} {tr : Tree}
    (ok : tr.check C x=true) (clean : Clean R tr=true) (u : ℕ) :
    Descent R P C (value x u) := by
  induction tr generalizing x u with
  | leaf i y j gs =>
    obtain ⟨small,legal⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pos,lt,le⟩ := of_decide_eq_true small
    intro credit
    have moneyOK : Credit R P (value (money C x) u) := by
      rw [show value (money C x) u=C*value x u by unfold money value; dsimp only; ring]
      exact credit
    exact ⟨value y u,by unfold value; omega,
      Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right u le),route_sound inv moneyOK legal clean⟩
  | fork l r ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨cl,cr⟩ := Bool.and_eq_true_iff.mp clean
    have left := ih a cl (u/2)
    have right := jh b cr (u/2)
    rw [sub_value] at left right
    rcases (show u=0+2*(u/2) ∨ u=1+2*(u/2) by omega) with e|e
    · rw [e]; exact left
    · rw [e]; exact right
  | thirds z o t ih jh kh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨cl,cr⟩ := Bool.and_eq_true_iff.mp clean
    obtain ⟨cz,co⟩ := Bool.and_eq_true_iff.mp cl
    have z0 := ih a cz (u/3)
    have z1 := jh c co (u/3)
    have z2 := kh b cr (u/3)
    rw [sub_value] at z0 z1 z2
    rcases (show u=0+3*(u/3) ∨ u=1+3*(u/3) ∨ u=2+3*(u/3) by omega) with e|e|e
    · rw [e]; exact z0
    · rw [e]; exact z1
    · rw [e]; exact z2

/-- Every least nontrivial component belongs to one of these five rows. -/
theorem position (inv : Inv P) {m : ℕ} (gt : 1 < m)
    (mem : P m) (least : ∀ z, 0<z → P z → m≤z) :
    m%4=3 ∧ m%3≠2 ∧ m%9≠4 := by
  have shortcut {x} (hit : P x) : P (shortcutStep x) := (inv x).mp hit
  have even (n : ℕ) (e : n%2=0) : shortcutStep n=n/2 := by
    rw [shortcutStep,if_pos (Nat.even_iff.mpr e)]
  have odd (n : ℕ) (e : n%2=1) : shortcutStep n=(3*n+1)/2 := by
    rw [shortcutStep,if_neg (fun h => by have := Nat.even_iff.mp h; omega)]
  have om : m%2=1 := by
    by_contra e
    have p := shortcut mem
    rw [even m (by omega)] at p
    have := least _ (by omega) p
    omega
  have step := shortcut mem
  rw [odd _ om] at step
  have four : m%4=3 := by
    by_contra e
    have p := shortcut step
    rw [even _ (by omega)] at p
    have := least _ (by omega) p
    omega
  have back (n : ℕ) (e : n%3=2) (h : P n) :
      P ((2*n-1)/3) := by
    apply (inv _).mpr
    rw [odd _ (by omega),show (3*((2*n-1)/3)+1)/2=n by omega]
    exact h
  refine ⟨four,?_,?_⟩
  · intro e
    have p := back m e mem
    have := least _ (by omega) p
    omega
  intro e
  have twice : P (2*m) := by
    apply (inv _).mpr
    rw [even _ (by omega),show 2*m/2=m by omega]
    exact mem
  have p := back _ (by omega) twice
  have q := back _ (by omega) p
  have := least _ (by omega) q
  omega

def Covers (R : Menu) (C : ℕ) : Prop :=
  ∀ P : ℕ → Prop, Inv P → ∀ m, m%4=3 → m%3≠2 → m%9≠4 → Descent R P C m

variable {C : ℕ}

theorem failure (covers : Covers R C) (inv : Inv P) {m : ℕ} (gt : 1 < m) (mem : P m)
    (least : ∀ z, 0<z → P z → m≤z) :
    ∃ v, 0<v ∧ v≤C*m ∧ R.accepts v ∧ ¬Four P v := by
  obtain ⟨f,t,n⟩ := position inv gt mem least
  by_contra no
  obtain ⟨z,zp,lt,pair⟩ := covers P inv m f t n (by
    intro v vp le acc
    by_contra diff
    exact no ⟨v,vp,le,acc,diff⟩)
  exact (not_le_of_gt lt) (least z zp (pair.mp mem))

theorem interval (covers : Covers R C) (inv : Inv P) {x : ℕ} (pos : 0<x)
    (credit : Credit R P (C*x)) : P x ↔ P 1 := by
  classical
  by_contra no
  let D : ℕ → Prop := fun z => ¬(P z ↔ P 1)
  have di : Inv D := by
    intro z
    unfold D
    rw [inv z]
  have existsD : ∃ z, 0<z ∧ D z := ⟨x,pos,no⟩
  let m := Nat.find existsD
  obtain ⟨mp,dm⟩ : 0 < m ∧ D m := Nat.find_spec existsD
  have mx : m≤x := Nat.find_min' existsD ⟨pos,no⟩
  have gt : 1 < m := by
    have ne : m≠1 := fun e => dm (by rw [e])
    omega
  obtain ⟨v,vp,le,acc,bad⟩ :=
    failure covers di gt dm (fun z zp dz => Nat.find_min' existsD ⟨zp,dz⟩)
  have ok := credit v vp (le.trans (Nat.mul_le_mul_left C mx)) acc
  apply bad
  unfold Four D
  unfold Four at ok
  rw [ok]

/-- At this price every non-selected Four comparison is already paid. -/
noncomputable def price (R : Menu) (C u : ℕ) : ℕ := by
  classical
  exact if R.accepts u then u else C*(64*u)

def Below (R : Menu) (C : ℕ) (P : ℕ → Prop) (u : ℕ) : Prop :=
  ∀ v, 0<v → price R C v < price R C u → Four P v

theorem outside (covers : Covers R C) (cp : 0<C) (inv : Inv P) {u} (up : 0<u)
    (off : ¬R.accepts u) (low : Below R C P u) : Four P u := by
  have label (x : ℕ) (xp : 0<x) (small : x<64*u) : P x ↔ P 1 := by
    apply interval covers inv xp
    intro v vp le acc
    apply low v vp
    rw [price,if_pos acc,price,if_neg off]
    exact le.trans_lt (Nat.mul_lt_mul_of_pos_left small cp)
  exact (label (4*u-1) (by omega) (by omega)).trans
    (label (64*u-1) (by omega) (by omega)).symm

theorem constant (covers : Covers R C) (inv : Inv P)
    (all : ∀ v, 0<v → R.accepts v → Four P v) (x : ℕ) (xp : 0<x) : P x ↔ P 1 :=
  interval covers inv xp (fun v vp _ acc => all v vp acc)

#print axioms descend
#print axioms failure
#print axioms interval
#print axioms outside
#print axioms constant
end CollatzConjecture.Row314FourRestricted
