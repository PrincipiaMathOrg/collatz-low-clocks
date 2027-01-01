import Collatz.Community.Ledger.S46ProtectedRadius

/-! Exact cost of joining the two protected representatives (n-c5a54a63dc).
Shortcuts and the strict secondary prefix are free. All paths are finite. -/
namespace CollatzConjecture.S46DoorBudget
open Row314CriticalTransfer (Active Distinct Link Same Valid)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open S46ProtectedRadius (Inside)
set_option maxHeartbeats 6000000

structure Prices (T : ℕ → ℕ) (Door : ℕ → Prop) (cap : ℕ → ℕ) : Prop where
  valid : ∀ e, Door e → Valid e
  upper : ∀ e, Door e → T e ≤ cap e
  charge : ∀ e, Active T e → Door e ∧ T e = cap e

inductive Walk (Door : ℕ → Prop) (cap V : ℕ → ℕ) (c B : ℕ) : ℕ → ℕ → Prop where
  | stay (x : ℕ) : Walk Door cap V c B x x
  | hop (x : ℕ) : Walk Door cap V c B x (shortcutStep x)
  | free (e : ℕ) (ok : Valid e) (lt : V e < V c) : Walk Door cap V c B e (9*e-1)
  | pay (e : ℕ) (h : Door e) (le : cap e ≤ B) : Walk Door cap V c B e (9*e-1)
  | rev {x y} : Walk Door cap V c B x y → Walk Door cap V c B y x
  | join {x y z} : Walk Door cap V c B x y → Walk Door cap V c B y z → Walk Door cap V c B x z

variable {T V cap : ℕ → ℕ} {Door : ℕ → Prop} {d b g c B i j r s R : ℕ}

theorem Walk.sound {P : ℕ → Prop} (w : Walk Door cap V c B i j)
    (inv : Row314CriticalTransfer.Inv P) (low : Below V P c)
    (pay : ∀ e, Door e → cap e ≤ B → Q P e) : P i ↔ P j := by
  induction w with
  | stay _ => rfl
  | hop x => exact inv x
  | free e ok lt => exact low e ok.1 ok.2 lt
  | pay e h le => exact pay e h le
  | rev _ ih => exact ih.symm
  | join _ _ a b => exact a.trans b

theorem component (i : ℕ) :
    Row314CriticalTransfer.Inv (Walk Door cap V c B i) ∧ Below V (Walk Door cap V c B i) c ∧
    ∀ e, Door e → cap e ≤ B → Q (Walk Door cap V c B i) e := by
  refine ⟨fun x => ⟨fun p => .join p (.hop x),fun p => .join p (.rev (.hop x))⟩,?_,?_⟩
  · intro e pos unit lt
    have w : Walk Door cap V c B e (9*e-1) := .free e ⟨pos,unit⟩ lt
    exact ⟨fun p => .join p w,fun p => .join p (.rev w)⟩
  intro e h le
  have w : Walk Door cap V c B e (9*e-1) := .pay e h le
  exact ⟨fun p => .join p w,fun p => .join p (.rev w)⟩

/-- A least failure, if any, is active and is therefore charged at cap. -/
theorem paid_prefix (rates : Prices T Door cap) {P : ℕ → Prop} (inv : Row314CriticalTransfer.Inv P)
    (pay : ∀ e, Door e → cap e ≤ B → Q P e) (room : T g ≤ B) :
    Below T P g := by
  classical
  intro x xp xu lt
  by_contra fail
  let bad := fun k : ℕ => ∃ e, Valid e ∧ T e = k ∧ ¬Q P e
  have ex : ∃ k, bad k := ⟨T x,x,⟨xp,xu⟩,rfl,fail⟩
  obtain ⟨e,ok,eq,no⟩ := Nat.find_spec ex
  have low : Below T P e := by
    intro y yp yu hy
    by_contra n
    exact (hy.trans_eq eq).not_ge
      (Nat.find_min' ex (show bad (T y) from ⟨y,⟨yp,yu⟩,rfl,n⟩))
  obtain ⟨door,cost⟩ := rates.charge e ⟨ok,P,inv,low,no⟩
  have le := Nat.find_min' ex (show bad (T x) from ⟨x,⟨xp,xu⟩,rfl,fail⟩)
  apply no (pay e door ?_)
  rw [← cost,eq]
  exact le.trans (lt.le.trans room)

theorem exact_budget (rates : Prices T Door cap) (L : Link T g V c)
    (test : ∀ P, Row314CriticalTransfer.Inv P → Below T P g → Below V P c → (Q P g ↔ (P i ↔ P j))) :
    Walk Door cap V c B i j ↔ T g ≤ B := by
  constructor
  · intro w
    by_contra! small
    obtain ⟨P,inv,one,two,fail⟩ := L.separated
    apply fail ((test P inv one two).mpr (w.sound inv two ?_))
    intro e h le
    have ok := rates.valid e h
    exact one e ok.1 ok.2 (((rates.upper e h).trans le).trans_lt small)
  intro room
  obtain ⟨inv,two,pay⟩ := component (Door:=Door) (cap:=cap) (V:=V) (c:=c) (B:=B) i
  have one := paid_prefix rates inv pay room
  obtain ⟨door,cost⟩ := rates.charge g L.active
  have paid := pay g door (cost.ge.trans room)
  exact ((test _ inv one two).mp paid).mp (.stay i)

/-- Choose representatives once, before the secondary descent. The same
descended pair works simultaneously for every natural budget. -/
theorem protected_budget (rates : Prices T Door cap) (L : Link T d V b)
    (dt : Distinct T) (dv : Distinct V)
    (hr : Inside T d R r) (hs : Inside T d R s)
    (sep : ∃ P, Row314CriticalTransfer.Inv P ∧ Below T P d ∧ ¬(P r ↔ P s))
    (same : Same T d V b r s) :
    ∃ i j g c, (0 < i ∧ i < R) ∧ (0 < j ∧ j < R) ∧ Link T g V c ∧
      T d < T g ∧ V c < V b ∧ ∀ B, Walk Door cap V c B i j ↔ T g ≤ B := by
  obtain ⟨i,ip,il,ri⟩ := hr
  obtain ⟨j,jp,jl,sj⟩ := hs
  obtain ⟨g,c,hg,gt,lt,test⟩ := L.secondary_descent dt dv sep same
  refine ⟨i,j,g,c,⟨ip,il⟩,⟨jp,jl⟩,hg,gt,lt,?_⟩
  intro B
  apply exact_budget rates hg
  intro P inv one two
  have low : Below T P d := fun x xp xu hx => one x xp xu (hx.trans gt)
  have pay := one d L.first.1 L.first.2 gt
  rw [test P inv one two,ri P inv low pay,sj P inv low pay]

#print axioms exact_budget
#print axioms protected_budget
end CollatzConjecture.S46DoorBudget
