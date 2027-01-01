import Collatz.Community.Ledger.Row314D7Kernel
import Collatz.Community.Ledger.Row314D7Extended
import Collatz.Community.Ledger.Row314D7Cascade
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation


/-!
# A least certified cost for the Community ledger

The absolute budget and the distinction between odd original prices and
even certified prices follow the ledger's Row314CertifiedBudgetRank and
Row314FundedBasin. Their full import closure contains a second copy of
Row314BatchSiblingCircuits. We use a single minimization over *cost codes*
and prove the replay and connectivity lemmas here without that import.
The zero index is never used as a helper. Costs compare with the original
buyer, even when an intermediate comparison is more expensive.
-/
namespace CollatzConjecture.Row314D7Cost

open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open Row314SmallerTransfers (Meets)
open private meet_labels from Collatz.Community.Ledger.Row314SmallerTransfers

def Supports (W : ℕ → ℕ) (x k : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    (∀ c, 0<c → c%9=1 → W c < k → Q P c) → Q P x

def Edge (W : ℕ → ℕ) (k x y : ℕ) : Prop :=
  y=shortcutStep x ∨ (0<x ∧ x%9=1 ∧ W x<k ∧ y=9*x-1)

def Path (W : ℕ → ℕ) (k : ℕ) := Relation.EqvGen (Edge W k)

private theorem extend {W : ℕ → ℕ} {k b x y : ℕ} (edge : Edge W k x y) :
    Path W k b x ↔ Path W k b y := by
  have link := Relation.EqvGen.rel _ _ edge
  exact ⟨fun p => .trans _ _ _ p link, fun p => .trans _ _ _ p (.symm _ _ link)⟩

theorem labels {W : ℕ → ℕ} {k x y : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (paid : ∀ c, 0<c → c%9=1 → W c<k → Q P c)
    (path : Path W k x y) : P x ↔ P y := by
  induction path with
  | rel a b edge =>
    rcases edge with rfl | ⟨pos,one,small,rfl⟩
    · exact inv a
    · exact paid a pos one small
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem supports_iff_path (W : ℕ → ℕ) (x k : ℕ) :
    Supports W x k ↔ Path W k x (9*x-1) := by
  constructor
  · intro cert
    have inv : ∀ n, Path W k x n ↔ Path W k x (shortcutStep n) :=
      fun _ => extend (.inl rfl)
    have paid : ∀ c, 0<c → c%9=1 → W c<k → Q (Path W k x) c :=
      fun _ pos one lt => extend (.inr ⟨pos,one,lt,rfl⟩)
    exact (cert _ inv paid).mp (.refl x)
  exact fun path _ inv paid => labels inv paid path

theorem of_meets {W : ℕ → ℕ} {k x : ℕ} (meet : Meets x (9*x-1)) :
    Path W k x (9*x-1) :=
  (supports_iff_path _ _ _).mp (fun _ inv _ => meet_labels inv meet)

/-- Original odd costs are always available. An even cost 2k is admitted
only if the helper has a certificate using costs strictly below k. -/
def Offer (W : ℕ → ℕ) (M : ℕ → Prop) (x r : ℕ) : Prop :=
  r = 2 * W x + 1 ∨ ∃ k, r = 2*k ∧ M x ∧ Supports W x k

private theorem baseline (W : ℕ → ℕ) (M : ℕ → Prop) (x : ℕ) :
    ∃ r, Offer W M x r := ⟨_,Or.inl rfl⟩

noncomputable def weight (W : ℕ → ℕ) (M : ℕ → Prop) (x : ℕ) : ℕ := by
  classical exact Nat.find (baseline W M x)

private theorem chosen (W : ℕ → ℕ) (M : ℕ → Prop) (x : ℕ) :
    Offer W M x (weight W M x) := by
  classical exact Nat.find_spec (baseline W M x)

theorem least {W : ℕ → ℕ} {M : ℕ → Prop} {x r : ℕ} (offer : Offer W M x r) :
    weight W M x ≤ r := by
  classical exact Nat.find_min' (baseline W M x) offer

theorem ceiling (W : ℕ → ℕ) (M : ℕ → Prop) (x : ℕ) :
    weight W M x ≤ 2*W x+1 := least (.inl rfl)

theorem at_protected {W : ℕ → ℕ} {M : ℕ → Prop} {b : ℕ} (outside : ¬M b) :
    weight W M b = 2*W b+1 := by
  rcases chosen W M b with old | ⟨_,_,inc,_⟩
  · exact old
  · exact (outside inc).elim

theorem purchase_iff {W : ℕ → ℕ} {M : ℕ → Prop} {b c : ℕ}
    (caller : ¬M b) (helper : M c) (denied : ¬W c<W b) :
    weight W M c<weight W M b ↔ Supports W c (W b) := by
  rw [at_protected caller]
  constructor
  · intro cheap
    rcases chosen W M c with old | ⟨k,eq,_,cert⟩
    · omega
    · exact fun P inv paid => cert P inv (fun n pos one lower => paid n pos one (by omega))
  intro cert
  exact Nat.lt_succ_of_le (least (.inr ⟨W b,rfl,helper,cert⟩))

theorem step_iff {W : ℕ → ℕ} {M : ℕ → Prop} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (b : ℕ) :
    (Below W P b → Q P b) ↔ (Below (weight W M) P b → Q P b) := by
  constructor
  · intro old next
    have smaller : ∀ k, 2*k ≤ weight W M b →
        ∀ c, 0<c → c%9=1 → W c<k → Q P c := by
      intro k bound c pos one cheap
      have cap := ceiling W M c
      exact next c pos one (by omega)
    rcases chosen W M b with eq | ⟨k,eq,_,cert⟩
    · exact old (smaller (W b) (by omega))
    · exact cert P inv (smaller k eq.ge)
  intro next old
  apply next
  intro c pos one cheap
  have cap := ceiling W M b
  rcases chosen W M c with eq | ⟨k,eq,_,cert⟩
  · exact old c pos one (by omega)
  · exact cert P inv (fun n np nr limit => old n np nr (by omega))

#print axioms step_iff
#print axioms purchase_iff
#print axioms supports_iff_path
end CollatzConjecture.Row314D7Cost

/-!
# Nested comparisons as direct purchases on one certified budget rank

Protect both callback classes. Everywhere else use the
certified-budget construction, starting at the greatest admissible
Interior discount. At a protected caller the rank accepts each strictly
cheaper helper and every other unprotected helper with a path funded by
the original caller. Thus the nested row 7 examples become literal two-edge
purchases without assigning a different tariff to different derivations.
-/
namespace CollatzConjecture.Row314D7Unified

open Row314D7Kernel (Safe Splus)
open Row314ShieldFloor (Kept')
open Row314TariffBottom (Tight Sparse Purchases Goal parent)
open Row314D7Cost (Supports)
open Row314CommonRank (Paid)
open Original54CrossedRank (Swapped)
open Row314D7Book (Budget book_bounds)
open Row314D7Extended (Inline Extra)
open TwoHelperBook (B D E)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 4096

noncomputable abbrev V (L : ℕ) := Row314D7Kernel.weight L
def Mutable (x : ℕ) : Prop := ∀ h, x = parent h → ¬Tight Splus Kept' h
noncomputable abbrev U (L : ℕ) := Row314D7Cost.weight (V L) Mutable

theorem protected_caller {h : ℕ} (tight : Tight Splus Kept' h) : ¬Mutable (parent h) :=
  fun bad => bad h rfl tight

theorem carry_order {L h : ℕ} (tight : Tight Splus Kept' h) (c : ℕ)
    (old : V L c < V L (parent h)) : U L c < U L (parent h) := by
  have cap : U L c ≤ 2 * V L c + 1 := Row314D7Cost.ceiling _ _ _
  have eq : U L (parent h) = 2 * V L (parent h) + 1 :=
    Row314D7Cost.at_protected (protected_caller tight)
  omega

theorem helper_iff {L h c : ℕ} (tight : Tight Splus Kept' h) :
    U L c < U L (parent h) ↔ V L c < V L (parent h) ∨
      Mutable c ∧ Row314D7Cost.Path (V L) (V L (parent h)) c (9*c-1) := by
  rw [← Row314D7Cost.supports_iff_path]
  by_cases old : V L c < V L (parent h)
  · exact iff_of_true (carry_order tight c old) (Or.inl old)
  by_cases ok : Mutable c
  · have exactCost : U L c < U L (parent h) ↔ Supports (V L) c (V L (parent h)) :=
      Row314D7Cost.purchase_iff (protected_caller tight) ok old
    exact ⟨fun lt => Or.inr ⟨ok,exactCost.mp lt⟩,
      fun pair => exactCost.mpr (pair.resolve_left old).2⟩
  have eqc : U L c = 2 * V L c + 1 := Row314D7Cost.at_protected ok
  have eqh : U L (parent h) = 2 * V L (parent h) + 1 :=
    Row314D7Cost.at_protected (protected_caller tight)
  exact ⟨fun lt => by omega,fun pair => (ok (pair.resolve_left old).1).elim⟩

theorem replay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L h : ℕ) :
    Goal (V L) P h ↔ Goal (U L) P h :=
  Row314D7Cost.step_iff inv (parent h)

theorem derived_order {L h c : ℕ} (tight : Tight Splus Kept' h)
    (sp : h%32768 ≠ 20871) (rich : Budget h) (one : c%576=82) (small : c < parent h)
    (receipt : Row314D7Cascade.Derived Safe c) : U L c < U L (parent h) := by
  have budget : Row314FootRank.low * parent h ≤ V L (parent h) :=
    Row314D7KernelBook.caller_budget Row314D7Kernel.safe_admissible.phase tight sp L rich
  apply (helper_iff tight).mpr
  by_cases on : Splus c
  · have price : V L c = Row314FootRank.low * c :=
      Row314ShieldFloorDiscount.one_weight L one on
    exact Or.inl (price.trans_lt
      ((Nat.mul_lt_mul_of_pos_left small (by decide : 0 < Row314FootRank.low)).trans_le budget))
  refine Or.inr ⟨?_,(Row314D7Cost.supports_iff_path _ _ _).mp ?_⟩
  · intro k eq eligible
    rw [eq] at one on
    rcases eligible with ⟨_,inShield⟩|⟨odd,_⟩
    · exact on inShield
    · unfold parent at one
      omega
  intro P inv below
  exact Row314D7Cascade.derived_below Row314D7Kernel.safe_admissible.phase inv L
    budget below receipt small

def Bought (L h : ℕ) : Prop :=
  ∃ v t, parent h = B v t ∧ max (U L (D v t)) (U L (E v t)) < U L (parent h)

theorem cascade_bought {h : ℕ} (tight : Tight Splus Kept' h)
    (sp : h%32768 ≠ 20871) (L : ℕ) (hit : Row314D7Cascade.Cut Safe h) : Bought L h := by
  obtain ⟨rich,v,t,eq,d,e⟩ := hit
  obtain ⟨⟨oneD,sd,_⟩,⟨oneE,se,_⟩⟩ := book_bounds v t
  rw [← eq] at sd se
  exact ⟨v,t,eq,max_lt_iff.mpr ⟨derived_order tight sp rich oneD sd d,
    derived_order tight sp rich oneE se e⟩⟩

theorem buy {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (bought : Bought L h) : Goal (U L) P h := by
  obtain ⟨v,t,eq,cost⟩ := bought
  obtain ⟨⟨d,_,_⟩,⟨e,_,_⟩⟩ := book_bounds v t
  unfold Goal
  rw [eq] at cost ⊢
  exact TwoHelperPath.buy inv (TwoHelperBook.contacts v t)
    (by omega) (by omega) (by omega) (by omega) cost

theorem safe_purchases {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Purchases (V L) Splus Kept' (Inline L) P :=
  Row314D7Kernel.lift_purchases inv (Row314D7Extended.inline_purchases (L:=L) inv)

/-- Every constructor, including named cuts and both non-tight branches,
transfers by the certified pointwise equivalence, even if its buyer was repriced. -/
theorem purchases {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Purchases (U L) Splus Kept' (fun h => Extra L (U L) h ∨ Bought L h) P := by
  have prev := safe_purchases (L:=L) inv
  have carried : Purchases (U L) Splus Kept' (Inline L) P :=
    ⟨fun h s live => (replay inv L h).mp (prev.six h s live),
     fun h e out live => (replay inv L h).mp (prev.one h e out live),
     fun h f sp out live => (replay inv L h).mp (prev.five h f sp out live),
     fun h tight legacy live => (replay inv L h).mp (prev.legacy h tight legacy live),
     fun h extra live => (replay inv L h).mp (prev.extra h extra live)⟩
  have all := Row314D7Extended.with_crossed inv carried
  exact ⟨all.six, all.one, all.five, all.legacy,
    fun h hit live => hit.elim (fun old => all.extra h old live) (buy inv)⟩

def Remaining (L h : ℕ) : Prop :=
  Row314D7Floor.Residual L (U L) Splus h ∧ ¬Row314D7InteriorSibling.Cut h ∧ ¬Bought L h

theorem sparse_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Sparse (V L) Splus Kept' (Inline L) P ↔
      Sparse (U L) Splus Kept' (fun h => Extra L (U L) h ∨ Bought L h) P := by
  constructor
  · intro pay h tight sp six unpaid out
    apply (replay inv L h).mp
    exact pay h tight sp six
      (fun hit => unpaid (Row314GradedTransport.paid_of_order (carry_order tight) hit))
      (fun hit => out (Or.inl (Or.inl hit)))
  intro pay h tight sp six _ outside
  apply (replay inv L h).mpr
  by_cases paid : Paid (U L) h
  · exact Row314CommonRank.pay inv paid
  by_cases crossed : Swapped (U L) (parent h)
  · exact Original54CrossedRank.buy inv crossed
  by_cases bought : Bought L h
  · exact buy inv bought
  exact pay h tight sp six paid (fun hit => hit.elim
    (fun prior => prior.elim outside crossed) bought)

theorem open_steps_iff_sparse {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Sparse (U L) Splus Kept' (fun h => Extra L (U L) h ∨ Bought L h) ReachesOne :=
  (Row314TariffBottom.open_steps_iff_sparse big Row314D7Kernel.protected_tariff
    (safe_purchases (L:=L) invariant)).trans (sparse_iff invariant L)

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ h, Remaining L h → Goal (U L) ReachesOne h := by
  apply (open_steps_iff_sparse big).trans
  rw [Row314D7Extended.sparse_iff_residual]
  exact ⟨fun pay h hit => pay h hit.1 hit.2.1 hit.2.2,
    fun pay h old sibling book => pay h ⟨old,sibling,book⟩⟩

/-- Even before any explicit examples, the exact remaining guard implies
the guard for every admissible Interior discount. -/
theorem residual_subset {A : ℕ → Prop} (ok : Row314D7Kernel.Admissible A)
    {L h : ℕ} (rest : Remaining L h) :
    Row314D7Floor.Residual L (Row314ShieldFloorDiscount.weight A L)
      (Row314ShieldFloorDiscount.ShieldPlus A) h := by
  obtain ⟨⟨tight,sp,six,unpaid,out,uncrossed⟩,_,_⟩ := rest
  apply Row314D7Kernel.residual_subset ok
  refine ⟨tight,sp,six,fun hit => unpaid
    (Row314GradedTransport.paid_of_order (carry_order tight) hit),out,?_⟩
  rintro ⟨c,i,j,k,l,pos,row,lt,a,b⟩
  exact uncrossed ⟨c,i,j,k,l,pos,row,carry_order tight c lt,a,b⟩

theorem old_subset {L h : ℕ} (rest : Remaining L h) :
    Row314D7Floor.OldResidual L h :=
  Row314D7Floor.residual_subset (residual_subset Row314D7Kernel.d7_admissible rest)

theorem no_cascade {L h : ℕ} (rest : Remaining L h) : ¬Row314D7Cascade.Cut Safe h :=
  fun hit => rest.2.2 (cascade_bought rest.1.1 rest.1.2.1 L hit)

theorem no_prior_book {L h : ℕ} (rest : Remaining L h) : ¬Row314D7Book.Cut h :=
  fun hit => no_cascade rest (Row314D7Cascade.book_cut_subset_of
    (fun _ inc => Row314D7Kernel.added_subset_safe inc) hit)

#print axioms helper_iff
#print axioms cascade_bought
#print axioms purchases
#print axioms open_steps_iff_remaining
#print axioms residual_subset
#print axioms old_subset
#print axioms no_prior_book

/-- At a buyer with the low-fee budget, every smaller own-one comparison
is a direct strict purchase exactly when it has a funded path before
certified repricing. Intermediate prices may exceed the buyer's price. -/
theorem one_order_iff {L h c : ℕ} (tight : Tight Splus Kept' h)
    (sp : h%32768 ≠ 20871) (rich : Budget h) (one : c%576=82) (small : c < parent h) :
    U L c < U L (parent h) ↔
      Row314D7Cost.Path (V L) (V L (parent h)) c (9*c-1) := by
  constructor
  · intro lt
    rcases (helper_iff tight).mp lt with old | ⟨_,path⟩
    · apply (Row314D7Cost.supports_iff_path _ _ _).mp
      intro P _ below
      exact below c (by omega) (by omega) old
    · exact path
  intro path
  by_cases on : Splus c
  · exact derived_order tight sp rich one small (.leaf one on)
  apply (helper_iff tight).mpr
  refine Or.inr ⟨?_,path⟩
  intro k eq eligible
  rw [eq] at one on
  rcases eligible with ⟨_,held⟩|⟨odd,_⟩
  · exact on held
  · unfold parent at one
    omega

#print axioms one_order_iff
end CollatzConjecture.Row314D7Unified
