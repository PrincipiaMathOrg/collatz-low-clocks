import Collatz.Community.Ledger.Row314BuyerTransfers
import Collatz.Community.Ledger.Row314JoinedBook
import Collatz.Community.Ledger.Row314Cell28ThreeGates
import Collatz.Community.Ledger.Row314H2PortBank

namespace CollatzConjecture.Row314OrientedTransfers

open ThreeLowPairRank (Q)
open Row314TariffBottom (parent Goal)
open Row314BuyerFootprints (weight Allowed Kept)
open Row314TwoFamilyIndependentFootprints (Shield)
open TwoHelperBook (B D E)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 2048

/-- Each finite derivation spends only the budget of its original caller. -/
inductive Available (L b : ℕ) : ℕ → Prop
  | smaller {y} : 0<y → y%9=1 → weight L y < weight L b → Available L b y
  | bank {y} : Row314H2PortBank.Bank y → Row314FootRank.low*y ≤ weight L b → Available L b y
  | link {x y} : Row314H2PortBank.Link x y → Available L b y → Available L b x
  | bookB (i : Fin 46) (t) : Available L b (D i t) → Available L b (E i t) → Available L b (B i t)
  | bookD (i : Fin 46) (t) : Available L b (B i t) → Available L b (E i t) → Available L b (D i t)
  | bookE (i : Fin 46) (t) : Available L b (B i t) → Available L b (D i t) → Available L b (E i t)
  | toLeft (i : Fin 18) (t) : Available L b (Row314JoinedBook.right i t) → Available L b (Row314JoinedBook.left i t)
  | toRight (i : Fin 18) (t) : Available L b (Row314JoinedBook.left i t) → Available L b (Row314JoinedBook.right i t)

theorem sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L b y : ℕ}
    (below : TriplingAgreementBelowWith (weight L) P b) (receipt : Available L b y) : Q P y := by
  induction receipt with
  | smaller pos rem lt => exact below _ pos rem lt
  | bank booked cap => exact Row314H2PortBank.buy inv booked cap below
  | link hit _ ih => exact Row314H2PortBank.transport inv hit ih
  | bookB i t _ _ d e => exact (Row314OrientedBook.rotate inv (TwoHelperBook.contacts i t)).1 d e
  | bookD i t _ _ b e => exact (Row314OrientedBook.rotate inv (TwoHelperBook.contacts i t)).2.1 b e
  | bookE i t _ _ b d => exact (Row314OrientedBook.rotate inv (TwoHelperBook.contacts i t)).2.2 b d
  | toLeft i t _ ih => exact (Row314JoinedBook.transfer inv i t).2 ih
  | toRight i t _ ih => exact (Row314JoinedBook.transfer inv i t).1 ih

def Closed (L h : ℕ) : Prop := Available L (parent h) (parent h)

private theorem smaller {L b y} (ok : Row314OrientedBook.Eligible y) (price : weight L y < weight L b) :
    Available L b y := by
  apply Available.smaller _ _ price <;> rcases ok with h | ⟨h,_⟩ <;> omega

theorem oriented {L h} (cut : Row314OrientedBook.Cut (weight L) h) : Closed L h := by
  obtain ⟨i,t,win⟩ := cut
  obtain ⟨b,d,e,_⟩ := Row314OrientedBook.domain i t
  unfold Closed
  rcases win with ⟨eq,dl,el⟩ | ⟨eq,bl,el⟩ | ⟨eq,bl,dl⟩ <;> rw [eq]
  · exact .bookB i t (smaller d dl) (smaller e el)
  · exact .bookD i t (smaller b bl) (smaller e el)
  exact .bookE i t (smaller b bl) (smaller d dl)

theorem joined {L h} (cut : Row314JoinedBook.Cut (weight L) h) : Closed L h := by
  obtain ⟨i,t,win⟩ := cut
  unfold Closed
  rcases win with ⟨eq,lt⟩ | ⟨eq,lt⟩ <;> rw [eq]
  · exact .toLeft i t (smaller (Row314JoinedBook.eligible ..) lt)
  exact .toRight i t (smaller (Row314JoinedBook.eligible ..) lt)

theorem funded {L h} (f : Row314H2PortBank.Funded (Allowed L) L h) : Closed L h := by
  obtain ⟨y,link,bank,cap⟩ := f
  exact .link link (.bank bank cap)

/-- On the selected height-two progression the guard has one low source and six named donor types. -/
noncomputable def Sources (L h : ℕ) : Prop :=
  if h%512=39 then Row314H2PortTwoSources.Low (parent h) ∨ Row314H2PortTwoSources.Donated (parent h)
  else Kept L (parent h)

theorem sources_iff (L h : ℕ) : Kept L (parent h) ↔ Sources L h := by
  by_cases hit : h%512=39
  · simp only [Sources,ite_eq_left hit]
    have eq : parent h=Row314H2PortTwoSources.source (h/512) := by
      unfold parent Row314H2PortTwoSources.source; omega
    rw [eq]
    exact Row314H2PortTwoSources.kept_iff L _
  simp [Sources,hit]

def HeightOne (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, h%2=0 → Shield (parent h) → Row314BuyerTransfers.Guard L h →
    ¬Row314Cell28ThreeGates.Whole h → ¬Closed L h → Goal (weight L) P h

def HeightTwo (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, h%8=7 → Sources L h → Row314BuyerTransfers.Guard L h → ¬Row314H2Port.Replayed h →
    ¬Row314Cell28FloorCover.Covered h → ¬Closed L h → Goal (weight L) P h

theorem callbacks {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    (Row314BuyerTransfers.HeightOne L P ∧ Row314BuyerTransfers.HeightTwo L P) ↔ HeightOne L P ∧ HeightTwo L P := by
  constructor
  · rintro ⟨one,two⟩
    exact ⟨fun h even sh gd _ _ => one h even sh gd,
      fun h five s gd x y _ => two h five ((sources_iff L h).2 s) gd x y⟩
  rintro ⟨one,two⟩
  constructor
  · intro h even sh gd
    by_cases hit : Row314Cell28ThreeGates.Whole h
    · exact Row314Cell28ThreeGates.whole_pay inv hit sh
    by_cases book : Closed L h
    · exact fun below => sound inv below book
    exact one h even sh gd hit book
  intro h five keep gd x y
  by_cases book : Closed L h
  · exact fun below => sound inv below book
  exact two h five ((sources_iff L h).1 keep) gd x y book

theorem open_steps_iff_callbacks {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ HeightOne L ReachesOne ∧ HeightTwo L ReachesOne :=
  (Row314BuyerTransfers.open_steps_iff_callbacks big).trans (callbacks invariant L)

/-- A whole, previously explicit height-one subray is removed even after the nine earlier catalog cuts. -/
theorem additional_height_one (L t : ℕ) : let h := Row314Cell28Reversed.index t
    Row314BuyerFootprints.Explicit L h ∧ ¬Row314TwoDonorCuts.Cut h ∧ Row314Cell28ThreeGates.Whole h := by
  have old := Row314Cell28Reversed.explicit L t
  have small := Row314Cell28ThreeGates.contains_reversed (show Row314Cell28Reversed.Cut _ from ⟨t,rfl⟩)
  obtain ⟨u,eq,_⟩ := small
  refine ⟨old,?_,⟨u,eq⟩⟩
  rintro ⟨i,_,v,collision⟩
  have sep : ∀ j : Fin 10, RebookedCrossedCuts.separated 6781423775888218258 179707499645975396352
      (TwoHelperCatalog.baseB j) (TwoHelperCatalog.stepB j) := by decide +kernel
  apply TwoHelperLedgerCuts.different (sep i) t v
  exact (Row314Cell28Reversed.parent_index t).symm.trans collision

theorem collatz_of_callbacks {L : ℕ} (big : 2^77<L) (one : HeightOne L ReachesOne) (two : HeightTwo L ReachesOne) :
    ∀ n : ℕ, 0<n → ∃ m, collatzStep^[m] n = 1 := by
  obtain ⟨cycles,bounded⟩ := (open_steps_iff_callbacks big).2 ⟨one,two⟩
  exact collatz_of_open_steps cycles bounded

#print axioms oriented
#print axioms joined
#print axioms funded
#print axioms open_steps_iff_callbacks
#print axioms additional_height_one
#print axioms collatz_of_callbacks
end CollatzConjecture.Row314OrientedTransfers
