import Collatz.Community.Ledger.Row314EnvelopeSelector

namespace CollatzConjecture.Row314EnvelopeLocate

open Row314EnvelopePaths (Claim)
open Row314EnvelopeSelector (Header Tree Valid)
open Row314EnvelopeFootprintCover (Fits sub)
open ThreeHeightSixGateCertificates (value)
open private check from Collatz.Community.Ledger.Row314EnvelopeSelector
open private shift from Collatz.Community.Ledger.Row314EnvelopeFootprintCover
open private offset stride rebase_at from Collatz.Community.Ledger.Row224HeightThreeDAG

structure Contact where
  index : ℕ
  claim : Claim
  parameter : ℕ

def Exact (header : Header) (target : Claim) (u : ℕ) (z : Contact) : Prop :=
  header z.index = some z.claim ∧
    value z.claim.form z.parameter = value target.form u ∧ z.claim.fee ≤ target.fee

abbrev Directory := Array (ℕ → Option Contact)

def Ready (header : Header) (prior : Array Claim) (early : Directory) : Prop :=
  ∀ (i : ℕ) (d : Claim), prior[i]? = some d → ∀ u,
    ∃ (f : ℕ → Option Contact), early[i]? = some f ∧ ∃ z, f u = some z ∧ Exact header d u z

private def parameter (d n : Claim) (u : ℕ) : ℕ :=
  offset d.form n.form + stride d.form n.form * u

/-- Select the certified input node along the same branch as the checked cover. -/
def locate (header : Header) (prior : Array Claim) (early : Directory) :
    Tree → Claim → ℕ → Option Contact
  | .leaf i, n, u => (header i).map fun d => ⟨i, d, parameter d n u⟩
  | .prior i, n, u => match prior[i]?, early[i]? with
      | some d, some f => f (parameter d n u)
      | _, _ => none
  | .two lo hi, n, u => if u % 2 = 0 then locate header prior early lo (sub n 0 2) (u/2)
      else locate header prior early hi (sub n 1 2) (u/2)
  | .three lo mid hi, n, u => if u % 3 = 0 then locate header prior early lo (sub n 0 3) (u/3)
      else if u % 3 = 1 then locate header prior early mid (sub n 1 3) (u/3)
      else locate header prior early hi (sub n 2 3) (u/3)

private theorem exact_sub {header : Header} {n : Claim} {z : Contact} {r m v u : ℕ}
    (address : r+m*v=u) (hit : Exact header (sub n r m) v z) : Exact header n u z := by
  obtain ⟨tag,eq,fee⟩ := hit
  rw [shift, address] at eq
  exact ⟨tag,eq,fee⟩

/-- A valid tree always returns the selected global claim, and preserves fee and physical input. -/
theorem locate_spec {header : Header} {prior : Array Claim} {early : Directory} {tree : Tree}
    {n : Claim} (ok : Valid header prior tree n = true) (ready : Ready header prior early)
    (u : ℕ) : ∃ z, locate header prior early tree n u = some z ∧ Exact header n u z := by
  induction tree generalizing n u with
  | leaf i =>
    change check header i n = true at ok
    unfold check at ok
    cases tag : header i with
    | none => simp [tag] at ok
    | some d =>
      rw [tag] at ok
      have fits : Fits d n := of_decide_eq_true ok
      refine ⟨⟨i,d,parameter d n u⟩,?_,tag,rebase_at fits.1 u,fits.2⟩
      simp only [locate,tag,Option.map_some]
  | prior i =>
    change check (fun j => prior[j]?) i n = true at ok
    unfold check at ok
    change (match prior[i]? with | some d => decide (Fits d n) | none => false) = true at ok
    cases tag : prior[i]? with
    | none => simp [tag] at ok
    | some d =>
      rw [tag] at ok
      have fits : Fits d n := of_decide_eq_true ok
      obtain ⟨f,found,z,chosen,head,eq,fee⟩ := ready i d tag (parameter d n u)
      refine ⟨z,?_,head,eq.trans (rebase_at fits.1 u),Nat.le_trans fee fits.2⟩
      simpa only [locate,tag,found] using chosen
  | two lo hi low high =>
    obtain ⟨okLow,okHigh⟩ := Bool.and_eq_true_iff.mp ok
    by_cases phase : u%2=0
    · obtain ⟨z,selected,hit⟩ := low okLow (u/2)
      exact ⟨z,by simpa only [locate,if_pos phase] using selected,exact_sub (by omega) hit⟩
    · obtain ⟨z,selected,hit⟩ := high okHigh (u/2)
      exact ⟨z,by simpa only [locate,if_neg phase] using selected,exact_sub (by omega) hit⟩
  | three lo mid hi low middle high =>
    obtain ⟨okLeft,okHigh⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨okLow,okMid⟩ := Bool.and_eq_true_iff.mp okLeft
    by_cases phase : u%3=0
    · obtain ⟨z,selected,hit⟩ := low okLow (u/3)
      exact ⟨z,by simpa only [locate,if_pos phase] using selected,exact_sub (by omega) hit⟩
    by_cases phase' : u%3=1
    · obtain ⟨z,selected,hit⟩ := middle okMid (u/3)
      exact ⟨z,by simpa only [locate,if_neg phase,if_pos phase'] using selected,exact_sub (by omega) hit⟩
    · obtain ⟨z,selected,hit⟩ := high okHigh (u/3)
      exact ⟨z,by simpa only [locate,if_neg phase,if_neg phase'] using selected,exact_sub (by omega) hit⟩

theorem empty {header : Header} : Ready header #[] #[] := by
  intro i d h
  simp at h

theorem push {header : Header} {prior : Array Claim} {early : Directory} {d : Claim}
    {f : ℕ → Option Contact} (before : Ready header prior early) (sizes : prior.size = early.size)
    (last : ∀ u, ∃ z, f u = some z ∧ Exact header d u z) :
    Ready header (prior.push d) (early.push f) := by
  intro i n tag u
  rw [Array.getElem?_push] at tag
  by_cases address : i = prior.size
  · rw [if_pos address] at tag
    cases Option.some.inj tag
    have selected : (early.push f)[i]? = some f := by rw [Array.getElem?_push,←sizes,if_pos address]
    exact ⟨f,selected,last u⟩
  · rw [if_neg address] at tag
    obtain ⟨g,old,hit⟩ := before i n tag u
    exact ⟨g,by rwa [Array.getElem?_push,←sizes,if_neg address],hit⟩

#print axioms locate_spec
end CollatzConjecture.Row314EnvelopeLocate
