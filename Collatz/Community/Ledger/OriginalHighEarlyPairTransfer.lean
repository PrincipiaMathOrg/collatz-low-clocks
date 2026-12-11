import Collatz.Community.Ledger.OriginalForwardEarlyMeeting

/-! # Four observed paths either preserve the remaining meeting clock or visit a solved interval

The argument works for either matching of the two tips. The bound on a
visit depends only on the four observed clocks. A visit settles both
members of its matched component.
-/
namespace CollatzConjecture.OriginalHighEarlyPairTransfer

open Function OriginalEarlyPairRigidity OriginalEarlyPairClockTransfer
open OriginalHighPathDistortion OriginalPowerGapRigidity
open OriginalForwardEarlyMeeting (Visit)
open private unique_powers shifted from Collatz.Community.Ledger.OriginalEarlyPairClockTransfer
open private visited settled from Collatz.Community.Ledger.OriginalForwardEarlyMeeting
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 450000

def bound (i j k l : ℕ) := 480*(max (i+l) (k+j)+2)

private theorem widen {K i j : ℕ} {x : ℚ} (le : i ≤ j) (p : Loss K i x) :
    Loss K j x := ⟨p.nonneg,p.upper,p.error.trans (by exact_mod_cast le)⟩

private theorem normalization {B C i j k l : ℕ} {s : Bool} (hit : Contacts B C i j k l s) :
    observed B i false*observed C l (!s)*
        ((2^(i+l)*3^(odds B k true+odds C j s) : ℕ):ℚ) =
      observed B k true*observed C j s*
        ((2^(k+j)*3^(odds B i false+odds C l (!s)) : ℕ):ℚ) := by
  unfold observed
  rw [hit.low,hit.high]
  push_cast
  simp only [pow_add]
  field_simp

def Balanced (B C i j k l : ℕ) (s : Bool) : Prop :=
  i+l=j+k ∧ odds B i false+odds C l (!s)=odds B k true+odds C j s

theorem high_clocks {B C i j k l : ℕ} {s : Bool} (bp : 0 < B) (cp : 0 < C)
    (ie : i ≤ 128) (je : j ≤ 128) (ke : k ≤ 128) (le : l ≤ 128)
    (hit : Contacts B C i j k l s)
    (h₁ : High (bound i j k l+1) i (arm false B)) (h₂ : High (bound i j k l+1) j (arm s C))
    (h₃ : High (bound i j k l+1) k (arm true B)) (h₄ : High (bound i j k l+1) l (arm (!s) C)) :
    Balanced B C i j k l s := by
  let L:=max (i+l) (k+j)+2
  have a:=widen (j:=L) (by dsimp only [L];omega) ((observation bp h₁).mul (observation cp h₄))
  have b:=widen (j:=L) (by dsimp only [L];omega) ((observation bp h₃).mul (observation cp h₂))
  have gap:=products (H:=256) (R:=480) (p:=k+j) (q:=i+l)
    (a:=odds B i false+odds C l (!s)) (b:=odds B k true+odds C j s)
    (by decide) (fun _ e _ => OriginalSmallClockSeparation.power_gap_128 e) (by omega) (by omega)
  have room : L*480 < bound i j k l+1 := by dsimp only [bound,L];omega
  have coeff:=separation (by decide : 0 < 480) (by positivity) (by positivity)
    room a b gap (normalization hit)
  obtain ⟨clock,odds_eq⟩:=unique_powers coeff
  exact ⟨by omega,odds_eq⟩

def SolvedContact (K x y i j : ℕ) : Prop :=
  (Visit K x i ∨ Visit K y j) ∧ ShortcutReachesOne x ∧ ShortcutReachesOne y

private theorem positive_arm {n : ℕ} (pos : 0 < n) (s : Bool) : 0 < arm s n := by
  cases s with
  | false => exact pos
  | true => change 0 < 9*n-1; omega

/-- Off the exact common lag, an observed path actually visits the
stated interval, and the two linked starting values both reach one. -/
theorem dichotomy {B C i j k l : ℕ} {s : Bool} (bp : 0 < B) (cp : 0 < C)
    (ie : i ≤ 128) (je : j ≤ 128) (ke : k ≤ 128) (le : l ≤ 128)
    (hit : Contacts B C i j k l s) :
    let K:=bound i j k l
    Balanced B C i j k l s ∨ SolvedContact K (arm false B) (arm s C) i j ∨
      SolvedContact K (arm true B) (arm (!s) C) k l := by
  let K:=bound i j k l
  have cap : K ≤ 123841 := by dsimp only [K,bound];omega
  have close {x y I J : ℕ} (meet : T^[I] x=T^[J] y) (vis : Visit K x I ∨ Visit K y J) :
      SolvedContact K x y I J := ⟨vis,settled meet cap vis⟩
  by_cases h₁ : High (K+1) i (arm false B)
  · by_cases h₂ : High (K+1) j (arm s C)
    · by_cases h₃ : High (K+1) k (arm true B)
      · by_cases h₄ : High (K+1) l (arm (!s) C)
        · exact .inl (high_clocks bp cp ie je ke le hit h₁ h₂ h₃ h₄)
        · exact .inr (.inr (close hit.high (.inr (visited (positive_arm cp _) h₄))))
      · exact .inr (.inr (close hit.high (.inl (visited (positive_arm bp _) h₃))))
    · exact .inr (.inl (close hit.low (.inr (visited (positive_arm cp _) h₂))))
  · exact .inr (.inl (close hit.low (.inl (visited (positive_arm bp _) h₁))))

/-- Once both contacts have occurred, corresponding first meetings are
the same number of steps away, in either orientation. -/
theorem remaining {B C i j k l : ℕ} {s : Bool} (lag : i+l=j+k)
    (hit : Contacts B C i j k l s) (apart : ¬Sync B (max i k)) (t : ℕ) :
    First B (max i k+t) ↔ First C (max j l+t) := by
  have same (u : ℕ) : Sync B (max i k+u) ↔ Sync C (max j l+u) := by
    have h:=aligned lag hit u u
    cases s with
    | false => exact h
    | true => exact h.trans eq_comm
  have separate : ¬Sync C (max j l) := by simpa only [Nat.add_zero] using (same 0).not.mp apart
  rw [shifted apart,shifted separate]
  exact and_congr (same t) (forall_congr' fun u => imp_congr_right fun _ => (same u).not)

#print axioms dichotomy
#print axioms remaining
end CollatzConjecture.OriginalHighEarlyPairTransfer
