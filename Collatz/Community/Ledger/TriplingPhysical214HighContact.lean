import Collatz.Community.Ledger.TriplingPhysical214Row13Receiver

/-! An ordinary ternary selector and the physical contact two odd steps above the receiver crest. -/
namespace CollatzConjecture.TriplingPhysical214HighContact
open Function TriplingOneFamilySourceExcision TriplingOneFamilyWitnessRecord TriplingBinarySurvivalRays
open TriplingPhysical214Row13Receiver TriplingPhysical214UpperCrestDrop TriplingOneFamilyMixed214Interval
open TriplingProfile214 (stepN stepN_eq)
open private iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private ordinary failure_smaller support_floor from Collatz.Community.Ledger.TriplingOneFamilyMixed214Interval
set_option exponentiation.threshold 512

def exit (x : ℕ) : ℕ := (64*x-251)/243

theorem iidiii {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    P (152+243*v) ↔ P (39+64*v) :=
  ordinary hp v (152,243) (39,64) "IIDIII" (by decide +kernel)

/-- At every input in its residue class, the selector has this exact positive endpoint. -/
theorem selector {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x : ℕ} (residue : x%243=152) :
    0<exit x ∧ 243*exit x+251=64*x ∧ (P x ↔ P (exit x)) := by
  let v := x/243
  have value : x=152+243*v := by
    dsimp only [v]; rw [←residue]; exact (Nat.mod_add_div x 243).symm
  have endpoint : exit x=39+64*v := by
    rw [value]; dsimp only [exit]; omega
  rw [endpoint,value]
  exact ⟨by positivity,by ring,iidiii hp v⟩

/-- The exact strict price test applies after an arbitrary number of ordinary steps from n. -/
theorem selector_at_prefix {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n i x : ℕ} (run : shortcutStep^[i] n=x) (residue : x%243=152)
    (smaller : 64*x<243*n+251) : Smaller P n := by
  obtain ⟨pos,price,label⟩ := selector hp residue
  exact ⟨exit x,pos,by clear * - price smaller; omega,(iter_label hp run).trans label⟩

/-- OHOO takes the upper physical label to the high contact in four forward steps. -/
theorem receiver_four (l : ℕ) : shortcutStep^[4] (9*parent l-1)=9*coordinate l-1 := by
  have first : stepN (9*parent l-1)=134+1944*l := by
    dsimp only [parent,stepN]; split_ifs <;> omega
  have second : stepN (134+1944*l)=4*coordinate l-1 := by
    dsimp only [coordinate,stepN]; split_ifs <;> omega
  have front : shortcutStep^[2] (9*parent l-1)=4*coordinate l-1 := by
    change shortcutStep (shortcutStep _)=_; simp only [←stepN_eq,first,second]
  change shortcutStep^[2] (shortcutStep^[2] _)=_
  rw [front]
  exact adaptive_odd_shift 2 (coordinate l) (by dsimp only [coordinate]; positivity)

/-- The two upper labels meet at 9F-1 at their respective forward clocks. -/
theorem physical_uppers {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n B l : ℕ} (v : Route n B (coordinate l)) (bp : 0<B) :
    P (9*B-1) ↔ P (9*parent l-1) :=
  (iter_label hp (upper_iterate v bp)).trans (iter_label hp (receiver_four l)).symm

/-- The high contact alone replaces the source by 4C-1. -/
theorem source_replacement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n B l : ℕ} (v : Route n B (coordinate l)) (smaller : parent l<B) :
    (P n ↔ P (4*parent l-1)) ∧ Smaller P n := by
  have bp : 0<B := (show 0<parent l by dsimp only [parent]; positivity).trans smaller
  have first : shortcutStep^[2] n=9*B-1 := v.source ▸ adaptive_odd_shift 2 B bp
  have high := (iter_label hp first).trans (iter_label hp (upper_iterate v bp))
  have select := iidiii hp (9*l)
  rw [show 152+243*(9*l)=9*coordinate l-1 by clear * - l; dsimp only [coordinate]; omega,
    show 39+64*(9*l)=4*parent l-1 by clear * - l; dsimp only [parent]; omega] at select
  have label := high.trans select
  have pos : 0<4*parent l-1 := by clear * - l; dsimp only [parent]; omega
  have lt : 4*parent l-1<n := by rw [v.source]; clear * - smaller; omega
  exact ⟨label,4*parent l-1,pos,lt,label⟩

/-- The funded 8571 receiver and the forty-lap lower arm normalize both labels at the original B. -/
theorem original_labels {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    {n k l u q : ℕ} (v : Route n (parent k) (coordinate l)) (lower : 2^83∣coordinate k)
    (shape : coordinate l=2^256*u) (phase : 3^237*u=8571+2^104*q)
    (smaller : parent l<parent k)
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt Survives)) P (parent k)) :
    (P (parent k) ↔ P 1) ∧ (P (9*parent k-1) ↔ P 1) ∧ Comparison P (parent k) := by
  have segment (x : ℕ) (pos : 0<x) (price : 196609*x<parent k) : P x ↔ P 1 :=
    initial_interval step (failure_smaller hp) budget (fun _ h => h) below
      (price.le.trans (support_floor _ (parent k))) x pos le_rfl
  obtain ⟨a,scale⟩ := lower
  have low := lower_forty hp scale
  have left := low.1.trans (segment _ (Nat.le_add_right 1 _) low.2)
  have up := upper8571 hp l 256 u q (by decide)
    (Nat.pos_of_ne_zero (by rintro rfl; simp [coordinate] at shape)) shape phase
  have hit := physical_uppers hp v (by dsimp only [parent]; positivity)
  have right := hit.trans (up.2.2.trans (segment _ up.1 (up.2.1.trans smaller)))
  exact ⟨left,right,left.trans right.symm⟩

#print axioms iidiii
#print axioms selector
#print axioms selector_at_prefix
#print axioms receiver_four
#print axioms physical_uppers
#print axioms source_replacement
#print axioms original_labels
end CollatzConjecture.TriplingPhysical214HighContact
