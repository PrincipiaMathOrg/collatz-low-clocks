import Collatz.Community.Ledger.OneFamilySharedTerminalReturn

namespace CollatzConjecture.OneFamilySmallerPredecessorReturn
open private affine_run from Collatz.Community.Ledger.OneFamilySharedTerminalReturn
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

private theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

private theorem recorded_run (k r s a b t : ℕ) (hd : 2^k ∣ s)
    (hc : shortcutStep^[k] r = a) (hs : shortcutSlope k r * (s / 2^k) = b) :
    shortcutStep^[k] (r+s*t) = a+b*t := by
  rw [affine_run k r s t hd, hc, hs]

private theorem four_runs (r : ℕ) :
    shortcutStep^[60] (8520117882849994507915935+49629490343711156465565696*r) =
      9982826958153643316446871+58149737003040059690390169*r ∧
    shortcutStep^[83] (3631150182036200108167437940+21151366139977552040659255296*r) =
      9982826958153643316446871+58149737003040059690390169*r ∧
    shortcutStep (6655217972102428877631247+38766491335360039793593446*r) =
      9982826958153643316446871+58149737003040059690390169*r ∧
    shortcutStep^[41] (32680351638325800973506941459+190362295259797968365933297664*r) =
      5757573404667770298361909+33537732413930512368795648*r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact recorded_run 60 _ _ _ _ r (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact recorded_run 83 _ _ _ _ r (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [Function.iterate_one] using
      (recorded_run 1 6655217972102428877631247 38766491335360039793593446
        9982826958153643316446871 58149737003040059690390169 r
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact recorded_run 41 _ _ _ _ r (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The source and its second helper are anchored by a smaller ternary unit,
even though their common forward endpoint exceeds the original source. -/
theorem source_and_second_helper_of_earlier {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (r : ℕ)
    (earlier : ∀ y : ℕ, 0<y →
      y<76211539649138025927327+86162309624498535530496*(8+9*(10+64*r)) →
      y%3≠0 → (P y ↔ P 1)) :
    let t := 10+64*r
    let z := 291360545503889819293+295147905179352825856*t
    let n := 76211539649138025927327+86162309624498535530496*(8+9*t)
    (P n ↔ P 1) ∧ (P (8308+1119744*z) ↔ P (9*(8308+1119744*z)-1)) := by
  dsimp only
  have source_eq : 76211539649138025927327+86162309624498535530496*(8+9*(10+64*r)) =
      8520117882849994507915935+49629490343711156465565696*r := by ring
  have lower_eq : 8308+1119744*(291360545503889819293+295147905179352825856*(10+64*r)) =
      3631150182036200108167437940+21151366139977552040659255296*r := by ring
  have upper_eq : 9*(8308+1119744*(291360545503889819293+295147905179352825856*(10+64*r)))-1 =
      32680351638325800973506941459+190362295259797968365933297664*r := by omega
  obtain ⟨source_run,lower_run,predecessor_run,upper_run⟩ := four_runs r
  have predecessor := earlier (6655217972102428877631247+38766491335360039793593446*r)
    (by omega) (by rw [source_eq]; omega) (by omega)
  have anchor := inv (6655217972102428877631247+38766491335360039793593446*r)
  rw [predecessor_run] at anchor
  have endpoint := anchor.symm.trans predecessor
  have upper_paid := earlier (5757573404667770298361909+33537732413930512368795648*r)
    (by omega) (by rw [source_eq]; omega) (by omega)
  rw [source_eq,upper_eq,lower_eq]
  have source_label := labels inv 60 (8520117882849994507915935+49629490343711156465565696*r)
  have lower_label := labels inv 83 (3631150182036200108167437940+21151366139977552040659255296*r)
  have upper_label := labels inv 41 (32680351638325800973506941459+190362295259797968365933297664*r)
  rw [source_run] at source_label
  rw [lower_run] at lower_label
  rw [upper_run] at upper_label
  exact ⟨source_label.trans endpoint,
    (lower_label.trans endpoint).trans (upper_label.trans upper_paid).symm⟩

#print axioms source_and_second_helper_of_earlier
end CollatzConjecture.OneFamilySmallerPredecessorReturn
