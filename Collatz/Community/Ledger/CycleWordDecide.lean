import Collatz.Ledger.CycleRealization

/-!
# A kernel-checkable enumerator for integral cycle words

`comps L s` lists all words of `L` positive letters with sum `s`. If no listed word has
`cycleDenominatorNat w ∣ wordNumerator w`, no such word has an integral root (`of_check`).
The check itself is a closed Boolean computation that `decide +kernel` can evaluate.
-/

namespace CollatzConjecture.CycleWordDecide

/-- All words of `L` positive letters with sum `s`. -/
def comps : ℕ → ℕ → List (List ℕ)
  | 0, s => if s = 0 then [[]] else []
  | L + 1, s => (List.range s).flatMap (fun a => (comps L (s - (a + 1))).map (fun w => (a + 1) :: w))

theorem mem_comps : ∀ w : List ℕ, (∀ a ∈ w, 0 < a) → w ∈ comps w.length w.sum
  | [], _ => by simp [comps]
  | a :: w, h => by
    have ha := h a (by simp)
    have hw := mem_comps w (fun b hb => h b (by simp [hb]))
    simp only [List.length_cons, List.sum_cons, comps, List.mem_flatMap, List.mem_range,
      List.mem_map]
    refine ⟨a - 1, by omega, w, ?_, ?_⟩
    · rwa [show a + w.sum - (a - 1 + 1) = w.sum by omega]
    · congr 1
      omega

/-- The Boolean check: no word of length `L` and sum `s` has an integral root. -/
def check (L s : ℕ) : Bool :=
  (comps L s).all (fun w => wordNumerator w % cycleDenominatorNat w != 0)

theorem of_check {L s : ℕ} (hc : check L s = true) (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hlen : w.length = L) (hsum : w.sum = s) (hd : 0 < cycleDenominator w) :
    (cycleRoot w).den ≠ 1 := by
  intro hi
  have hdvd := (cycleRoot_den_eq_one_iff_dvd w hd).mp hi
  have hm := mem_comps w hpos
  rw [hlen, hsum] at hm
  have h1 := List.all_eq_true.mp hc w hm
  rw [Nat.mod_eq_zero_of_dvd hdvd] at h1
  simp at h1

theorem check_9_15 : check 9 15 = true := by decide +kernel

theorem check_10_16 : check 10 16 = true := by decide +kernel

end CollatzConjecture.CycleWordDecide
