import Collatz.Community.Ledger.ForwardLinkOnEGFourCycles

/-!
# Two whole 2-adic classes of `E_G ∩ 4ℕ` removed by a fixed-clock `{1, 2}`-cycle relay

`T = shortcutStep`, `G P w : P (4w-1) → P (8w-1)`.
`CycleClass w :↔ w ≡ 1126404 ∨ w ≡ 1683460 (mod 2^22)`, i.e. `w = 4 (2^9 M + 1)` with
`M ≡ 550` or `822 (mod 2^11)`. Every such `w` lies in `OneArmPosShadowFour` with the
same clocks for the whole class, `g = 4 (3 · 2^7 M + 1) < w`:
* lower arm through the `{1, 2}` cycle: `T^11 15 = 2`, so `T^13 (4w-1) = T^11 (4g-1)`;
* upper arm: `T^25 (8w-1) = T^23 (8g-1)` for every member (a contact of two affine rays,
  base constants `9011231, 6758431` resp. `13467679, 10100767`, odd counts `13 = 12 + 1`).

So this is one finite relay with fixed clocks on a residue class of depth 22, using the
`3x+1` cycle `1 → 2 → 1`. In `3x+5` the same transfer is false (with arms `4w-5`, `8w-5`,
reaching `1` under `n ↦ (3n+5)/2`): at `w = 26292228` in the class, `4g-5` and `8g-5`
both enter the `19`-cycle (so `G g` holds) while `4w-5` reaches `1` and `8w-5` enters the
`19`-cycle (so `G w` fails). Not Lean; exact integers.

Main results:
* `oneArm_of_cycleClass`, `descends_cycleClass`.
* `collatz_iff_link_on_EG_four_off_merge_class`: Collatz ⇔ the link on
  `EG4OffMerge \ CycleClass`.
* `strict_cycleClass`: `w = 5320708 ∈ E_G ∩ 4ℕ ∩ CycleClass`.
-/

namespace CollatzConjecture.ForwardLinkOnEGFourCycleClass

open ForwardLinkOnEG ForwardLinkOnEGFourShadows ForwardLinkOnEGFourBranches
  ForwardLinkOnEGFourMerge ForwardLinkOnEGFourCycles

private theorem step_chain {f : ℕ → ℕ} {a b c m n k : ℕ}
    (hk : n + m = k) (h1 : f^[m] a = b) (h2 : f^[n] b = c) : f^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

/-- Two residue classes of depth 22. -/
def CycleClass (w : ℕ) : Prop :=
  w % 4194304 = 1126404 ∨ w % 4194304 = 1683460

theorem lower_fifteen :
    shortcutStep^[11] (16 * 1 - 1) = 1 ∨ shortcutStep^[11] (16 * 1 - 1) = 2 := by
  right; rw [iterate_shortcutStep_eq_fast]; rfl

/-- Fixed-clock upper-arm contact for `M = 2^11 t + m₀`, from four computed constants. -/
theorem upper_of {m₀ A₀ C₀ o v : ℕ} (hA : 2 ^ 14 * m₀ + 31 = A₀) (hC : 12288 * m₀ + 31 = C₀)
    (hoA : oddCount 25 A₀ = o + 1) (hoC : oddCount 23 C₀ = o)
    (hvA : fastStep^[25] A₀ = v) (hvC : fastStep^[23] C₀ = v) (t : ℕ) :
    shortcutStep^[23 + 2] (8 * (4 * (2 ^ 9 * (2 ^ 11 * t + m₀) + 1)) - 1) =
      shortcutStep^[23] (8 * (4 * (3 * 2 ^ (9 - 2) * (2 ^ 11 * t + m₀) + 1)) - 1) := by
  rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast]
  have eL : 8 * (4 * (2 ^ 9 * (2 ^ 11 * t + m₀) + 1)) = 2 ^ 25 * t + A₀ + 1 := by
    rw [← hA]; ring
  have eR : 8 * (4 * (3 * 2 ^ (9 - 2) * (2 ^ 11 * t + m₀) + 1)) = 2 ^ 23 * (3 * t) + C₀ + 1 := by
    rw [← hC, show (9 : ℕ) - 2 = 7 from rfl]; ring
  rw [eL, eR, Nat.add_sub_cancel, Nat.add_sub_cancel, show 23 + 2 = 25 from rfl,
    iterate_add_pow_two, iterate_add_pow_two, hoA, hoC, hvA, hvC]
  ring

private theorem oneArm_of_mod {w m₀ A₀ C₀ o v r : ℕ} (hm : 0 < m₀)
    (hr' : 4 * (2 ^ 9 * m₀ + 1) = r) (hr : w % 4194304 = r)
    (hA : 2 ^ 14 * m₀ + 31 = A₀) (hC : 12288 * m₀ + 31 = C₀)
    (hoA : oddCount 25 A₀ = o + 1) (hoC : oddCount 23 C₀ = o)
    (hvA : fastStep^[25] A₀ = v) (hvC : fastStep^[23] C₀ = v) : OneArmPosShadowFour w := by
  have e : 4 * (2 ^ 9 * (2 ^ 11 * (w / 4194304) + m₀) + 1) = 4194304 * (w / 4194304) + r := by
    rw [← hr']; ring
  have hw : w = 4 * (2 ^ 9 * (2 ^ 11 * (w / 4194304) + m₀) + 1) := by
    rw [e]; omega
  exact ⟨9, 2 ^ 11 * (w / 4194304) + m₀, 1, 11, 23, by norm_num,
    lt_of_lt_of_le hm (Nat.le_add_left _ _), by norm_num, by norm_num, hw, lower_fifteen,
    upper_of hA hC hoA hoC hvA hvC (w / 4194304)⟩

private theorem oA550 : oddCount 25 9011231 = 12 + 1 := by rfl
private theorem oC550 : oddCount 23 6758431 = 12 := by rfl
private theorem vA550 : fastStep^[25] 9011231 = 428165 := by rfl
private theorem vC550 : fastStep^[23] 6758431 = 428165 := by rfl
private theorem oA822 : oddCount 25 13467679 = 12 + 1 := by rfl
private theorem oC822 : oddCount 23 10100767 = 12 := by rfl
private theorem vA822 : fastStep^[25] 13467679 = 639911 := by rfl
private theorem vC822 : fastStep^[23] 10100767 = 639911 := by rfl

/-- Every member of the two classes is a fixed-clock one-arm `{1, 2}` shadow. -/
theorem oneArm_of_cycleClass {w : ℕ} (h : CycleClass w) : OneArmPosShadowFour w := by
  rcases h with h | h
  · exact oneArm_of_mod (m₀ := 550) (by norm_num) (by norm_num) h (by norm_num) (by norm_num)
      oA550 oC550 vA550 vC550
  · exact oneArm_of_mod (m₀ := 822) (by norm_num) (by norm_num) h (by norm_num) (by norm_num)
      oA822 oC822 vA822 vC822

/-- Parametric form: the whole class `4194304 t + 1126404`. -/
theorem cycleClass_550 (t : ℕ) : OneArmPosShadowFour (4194304 * t + 1126404) :=
  oneArm_of_cycleClass (Or.inl (by omega))

theorem cycleClass_822 (t : ℕ) : OneArmPosShadowFour (4194304 * t + 1683460) :=
  oneArm_of_cycleClass (Or.inr (by omega))

theorem descends_cycleClass : Descends CycleClass := by
  intro P inv w h
  obtain ⟨g, a, b, c, hiff⟩ := oneArmPosShadowFour_transfer inv (oneArm_of_cycleClass h)
  exact ⟨g, a, b, c, hiff.mpr⟩

/-- The families removed by `EG4OffMerge`, plus the two classes. -/
def OffMergeClass (w : ℕ) : Prop :=
  PosShadowFour w ∨ NegShadowFour w ∨ MergeFour w ∨ CycleClass w

theorem descends_offMergeClass : Descends OffMergeClass := by
  intro P inv w h
  rcases h with h | h | h | h
  · obtain ⟨g, a, b, c, hiff⟩ := posShadowFour_transfer inv h
    exact ⟨g, a, b, c, hiff.mpr⟩
  · obtain ⟨g, a, b, c, hiff⟩ := negShadowFour_transfer inv h
    exact ⟨g, a, b, c, hiff.mpr⟩
  · exact mergeFour_transfer inv h
  · exact descends_cycleClass P inv w h

/-- **Collatz ⇔ the one-step link on `EG4OffMerge` minus the two depth-22 classes.** -/
theorem collatz_iff_link_on_EG_four_off_merge_class :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, EG4OffMerge w → ¬ CycleClass w →
        ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) := by
  rw [collatz_iff_link_off descends_offMergeClass]
  constructor
  · intro H w h hc
    refine H w h.1.1 h.1.2.1 ?_
    rintro (hp | hn | hm | hq)
    exacts [h.1.2.2.1 hp, h.1.2.2.2 hn, h.2 hm, hc hq]
  · intro H w hE h4 hx
    exact H w ⟨⟨hE, h4, fun hp => hx (Or.inl hp), fun hn => hx (Or.inr (Or.inl hn))⟩,
      fun hm => hx (Or.inr (Or.inr (Or.inl hm)))⟩ (fun hq => hx (Or.inr (Or.inr (Or.inr hq))))

private theorem wit_L : fastStep^[165] 21282831 = 1 := by
  have c1 : fastStep^[20] 21282831 = 399505 := rfl
  have c2 : fastStep^[40] 21282831 = 22498 :=
    step_chain rfl c1 (show fastStep^[20] 399505 = 22498 from rfl)
  have c3 : fastStep^[60] 21282831 = 425 :=
    step_chain rfl c2 (show fastStep^[20] 22498 = 425 from rfl)
  have c4 : fastStep^[80] 21282831 = 650 :=
    step_chain rfl c3 (show fastStep^[20] 425 = 650 from rfl)
  have c5 : fastStep^[100] 21282831 = 2 :=
    step_chain rfl c4 (show fastStep^[20] 650 = 2 from rfl)
  have c6 : fastStep^[120] 21282831 = 2 :=
    step_chain rfl c5 (show fastStep^[20] 2 = 2 from rfl)
  have c7 : fastStep^[140] 21282831 = 2 :=
    step_chain rfl c6 (show fastStep^[20] 2 = 2 from rfl)
  have c8 : fastStep^[160] 21282831 = 2 :=
    step_chain rfl c7 (show fastStep^[20] 2 = 2 from rfl)
  exact step_chain rfl c8 (show fastStep^[5] 2 = 1 from rfl)

private theorem wit_U : fastStep^[166] 42565663 = 2 := by
  have c1 : fastStep^[20] 42565663 = 21573200 := rfl
  have c2 : fastStep^[40] 42565663 = 404959 :=
    step_chain rfl c1 (show fastStep^[20] 21573200 = 404959 from rfl)
  have c3 : fastStep^[60] 42565663 = 205244 :=
    step_chain rfl c2 (show fastStep^[20] 404959 = 205244 from rfl)
  have c4 : fastStep^[80] 42565663 = 34675 :=
    step_chain rfl c3 (show fastStep^[20] 205244 = 34675 from rfl)
  have c5 : fastStep^[100] 42565663 = 1954 :=
    step_chain rfl c4 (show fastStep^[20] 34675 = 1954 from rfl)
  have c6 : fastStep^[120] 42565663 = 334 :=
    step_chain rfl c5 (show fastStep^[20] 1954 = 334 from rfl)
  have c7 : fastStep^[140] 42565663 = 4616 :=
    step_chain rfl c6 (show fastStep^[20] 334 = 4616 from rfl)
  have c8 : fastStep^[160] 42565663 = 10 :=
    step_chain rfl c7 (show fastStep^[20] 4616 = 10 from rfl)
  exact step_chain rfl c8 (show fastStep^[6] 10 = 2 from rfl)

/-- `w = 5320708 = 4194304 + 1126404 ∈ E_G ∩ 4ℕ` lies in `CycleClass`. -/
theorem strict_cycleClass : ∃ w, EG w ∧ 4 ∣ w ∧ CycleClass w := by
  refine ⟨5320708, ?_, by decide, Or.inl (by norm_num)⟩
  refine ⟨by decide, by decide, ⟨2, 1330177, by decide, by decide, by decide⟩, ?_⟩
  exact no_offset_one_of_phase (K := 165) wit_L wit_U

#print axioms collatz_iff_link_on_EG_four_off_merge_class
#print axioms cycleClass_550
#print axioms cycleClass_822
#print axioms strict_cycleClass

end CollatzConjecture.ForwardLinkOnEGFourCycleClass
