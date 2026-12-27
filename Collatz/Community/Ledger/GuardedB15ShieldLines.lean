import Collatz.Community.Ledger.GuardedB15ShieldOff

/-!
# Guarded B15 Shield half, sharpened to five lines

`GuardedB15ShieldOff.no_shield_off` excluded the whole classes `t % 32 ∈ {23, 26, 28}`.  The five
carries behind them meet the B15 line only on five explicit lines in `t`:
`9658 + 5184 q`, `19612 + 13824 q`, and `14554135 / 16793623 / 19033111 + 6718464 q`.
Off those lines `B t = 6582034 + 18874368 t` is not `Shield`.  Together the lines have
density `1/5184 + 1/13824 + 3/6718464` in `t`.
-/

namespace CollatzConjecture.GuardedB15ShieldLines
open ThreeHeightSixGateCertificates (Form value)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open GuardedB15ShieldOff (lineOK excs book_line srcLines cheap_src no_direct no_transition of_miss)

/-- The five lines of `t` where a carry can still reach `B t`. -/
def ShieldLine (t : ℕ) : Prop :=
  ∃ q, t = 9658 + 5184*q ∨ t = 19612 + 13824*q ∨ t = 14554135 + 6718464*q ∨
    t = 16793623 + 6718464*q ∨ t = 19033111 + 6718464*q

private theorem m0 : ((1428826546:ℕ), (2293235712:ℕ)) ∈ srcLines := by simp [srcLines]
private theorem m1 : ((131003077042:ℕ), (165112971264:ℕ)) ∈ srcLines := by simp [srcLines]
private theorem m2 : ((15585533362:ℕ), (36691771392:ℕ)) ∈ srcLines := by simp [srcLines]
private theorem m3 : ((120029313970:ℕ), (495338913792:ℕ)) ∈ srcLines := by simp [srcLines]

theorem no_edge (t : ℕ) (off : ¬ ShieldLine t)
    {b : ℕ} (cheap : CheapSix b) : ¬ Row314CarrySix.Edge b (6582034 + 18874368*t) := by
  rintro ⟨f, gs, hb, g, hg, s, hbs, hc⟩
  have ok := List.all_eq_true.mp (book_line f gs hb) g hg
  simp only [lineOK, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  rcases ok with ok | ⟨p, mem, e1, e2⟩
  · exact of_miss ok s t hc.symm
  simp only [excs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [← e1] at hbs <;> rw [← e2] at hc <;>
    simp only [value] at hbs hc
  · have e : b = 1428826546 + 2293235712*(s/2048) := by omega
    exact cheap_src _ m0 _ (e ▸ cheap)
  · have e : b = 131003077042 + 165112971264*(s/16384) := by omega
    exact cheap_src _ m1 _ (e ▸ cheap)
  · have e : b = 15585533362 + 36691771392*(s/32768) := by omega
    exact cheap_src _ m2 _ (e ▸ cheap)
  · have e : b = 120029313970 + 495338913792*(s/16384) := by omega
    exact cheap_src _ m3 _ (e ▸ cheap)
  · exact off ⟨s, Or.inl (by omega)⟩
  · exact off ⟨s, Or.inr (Or.inl (by omega))⟩
  · exact off ⟨s, Or.inr (Or.inr (Or.inl (by omega)))⟩
  · exact off ⟨s, Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩
  · exact off ⟨s, Or.inr (Or.inr (Or.inr (Or.inr (by omega))))⟩

/-- **Shield half, sharpened.** Off the five carry lines, `B t` is not `Shield`. -/
theorem no_shield_lines (t : ℕ) (off : ¬ ShieldLine t) :
    ¬ Shield (6582034 + 18874368*t) := by
  intro h
  generalize he : 6582034 + 18874368*t = c at h
  cases h with
  | seed _ src =>
    subst he
    rcases src with d | ⟨b, cheap, edge⟩
    · exact no_direct t d
    · exact no_edge t off cheap edge
  | next _ tr =>
    subst he
    exact no_transition t _ tr

#print axioms no_shield_lines
end CollatzConjecture.GuardedB15ShieldLines
