import Mathlib

/-! Shield Marked obstruction + Eligible owner window
(delegate lean-a0cff6f71b90, thinking-k n-d669575e96 /
n-3e6365ebd8, a068 slices 3-4).

Abstract explicit-hypothesis form: `Owner h v` is a Guard /
Base Extra / h % 8 = 7 terminal owner, and the landed-definition
facts are hypotheses, not imports (the Power* import chain is
currently duplicate-blocked in the Community aggregate):
owner stock bound, parent bound, Floor / non-Floor owner stock,
Shield stock, Fits-at-owner, Eligible implies Fits + AtStock.
Instantiating these predicates and hypotheses from
PowerOwnerRelease / PowerDepth13Both / Row314OwnerFloorDiscount /
Row314ActualTerminalBounds / Row314CriticalOriginal is the
consumer's identification step; nothing about those definitions
is asserted here.  Below / unit-Active exclusion is NOT proved. -/

namespace ShieldMarkedOwnerWindow

variable {stock parent : ℕ → ℕ}
variable {Floor Shield Marked Fits Eligible Obstruction AtStock : ℕ → Prop}
variable {Owner : ℕ → ℕ → Prop}

/-- One obstructing owner (stock(parent h) <= 2^30 * v) gives
Obstruction, under the obstruction-definition hypothesis. -/
theorem obstruction_of_owner
    (hobs : ∀ v, (∃ h, Owner h v ∧ stock (parent h) ≤ 2 ^ 30 * v) →
      Obstruction v)
    {v h : ℕ} (hown : Owner h v)
    (hle : stock (parent h) ≤ 2 ^ 30 * v) :
    Obstruction v :=
  hobs v ⟨h, hown, hle⟩

/-- Shield Marked: the Marked owner obstructs in both Floor and
non-Floor cases, so Obstruction, not Fits, not Eligible.
In the non-Floor case moreover v >= 2^35 * parent h0. -/
theorem shield_marked_obstruction
    (hmarked : ∀ v, Marked v → ∃ h, Owner h v ∧
      stock (parent h) ≤ stock v ∧ parent h ≤ 5 * v)
    (hshield : ∀ v, Shield v → stock v = 2 ^ 30 * v)
    (hfloor : ∀ h, Floor (parent h) → stock (parent h) = parent h)
    (hnonfloor : ∀ h, ¬ Floor (parent h) →
      stock (parent h) = 2 ^ 65 * parent h)
    (hfits : ∀ v, Fits v → ∀ h, Owner h v →
      2 ^ 30 * v < stock (parent h))
    (helig : ∀ v, Eligible v → Fits v ∧ AtStock v)
    (hobs : ∀ v, (∃ h, Owner h v ∧ stock (parent h) ≤ 2 ^ 30 * v) →
      Obstruction v)
    {v : ℕ} (hm : Marked v) (hs : Shield v) :
    Obstruction v ∧ ¬ Fits v ∧ ¬ Eligible v ∧
      ∃ h, Owner h v ∧ (Floor (parent h) ∨ 2 ^ 35 * parent h ≤ v) := by
  obtain ⟨h, hown, hle, hpar⟩ := hmarked v hm
  rw [hshield v hs] at hle
  have hcase : Floor (parent h) ∨ 2 ^ 35 * parent h ≤ v := by
    by_cases hf : Floor (parent h)
    · exact Or.inl hf
    · right
      rw [hnonfloor h hf] at hle
      have hfact : (2 : ℕ) ^ 65 * parent h = 2 ^ 30 * (2 ^ 35 * parent h) := by
        ring
      rw [hfact] at hle
      exact Nat.le_of_mul_le_mul_left hle (by positivity)
  have hstock_le : stock (parent h) ≤ 2 ^ 30 * v := hle
  refine ⟨obstruction_of_owner hobs hown hstock_le, ?_, ?_, h, hown, hcase⟩
  · intro hf
    have := hfits v hf h hown
    omega
  · intro he
    have := hfits v (helig v he).1 h hown
    omega

/-- Eligible Marked necessary conditions: unshielded, AtStock, and
every terminal owner is non-Floor with parent in (v / 2^35, 5v],
i.e. v < 2^35 * parent h and parent h <= 5 * v. -/
theorem eligible_marked_owner_window
    (hmarked : ∀ v, Marked v → ∃ h, Owner h v ∧
      stock (parent h) ≤ stock v ∧ parent h ≤ 5 * v)
    (hshield : ∀ v, Shield v → stock v = 2 ^ 30 * v)
    (hfloor : ∀ h, Floor (parent h) → stock (parent h) = parent h)
    (hnonfloor : ∀ h, ¬ Floor (parent h) →
      stock (parent h) = 2 ^ 65 * parent h)
    (hfits : ∀ v, Fits v → ∀ h, Owner h v →
      2 ^ 30 * v < stock (parent h))
    (helig : ∀ v, Eligible v → Fits v ∧ AtStock v)
    (hobs : ∀ v, (∃ h, Owner h v ∧ stock (parent h) ≤ 2 ^ 30 * v) →
      Obstruction v)
    (hpar_all : ∀ h v, Owner h v → parent h ≤ 5 * v)
    {v : ℕ} (hm : Marked v) (he : Eligible v) :
    ¬ Shield v ∧ AtStock v ∧
      ∀ h, Owner h v → ¬ Floor (parent h) ∧
        v < 2 ^ 35 * parent h ∧ parent h ≤ 5 * v := by
  obtain ⟨hfit, hat⟩ := helig v he
  refine ⟨?_, hat, ?_⟩
  · intro hs
    exact (shield_marked_obstruction hmarked hshield hfloor hnonfloor
      hfits helig hobs hm hs).2.2.1 he
  · intro h hown
    have hlt := hfits v hfit h hown
    have hpar := hpar_all h v hown
    have hnf : ¬ Floor (parent h) := by
      intro hf
      rw [hfloor h hf] at hlt
      omega
    refine ⟨hnf, ?_, hpar⟩
    rw [hnonfloor h hnf] at hlt
    by_contra hcon
    push_neg at hcon
    have hfact : (2 : ℕ) ^ 65 * parent h = 2 ^ 30 * (2 ^ 35 * parent h) := by
      ring
    rw [hfact] at hlt
    have hle : 2 ^ 30 * (2 ^ 35 * parent h) ≤ 2 ^ 30 * v := by
      exact Nat.mul_le_mul_left _ hcon
    omega

/-- One-owner obstruction certificate: a Floor owner, or an owner
with 2^35 * parent h <= v, obstructs (slice-4 shape-(C) use). -/
theorem obstruction_of_floor_or_small_owner
    (hfloor : ∀ h, Floor (parent h) → stock (parent h) = parent h)
    (hnonfloor : ∀ h, ¬ Floor (parent h) →
      stock (parent h) = 2 ^ 65 * parent h)
    (hobs : ∀ v, (∃ h, Owner h v ∧ stock (parent h) ≤ 2 ^ 30 * v) →
      Obstruction v)
    (hpar_all : ∀ h v, Owner h v → parent h ≤ 5 * v)
    {v h : ℕ} (hown : Owner h v)
    (hcase : Floor (parent h) ∨ 2 ^ 35 * parent h ≤ v) :
    Obstruction v := by
  apply obstruction_of_owner hobs hown
  rcases hcase with hf | hsmall
  · rw [hfloor h hf]
    have hpar := hpar_all h v hown
    omega
  · by_cases hf : Floor (parent h)
    · rw [hfloor h hf]
      have hpar := hpar_all h v hown
      omega
    · rw [hnonfloor h hf]
      have hfact : (2 : ℕ) ^ 65 * parent h = 2 ^ 30 * (2 ^ 35 * parent h) := by
        ring
      rw [hfact]
      exact Nat.mul_le_mul_left _ hsmall

variable {LowDonors Foot : ℕ → Prop}

/-- Floor-owner classification consequences: under the explicit
classification hypothesis (slice 4), a non-Floor owner avoids
LowDonors(parent h) and both progression branches; and both
progressions automatically satisfy h % 8 = 7. -/
theorem nonfloor_avoids_floor_branches
    (hclass : ∀ h, Floor (parent h) ↔ LowDonors (parent h) ∨
      (∃ t, h = 127 + 288 * t ∧ Foot (parent (226 + 512 * t))) ∨
      (∃ t, h = 1007 + 1728 * t ∧ LowDonors (parent (4775 + 8192 * t))))
    {h : ℕ} (hnf : ¬ Floor (parent h)) :
    ¬ LowDonors (parent h) ∧
      (∀ t, h = 127 + 288 * t → ¬ Foot (parent (226 + 512 * t))) ∧
      (∀ t, h = 1007 + 1728 * t →
        ¬ LowDonors (parent (4775 + 8192 * t))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hld
    exact hnf ((hclass h).2 (Or.inl hld))
  · intro t ht hfoot
    exact hnf ((hclass h).2 (Or.inr (Or.inl ⟨t, ht, hfoot⟩)))
  · intro t ht hld
    exact hnf ((hclass h).2 (Or.inr (Or.inr ⟨t, ht, hld⟩)))

theorem progression_one_mod_eight (t : ℕ) : (127 + 288 * t) % 8 = 7 := by
  omega

theorem progression_two_mod_eight (t : ℕ) : (1007 + 1728 * t) % 8 = 7 := by
  omega

/-- Parent arithmetic on the two progressions, under the explicit
parent formula parent h = 82 + 288 * h. -/
theorem parent_progression_one
    (hparent : ∀ h, parent h = 82 + 288 * h) (t : ℕ) :
    parent (127 + 288 * t) = 36658 + 82944 * t ∧
      parent (226 + 512 * t) = 65170 + 147456 * t := by
  constructor <;> rw [hparent] <;> ring

theorem parent_progression_two
    (hparent : ∀ h, parent h = 82 + 288 * h) (t : ℕ) :
    parent (1007 + 1728 * t) = 290098 + 497664 * t ∧
      parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
  constructor <;> rw [hparent] <;> ring

end ShieldMarkedOwnerWindow
