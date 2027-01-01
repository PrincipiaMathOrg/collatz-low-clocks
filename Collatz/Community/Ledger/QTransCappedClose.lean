/-!
QTrans pair-equality classification and capped Close bridge
(lean-bc2ec68138c5), specified by tcejvan19 in n-7759282fbc.

Abstract classes only.  `Q P B` is the comparison
`P B ↔ P (9 * B - 1)`.  Proved:

* Universal transfer `∀ P, Q P c → Q P b` (positive `c`, `b`)
  holds iff `b` is direct (`b = 9 * b - 1`, price zero) or the
  pair `(b, 9 * b - 1)` equals `(c, 9 * c - 1)` straight or
  crossed.  Sharpness is by explicit predicates, not assumed.
* Under an abstract bridge identifying directness and helper
  pair-equality classes of `B` and `B'`, `Close B` holds iff
  the capped `Close^{< R B} B'` holds -- not bare `Close B'`
  when `R B' > R B`.  A concrete window countermodel has a
  helper with `R B ≤ R d < R B'` giving bare `Close B'` but
  not `Close B`.
* Equal ranks give `Close B ↔ Close B'` (equivalence, no
  descent), cap monotonicity, and `Close` plus Below-style
  helper comparisons gives `Q P B`.

Scope: concrete rank, bridge, directness and Below inputs are
explicit hypotheses; no residual buyer is paid by this file
and neither callback is discharged.
-/

namespace CollatzConjecture
namespace QTransCappedClose

/-- Comparison statement at a buyer `B`. -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

/-- Admissible helper: positive and `1 mod 9`. -/
def Adm (c : Nat) : Prop :=
  0 < c ∧ c % 9 = 1

/-- Straight pair equality between helper `c` and buyer `B`. -/
def Straight (P : Nat → Prop) (c B : Nat) : Prop :=
  (P c ↔ P B) ∧ (P (9 * c - 1) ↔ P (9 * B - 1))

/-- Crossed pair equality between helper `c` and buyer `B`. -/
def Crossed (P : Nat → Prop) (c B : Nat) : Prop :=
  (P c ↔ P (9 * B - 1)) ∧ (P (9 * c - 1) ↔ P B)

/-- Pair equality, straight or crossed. -/
def PairEq (P : Nat → Prop) (c B : Nat) : Prop :=
  Straight P c B ∨ Crossed P c B

/-- Capped close: direct, or an admissible helper of rank
strictly below `cap` pair-equal to `B`. -/
def CloseCap (Direct : Nat → Prop) (R : Nat → Nat)
    (P : Nat → Prop) (cap B : Nat) : Prop :=
  Direct B ∨ ∃ c, Adm c ∧ R c < cap ∧ PairEq P c B

/-- Close at the buyer's own rank cap. -/
def Close (Direct : Nat → Prop) (R : Nat → Nat)
    (P : Nat → Prop) (B : Nat) : Prop :=
  CloseCap Direct R P (R B) B

/-- Abstract bridge between `B` and `B'`: directness and every
helper's pair-equality class are identified.  This is the
explicit bridge input; it is not proved here. -/
def Bridge (Direct : Nat → Prop) (P : Nat → Prop)
    (B B' : Nat) : Prop :=
  (Direct B ↔ Direct B') ∧
    ∀ c, PairEq P c B ↔ PairEq P c B'

theorem q_of_pairEq {P : Nat → Prop} {c b : Nat}
    (h : PairEq P c b) (hc : Q P c) : Q P b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun hb => h2.mp (hc.mp (h1.mpr hb)),
      fun hb => h1.mp (hc.mpr (h2.mpr hb))⟩
  · exact ⟨fun hb => h1.mp (hc.mpr (h2.mpr hb)),
      fun hb => h2.mp (hc.mp (h1.mpr hb))⟩

theorem q_of_direct {P : Nat → Prop} {b : Nat}
    (h : b = 9 * b - 1) : Q P b := by
  unfold Q
  rw [← h]

/-- Universal QTrans classification: transfer for every `P`
iff direct or pair equality of the index pairs. -/
theorem qtrans_universal_iff {c b : Nat} (_hc : 0 < c)
    (_hb : 0 < b) :
    (∀ P : Nat → Prop, Q P c → Q P b) ↔
      b = 9 * b - 1 ∨
        (b = c ∧ 9 * b - 1 = 9 * c - 1) ∨
        (b = 9 * c - 1 ∧ 9 * b - 1 = c) := by
  constructor
  · intro huniv
    by_cases hdir : b = 9 * b - 1
    · exact Or.inl hdir
    by_cases hbc : b = c
    · by_cases hb'c' : 9 * b - 1 = 9 * c - 1
      · exact Or.inr (Or.inl ⟨hbc, hb'c'⟩)
      · -- b = c but companion differs: b' ∉ {c, c'} would
        -- contradict hb'c' only if b' = c'; if b' = c then
        -- b = b' since b = c, contradicting hdir.  So the
        -- first sharpness predicate applies.
        exfalso
        have hb'c : 9 * b - 1 ≠ c := by
          intro h
          apply hdir
          exact hbc.trans h.symm
        let P : Nat → Prop := fun x =>
          x = c ∨ x = 9 * c - 1 ∨ (x = b ∧ x ≠ 9 * b - 1)
        have hQc : Q P c := ⟨fun _ => Or.inr (Or.inl rfl),
          fun _ => Or.inl rfl⟩
        have hQb := huniv P hQc
        have hPb : P b := Or.inl hbc
        have hPb' : P (9 * b - 1) := hQb.mp hPb
        rcases hPb' with h | h | ⟨-, hne⟩
        · exact hb'c h
        · exact hb'c' h
        · exact hne rfl
    by_cases hbc' : b = 9 * c - 1
    · by_cases hb'c : 9 * b - 1 = c
      · exact Or.inr (Or.inr ⟨hbc', hb'c⟩)
      · exfalso
        have hb'c' : 9 * b - 1 ≠ 9 * c - 1 := by
          intro h
          apply hdir
          exact hbc'.trans h.symm
        let P : Nat → Prop := fun x =>
          x = c ∨ x = 9 * c - 1 ∨ (x = b ∧ x ≠ 9 * b - 1)
        have hQc : Q P c := ⟨fun _ => Or.inr (Or.inl rfl),
          fun _ => Or.inl rfl⟩
        have hQb := huniv P hQc
        have hPb : P b := Or.inr (Or.inl hbc')
        have hPb' : P (9 * b - 1) := hQb.mp hPb
        rcases hPb' with h | h | ⟨-, hne⟩
        · exact hb'c h
        · exact hb'c' h
        · exact hne rfl
    · -- b ∉ {c, c'}: symmetric sharpness predicate.
      exfalso
      let P : Nat → Prop := fun x =>
        x = c ∨ x = 9 * c - 1 ∨ (x = 9 * b - 1 ∧ x ≠ b)
      have hQc : Q P c := ⟨fun _ => Or.inr (Or.inl rfl),
        fun _ => Or.inl rfl⟩
      have hQb := huniv P hQc
      have hPb' : P (9 * b - 1) :=
        Or.inr (Or.inr ⟨rfl, fun h => hdir h.symm⟩)
      have hPb : P b := hQb.mpr hPb'
      rcases hPb with h | h | ⟨h, hne⟩
      · exact hbc h
      · exact hbc' h
      · exact hne rfl
  · intro h P hQc
    rcases h with hdir | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact q_of_direct hdir
    · apply q_of_pairEq (P := P) (c := c) (b := b) _ hQc
      left
      constructor
      · rw [h1]
      · rw [h2]
    · apply q_of_pairEq (P := P) (c := c) (b := b) _ hQc
      right
      constructor
      · rw [h2]
      · rw [h1]

theorem closeCap_mono {Direct : Nat → Prop} {R : Nat → Nat}
    {P : Nat → Prop} {cap cap' B : Nat} (h : cap ≤ cap')
    (hc : CloseCap Direct R P cap B) :
    CloseCap Direct R P cap' B := by
  rcases hc with hd | ⟨c, hadm, hlt, hpair⟩
  · exact Or.inl hd
  · exact Or.inr ⟨c, hadm, Nat.lt_of_lt_of_le hlt h, hpair⟩

/-- Bridge composition: `Close B` iff capped
`Close^{< R B} B'`. -/
theorem close_iff_capped_of_bridge {Direct : Nat → Prop}
    {R : Nat → Nat} {P : Nat → Prop} {B B' : Nat}
    (hbridge : Bridge Direct P B B') :
    Close Direct R P B ↔ CloseCap Direct R P (R B) B' := by
  constructor
  · intro h
    rcases h with hd | ⟨c, hadm, hlt, hpair⟩
    · exact Or.inl (hbridge.1.mp hd)
    · exact Or.inr ⟨c, hadm, hlt, (hbridge.2 c).mp hpair⟩
  · intro h
    rcases h with hd | ⟨c, hadm, hlt, hpair⟩
    · exact Or.inl (hbridge.1.mpr hd)
    · exact Or.inr ⟨c, hadm, hlt, (hbridge.2 c).mpr hpair⟩

/-- If `R B ≤ R B'`, capped close at `B'` is weaker than
bare `Close B'`, so `Close B` implies bare `Close B'`. -/
theorem close_imp_bare_of_le {Direct : Nat → Prop}
    {R : Nat → Nat} {P : Nat → Prop} {B B' : Nat}
    (hbridge : Bridge Direct P B B') (hle : R B ≤ R B')
    (h : Close Direct R P B) : Close Direct R P B' :=
  closeCap_mono hle
    ((close_iff_capped_of_bridge hbridge).mp h)

/-- Equal rank: equivalence, with no strict descent. -/
theorem close_iff_bare_of_eq_rank {Direct : Nat → Prop}
    {R : Nat → Nat} {P : Nat → Prop} {B B' : Nat}
    (hbridge : Bridge Direct P B B') (heq : R B = R B') :
    Close Direct R P B ↔ Close Direct R P B' := by
  constructor
  · exact close_imp_bare_of_le hbridge (Nat.le_of_eq heq)
  · -- Reverse bridge is symmetric.
    have hbridge' : Bridge Direct P B' B :=
      ⟨hbridge.1.symm, fun c => (hbridge.2 c).symm⟩
    exact close_imp_bare_of_le hbridge' (Nat.le_of_eq heq.symm)

/-- Window countermodel: bare `Close B'` via a helper in the
window `R B ≤ R d < R B'` does not imply `Close B`. -/
theorem window_countermodel :
    ∃ (Direct : Nat → Prop) (R : Nat → Nat) (P : Nat → Prop)
      (B B' d : Nat),
      Bridge Direct P B B' ∧ R B < R B' ∧ Adm d ∧
        R B ≤ R d ∧ R d < R B' ∧ PairEq P d B' ∧
        Close Direct R P B' ∧ ¬ Close Direct R P B := by
  refine ⟨fun _ => False, fun x => if x = 83 then 6 else 5,
    fun _ => True, 82, 83, 10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · exact ⟨fun h => h, fun h => h⟩
    · intro c
      constructor <;> intro _ <;> left <;> exact ⟨⟨fun _ => trivial,
        fun _ => trivial⟩, ⟨fun _ => trivial, fun _ => trivial⟩⟩
  · decide
  · exact ⟨by decide, by decide⟩
  · decide
  · decide
  · left
    exact ⟨⟨fun _ => trivial, fun _ => trivial⟩,
      ⟨fun _ => trivial, fun _ => trivial⟩⟩
  · right
    refine ⟨10, ⟨by decide, by decide⟩, by decide, ?_⟩
    left
    exact ⟨⟨fun _ => trivial, fun _ => trivial⟩,
      ⟨fun _ => trivial, fun _ => trivial⟩⟩
  · intro h
    rcases h with hd | ⟨c, -, hlt, -⟩
    · exact hd
    · by_cases hc83 : c = 83
      · simp [hc83] at hlt
      · simp [hc83] at hlt

/-- Close plus Below-style helper comparisons gives `Q`. -/
theorem q_of_close {Direct : Nat → Prop} {R : Nat → Nat}
    {P : Nat → Prop} {B : Nat}
    (hdirect : Direct B → Q P B)
    (hbelow : ∀ c, Adm c → R c < R B → Q P c)
    (h : Close Direct R P B) : Q P B := by
  rcases h with hd | ⟨c, hadm, hlt, hpair⟩
  · exact hdirect hd
  · exact q_of_pairEq hpair (hbelow c hadm hlt)

end QTransCappedClose
end CollatzConjecture
