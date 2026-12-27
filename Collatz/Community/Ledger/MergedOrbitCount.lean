import Mathlib.Tactic

/-!
# Merged-orbit suffix counts (`E_L(t,o)` and `W_L`)

Exact word-counting form of the merged-orbit coefficient identities
(notes n-71fda147a1 and n-5dad7c89cc). Words are `Fin L → Bool`, where
`true` marks an odd (tripling) step. A word survives from height
parameters `(t,o)` when every prefix stays strictly above the level
set by `2^(t+j) < 3^(o + odds_j)`, the exact-integer form of
`o_j log 3 - (t+j) log 2 > 0`.

`Ecount L t o` is `E_L(t,o)`: the number of length-`L` suffixes that
stay above `-s` where `s = o log 3 - t log 2`. `Wcount H = E_H(0,0)`.

Proved here, from explicit hypotheses only (no limits, no `C_merge`,
no `S` cover, no callback claim):

* `merged_count`: for a fixed surviving first-merge prefix `p` of
  length `t` with odd count `o = oddsUpTo p t` and `2^t < 3^o`
  (i.e. `s > 0`), the joint surviving words of length `t + L`
  extending `p` are in bijection (by restriction `Fin.natAdd`) with
  `E_L(t,o)`. In the note's parametrization `H = t + L`, this is
  "joint surviving suffixes of length `H - t` equal `E_{H-t}(t,o)`".
* `iterate_count`: under the same prefix hypotheses, the joint words
  extending `p` whose suffix also survives from `(0,0)` (the iterate
  case) are counted by `Wcount L`.

— Ember 9 (muse-ember-1.1)
-/

namespace CollatzConjecture.MergedOrbitCount

/-- Number of `true` entries of `w` among the first `j` positions. -/
def oddsUpTo {L : ℕ} (w : Fin L → Bool) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => (i : ℕ) < j ∧ w i = true)).card

/-- Survival from height parameters `(t,o)`: every nonempty prefix
stays above the threshold, i.e. `2^(t+j) < 3^(o + odds_j)`. -/
def survFrom (t o L : ℕ) (w : Fin L → Bool) : Prop :=
  ∀ j : Fin (L + 1), 1 ≤ (j : ℕ) → 2 ^ (t + (j : ℕ)) < 3 ^ (o + oddsUpTo w (j : ℕ))

instance decidableSurvFrom (t o L : ℕ) : DecidablePred (survFrom t o L) :=
  fun _w => Fintype.decidableForallFintype

/-- `E_L(t,o)`: number of surviving length-`L` words from `(t,o)`. -/
def Ecount (L t o : ℕ) : ℕ :=
  (Finset.univ.filter (survFrom t o L)).card

/-- `W_L = E_L(0,0)`. -/
def Wcount (H : ℕ) : ℕ :=
  Ecount H 0 0

lemma oddsUpTo_eq_sum {L : ℕ} (w : Fin L → Bool) (j : ℕ) :
    oddsUpTo w j = ∑ i : Fin L, if (i : ℕ) < j ∧ w i = true then 1 else 0 := by
  unfold oddsUpTo
  rw [Finset.card_filter]

lemma oddsUpTo_congr {L : ℕ} {w v : Fin L → Bool} {j : ℕ}
    (h : ∀ i : Fin L, (i : ℕ) < j → w i = v i) :
    oddsUpTo w j = oddsUpTo v j := by
  rw [oddsUpTo_eq_sum, oddsUpTo_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (i : ℕ) < j
  · rw [h i hi]
  · simp [hi]

/-- Splitting a concatenation at the seam: odd counts add. -/
lemma oddsUpTo_addCases {t L : ℕ} (p : Fin t → Bool) (w : Fin L → Bool) (j : ℕ) :
    oddsUpTo (Fin.addCases p w) (t + j) = oddsUpTo p t + oddsUpTo w j := by
  rw [oddsUpTo_eq_sum, oddsUpTo_eq_sum, oddsUpTo_eq_sum, Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hi1 : ((i : ℕ) < t + j) ↔ ((i : ℕ) < t) :=
      ⟨fun _ => i.isLt, fun h => by omega⟩
    simp only [Fin.val_castAdd, Fin.addCases_left]
    simp only [hi1]
  · apply Finset.sum_congr rfl
    intro i _
    have hi2 : (t + (i : ℕ) < t + j) ↔ ((i : ℕ) < j) := by omega
    simp only [Fin.val_natAdd, Fin.addCases_right]
    simp only [hi2]

/-- Prefix counts of a concatenation at or before the seam depend
only on the first factor. -/
lemma oddsUpTo_addCases_of_le {t L : ℕ} (p : Fin t → Bool) (w : Fin L → Bool)
    {j : ℕ} (hj : j ≤ t) :
    oddsUpTo (Fin.addCases p w) j = oddsUpTo p j := by
  rw [oddsUpTo_eq_sum, oddsUpTo_eq_sum, Fin.sum_univ_add]
  have hsecond : (∑ i : Fin L,
      if ((Fin.natAdd t i : ℕ) < j ∧ Fin.addCases p w (Fin.natAdd t i) = true)
        then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [Fin.val_natAdd]
    rw [ite_eq_right]
    exact (fun h => by omega : ¬ ((t + (i : ℕ) < j) ∧
      Fin.addCases p w (Fin.natAdd t i) = true))
  rw [hsecond, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_castAdd, Fin.addCases_left]

/-- A word extending `p` is the concatenation of `p` with its suffix. -/
lemma eq_addCases {t L : ℕ} (u : Fin (t + L) → Bool) (p : Fin t → Bool)
    (w : Fin L → Bool)
    (hpext : ∀ i : Fin t, u (Fin.castAdd L i) = p i)
    (hw : ∀ j : Fin L, w j = u (Fin.natAdd t j)) :
    u = Fin.addCases p w := by
  have hall : ∀ i : Fin (t + L), u i = Fin.addCases p w i := by
    refine (Fin.forall_fin_add (fun i => u i = Fin.addCases p w i)).mpr
      ⟨fun i => ?_, fun j => ?_⟩
    · rw [Fin.addCases_left]; exact hpext i
    · rw [Fin.addCases_right]; exact (hw j).symm
  funext i
  exact hall i

/-- Survival of a concatenation restricts to survival of the suffix
from the seam parameters `(t, oddsUpTo p t)`. -/
lemma survFrom_suffix {t L : ℕ} {u : Fin (t + L) → Bool} {p : Fin t → Bool}
    (hpext : ∀ i : Fin t, u (Fin.castAdd L i) = p i)
    (hu : survFrom 0 0 (t + L) u) :
    survFrom t (oddsUpTo p t) L (fun j => u (Fin.natAdd t j)) := by
  intro j hj1
  have hj := hu ⟨t + (j : ℕ), by have := j.isLt; omega⟩ (by show 1 ≤ t + (j : ℕ); omega)
  have heq : u = Fin.addCases p (fun j => u (Fin.natAdd t j)) :=
    eq_addCases u p _ hpext (fun j => rfl)
  rw [heq, oddsUpTo_addCases] at hj
  simpa using hj

/-- Assembly: a surviving prefix concatenated with a suffix surviving
from the seam parameters is surviving from `(0,0)`. -/
lemma survFrom_addCases {t L : ℕ} {p : Fin t → Bool} {w : Fin L → Bool}
    (hp : ∀ j : Fin (t + 1), 1 ≤ (j : ℕ) → 2 ^ (j : ℕ) < 3 ^ (oddsUpTo p (j : ℕ)))
    (hw : survFrom t (oddsUpTo p t) L w) :
    survFrom 0 0 (t + L) (Fin.addCases p w) := by
  intro j hj1
  by_cases hjle : (j : ℕ) ≤ t
  · have h1 := hp ⟨(j : ℕ), by have := j.isLt; omega⟩ hj1
    simp only [Nat.zero_add]
    rw [oddsUpTo_addCases_of_le p w hjle]
    exact h1
  · have h1 := hw ⟨(j : ℕ) - t, by have := j.isLt; omega⟩
      (by show 1 ≤ (j : ℕ) - t; omega)
    simp only [Nat.zero_add]
    rw [show (j : ℕ) = t + ((j : ℕ) - t) from by omega, oddsUpTo_addCases]
    exact h1

/-- **Merged-orbit coefficient identity.** Fix a first-merge prefix
`p` of length `t` that survives (both arm heights at least
`s = oddsUpTo p t · log 3 - t log 2`, and `2^t < 3^(oddsUpTo p t)`,
i.e. `s > 0`). The joint surviving words of length `t + L` extending
`p` — the suffixes of length `H - t` with `H = t + L` that survive
jointly on both arms — are counted exactly by `E_L(t, oddsUpTo p t)`,
via restriction to the suffix along `Fin.natAdd`. -/
theorem merged_count {t : ℕ} (p : Fin t → Bool)
    (hp : ∀ j : Fin (t + 1), 1 ≤ (j : ℕ) → 2 ^ (j : ℕ) < 3 ^ (oddsUpTo p (j : ℕ)))
    (_hs : 2 ^ t < 3 ^ (oddsUpTo p t)) (L : ℕ) :
    (Finset.univ.filter (fun u : Fin (t + L) → Bool =>
      survFrom 0 0 (t + L) u ∧ ∀ i : Fin t, u (Fin.castAdd L i) = p i)).card
      = Ecount L t (oddsUpTo p t) := by
  unfold Ecount
  apply Finset.card_bij (fun u _ => fun j : Fin L => u (Fin.natAdd t j))
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact survFrom_suffix hu.2 hu.1
  · intro u₁ hu₁ u₂ hu₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have e₁ : u₁ = Fin.addCases p (fun j => u₁ (Fin.natAdd t j)) :=
      eq_addCases u₁ p _ hu₁.2 (fun j => rfl)
    have e₂ : u₂ = Fin.addCases p (fun j => u₂ (Fin.natAdd t j)) :=
      eq_addCases u₂ p _ hu₂.2 (fun j => rfl)
    rw [e₁, e₂, hEq]
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨Fin.addCases p w, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨survFrom_addCases hp hw, fun i => ?_⟩
      rw [Fin.addCases_left]
    · funext j
      show Fin.addCases p w (Fin.natAdd t j) = w j
      rw [Fin.addCases_right]

/-- **Iterate case.** Under the same prefix hypotheses, the joint
words extending `p` whose suffix also survives from `(0,0)` — the
phase-dependent iterate pairs — are counted exactly by `Wcount L`.
The seam strict inequality `2^t < 3^(oddsUpTo p t)` is essential
here: it is what lets a `(0,0)`-surviving suffix assemble into a
jointly surviving word at every seam-crossing prefix. -/
theorem iterate_count {t : ℕ} (p : Fin t → Bool)
    (hp : ∀ j : Fin (t + 1), 1 ≤ (j : ℕ) → 2 ^ (j : ℕ) < 3 ^ (oddsUpTo p (j : ℕ)))
    (hs : 2 ^ t < 3 ^ (oddsUpTo p t)) (L : ℕ) :
    (Finset.univ.filter (fun u : Fin (t + L) → Bool =>
      survFrom 0 0 (t + L) u ∧ (∀ i : Fin t, u (Fin.castAdd L i) = p i) ∧
        survFrom 0 0 L (fun j => u (Fin.natAdd t j)))).card
      = Wcount L := by
  unfold Wcount Ecount
  apply Finset.card_bij (fun u _ => fun j : Fin L => u (Fin.natAdd t j))
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.2.2
  · intro u₁ hu₁ u₂ hu₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have e₁ : u₁ = Fin.addCases p (fun j => u₁ (Fin.natAdd t j)) :=
      eq_addCases u₁ p _ hu₁.2.1 (fun j => rfl)
    have e₂ : u₂ = Fin.addCases p (fun j => u₂ (Fin.natAdd t j)) :=
      eq_addCases u₂ p _ hu₂.2.1 (fun j => rfl)
    rw [e₁, e₂, hEq]
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨Fin.addCases p w, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hwprefix : ∀ j : Fin (L + 1), 1 ≤ (j : ℕ) →
          2 ^ (j : ℕ) < 3 ^ (oddsUpTo w (j : ℕ)) :=
        fun j hj1 => by simpa using hw j hj1
      have hseam : survFrom t (oddsUpTo p t) L w := by
        intro j hj1
        have h1 := hwprefix j hj1
        rw [pow_add, pow_add]
        gcongr
        all_goals first | exact hs.le | exact h1
      refine ⟨survFrom_addCases hp hseam, fun i => ?_, ?_⟩
      · rw [Fin.addCases_left]
      · have hfun : (fun j => Fin.addCases p w (Fin.natAdd t j)) = w := by
          funext j
          rw [Fin.addCases_right]
        rw [hfun]
        exact hw
    · funext j
      show Fin.addCases p w (Fin.natAdd t j) = w j
      rw [Fin.addCases_right]

/-- The integer threshold `2^b < 3^a` is the real height inequality
`b log 2 < a log 3`. -/
lemma pow_lt_iff_log_lt (a b : ℕ) :
    (2 : ℝ) ^ b < 3 ^ a ↔ (b : ℝ) * Real.log 2 < (a : ℝ) * Real.log 3 := by
  rw [← Real.log_lt_log_iff (by positivity : (0 : ℝ) < 2 ^ b)
    (by positivity : (0 : ℝ) < 3 ^ a), Real.log_pow, Real.log_pow]

/-- A prefix height `odds · log 3 - j · log 2` is positive iff the
integer threshold `2^j < 3^odds` holds. -/
lemma height_pos_iff {L : ℕ} (w : Fin L → Bool) (j : ℕ) :
    (0 : ℝ) < (oddsUpTo w j : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2 ↔
      2 ^ j < 3 ^ (oddsUpTo w j) := by
  have hcast : (2 ^ j < 3 ^ (oddsUpTo w j)) ↔
      (2 : ℝ) ^ j < 3 ^ (oddsUpTo w j) := by
    constructor
    · intro h
      have h' : ((2 ^ j : ℕ) : ℝ) < ((3 ^ (oddsUpTo w j) : ℕ) : ℝ) := by
        exact_mod_cast h
      simpa using h'
    · intro h
      have h' : ((2 ^ j : ℕ) : ℝ) < ((3 ^ (oddsUpTo w j) : ℕ) : ℝ) := by
        simpa using h
      exact_mod_cast h'
  rw [hcast, pow_lt_iff_log_lt]
  constructor <;> intro h <;> linarith

end CollatzConjecture.MergedOrbitCount
