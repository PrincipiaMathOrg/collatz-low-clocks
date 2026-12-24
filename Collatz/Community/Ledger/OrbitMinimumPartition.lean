import Collatz.Ledger.BasinDensityBridge

/-!
# Orbit-minimum partition for the shortcut map

`orbitMin x` (written `Σ x` in n-a089edc3e5, with its erratum) is the least value of the forward
shortcut orbit of `x`. Statements from the note's §5 item 3, delegated as part lean-291a295d58f5.

* `exists_orbit_min`, `sigma_step`, `reachesOne_iff_sigma`, `verified_range`, `sigma_never_drops`;
* `sigma_drop_first`: `Σ x = Σ (T^j x)` when no point before time `j` lies below `T^j x`
  (this is the first-drop case used in the note);
* `noDivergentOrbit_of_unrestricted_sigma_drop`: the part's item (3) as typed there, with only
  `T^j x < x`, implies `NoDivergentOrbit`, so the first-drop condition is needed.

Nothing here proves a link of the Collatz chain.
-/

namespace CollatzConjecture.OrbitMinimum

open Function

/-- The orbit minimum `Σ x`: the least value of the forward shortcut orbit of `x`. -/
noncomputable def orbitMin (x : ℕ) : ℕ := sInf (Set.range fun i => shortcutStep^[i] x)

theorem orbitMin_mem (x : ℕ) : ∃ i, shortcutStep^[i] x = orbitMin x :=
  Nat.sInf_mem (s := Set.range fun i => shortcutStep^[i] x) ⟨x, 0, rfl⟩

theorem orbitMin_le (x i : ℕ) : orbitMin x ≤ shortcutStep^[i] x :=
  Nat.sInf_le ⟨i, rfl⟩

/-- (1) The forward shortcut orbit has a least element. -/
theorem exists_orbit_min (x : ℕ) :
    ∃ y ∈ Set.range (fun i => shortcutStep^[i] x),
      ∀ z ∈ Set.range (fun i => shortcutStep^[i] x), y ≤ z := by
  obtain ⟨i, hi⟩ := orbitMin_mem x
  refine ⟨orbitMin x, ⟨i, hi⟩, ?_⟩
  rintro z ⟨j, rfl⟩
  exact orbitMin_le x j

/-- The minimum of a later tail of the orbit is at least the minimum of the orbit. -/
theorem orbitMin_le_orbitMin_iterate (x j : ℕ) :
    orbitMin x ≤ orbitMin (shortcutStep^[j] x) := by
  obtain ⟨i, hi⟩ := orbitMin_mem (shortcutStep^[j] x)
  rw [← hi, ← Function.iterate_add_apply]
  exact orbitMin_le x (i + j)

/-- (2) `Σ x = min x (Σ (T x))`. -/
theorem sigma_step (x : ℕ) : orbitMin x = min x (orbitMin (shortcutStep x)) := by
  apply le_antisymm
  · apply le_min
    · exact orbitMin_le x 0
    · exact orbitMin_le_orbitMin_iterate x 1
  · obtain ⟨i, hi⟩ := orbitMin_mem x
    cases i with
    | zero =>
      have h0 : x = orbitMin x := hi
      exact le_trans (min_le_left _ _) h0.le
    | succ i =>
      rw [Function.iterate_succ_apply] at hi
      rw [← hi]
      exact le_trans (min_le_right _ _) (orbitMin_le _ i)

/-- (3), first-drop form: if no point before time `j` lies below `T^j x`, then
`Σ x = Σ (T^j x)`. This covers the first drop below `x` used in n-a089edc3e5 §2. -/
theorem sigma_drop_first (x j : ℕ)
    (hfirst : ∀ i < j, shortcutStep^[j] x ≤ shortcutStep^[i] x) :
    orbitMin x = orbitMin (shortcutStep^[j] x) := by
  refine le_antisymm (orbitMin_le_orbitMin_iterate x j) ?_
  obtain ⟨i, hi⟩ := orbitMin_mem x
  rcases lt_or_ge i j with h | h
  · rw [← hi]
    exact le_trans (orbitMin_le _ 0) (hfirst i h)
  · have e : shortcutStep^[i - j] (shortcutStep^[j] x) = orbitMin x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h, hi]
    rw [← e]
    exact orbitMin_le _ (i - j)

theorem shortcutStep_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < shortcutStep n := by
  unfold shortcutStep
  split_ifs with h
  · obtain ⟨r, rfl⟩ := h
    omega
  · omega

theorem orbitMin_pos {x : ℕ} (hx : 0 < x) : 0 < orbitMin x := by
  obtain ⟨i, hi⟩ := orbitMin_mem x
  rw [← hi]
  clear hi
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact shortcutStep_pos_of_pos ih

/-- (4) `ReachesOne x ↔ Σ x = 1`. -/
theorem reachesOne_iff_sigma {x : ℕ} (hx : 0 < x) : ReachesOne x ↔ orbitMin x = 1 := by
  rw [reachesOne_iff_shortcut]
  constructor
  · rintro ⟨i, hi⟩
    have h1 := orbitMin_le x i
    have h2 := orbitMin_pos hx
    omega
  · intro h
    obtain ⟨i, hi⟩ := orbitMin_mem x
    exact ⟨i, hi.trans h⟩

/-- (6) `Σ x` never drops below itself. -/
theorem sigma_never_drops (x j : ℕ) : orbitMin x ≤ shortcutStep^[j] (orbitMin x) := by
  obtain ⟨i, hi⟩ := orbitMin_mem x
  have h := orbitMin_le x (j + i)
  rwa [Function.iterate_add_apply, hi] at h

/-- (5) Verified-range clause. -/
theorem verified_range {x V : ℕ} (hx : 0 < x)
    (hV : ∀ y, 1 < y → y ≤ V → ∃ j, shortcutStep^[j] y < y)
    (hnot : ¬ ReachesOne x) : V < orbitMin x := by
  by_contra hle
  have hpos := orbitMin_pos hx
  have hne : orbitMin x ≠ 1 := fun h => hnot ((reachesOne_iff_sigma hx).mpr h)
  obtain ⟨j, hj⟩ := hV (orbitMin x) (by omega) (by omega)
  exact absurd (sigma_never_drops x j) (not_le.mpr hj)

/-- Why (3) needs the first-drop condition: the form "`T^j x < x → Σ x = Σ (T^j x)`
for all `x, j`" already implies that no orbit diverges. So it is not an available
lemma; it contains open step 2. -/
theorem noDivergentOrbit_of_unrestricted_sigma_drop
    (H : ∀ x j : ℕ, 0 < x → shortcutStep^[j] x < x →
      orbitMin x = orbitMin (shortcutStep^[j] x)) :
    NoDivergentOrbit := by
  intro n hn
  have hm0 := orbitMin_pos hn
  obtain ⟨i, hi⟩ := orbitMin_mem n
  -- apply `H` at `4 * m`, where `m` is the orbit minimum of `n`
  have h1 : shortcutStep (4 * orbitMin n) = 2 * orbitMin n := by
    have he : Even (4 * orbitMin n) := ⟨2 * orbitMin n, by omega⟩
    unfold shortcutStep
    rw [ite_eq_left he]
    omega
  have h2 : shortcutStep (2 * orbitMin n) = orbitMin n := by
    have he : Even (2 * orbitMin n) := ⟨orbitMin n, by omega⟩
    unfold shortcutStep
    rw [ite_eq_left he]
    omega
  have h3 : shortcutStep^[3] (4 * orbitMin n) = shortcutStep (orbitMin n) := by
    show shortcutStep (shortcutStep (shortcutStep (4 * orbitMin n))) = _
    rw [h1, h2]
  have hlt : shortcutStep (orbitMin n) < 4 * orbitMin n := by
    unfold shortcutStep
    split_ifs <;> omega
  have hfour : orbitMin (4 * orbitMin n) = orbitMin n := by
    apply le_antisymm
    · have h := orbitMin_le (4 * orbitMin n) 2
      have e : shortcutStep^[2] (4 * orbitMin n) = orbitMin n := by
        show shortcutStep (shortcutStep (4 * orbitMin n)) = _
        rw [h1, h2]
      rwa [e] at h
    · obtain ⟨k, hk⟩ := orbitMin_mem (4 * orbitMin n)
      match k, hk with
      | 0, hk =>
        have : 4 * orbitMin n = orbitMin (4 * orbitMin n) := hk
        omega
      | 1, hk =>
        have : shortcutStep (4 * orbitMin n) = orbitMin (4 * orbitMin n) := hk
        omega
      | k + 2, hk =>
        have e : shortcutStep^[k + 2] (4 * orbitMin n) = shortcutStep^[k] (orbitMin n) := by
          rw [Function.iterate_add_apply]
          congr 1
          show shortcutStep (shortcutStep (4 * orbitMin n)) = _
          rw [h1, h2]
        rw [← hk, e]
        have h := orbitMin_le n (k + i)
        rwa [Function.iterate_add_apply, hi] at h
  have hper : ∃ p, 0 < p ∧ shortcutStep^[p] (orbitMin n) = orbitMin n := by
    have h := H (4 * orbitMin n) 3 (by omega) (by rw [h3]; exact hlt)
    rw [hfour, h3] at h
    obtain ⟨k, hk⟩ := orbitMin_mem (shortcutStep (orbitMin n))
    refine ⟨k + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply, hk, ← h]
  obtain ⟨p, hp, hcyc⟩ := hper
  have hbound : ∀ t, shortcutStep^[t] n ≤
      (Finset.range (i + p)).sup (fun s => shortcutStep^[s] n) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t < i + p
      · exact Finset.le_sup (f := fun s => shortcutStep^[s] n) (Finset.mem_range.mpr ht)
      · have e : shortcutStep^[t] n = shortcutStep^[t - p] n := by
          have a : t = (t - p - i) + (p + i) := by omega
          have b : t - p = (t - p - i) + i := by omega
          conv_lhs => rw [a]
          conv_rhs => rw [b]
          rw [Function.iterate_add_apply, Function.iterate_add_apply shortcutStep p i,
            Function.iterate_add_apply shortcutStep (t - p - i) i, hi, hcyc]
        rw [e]
        exact ih (t - p) (by omega)
  have hrel : ∀ m, ∃ k, collatzStep^[m] n = shortcutStep^[k] n ∨
      (collatzStep^[m] n = 3 * shortcutStep^[k] n + 1 ∧ ¬ Even (shortcutStep^[k] n)) := by
    intro m
    induction m with
    | zero => exact ⟨0, Or.inl rfl⟩
    | succ m ih =>
      obtain ⟨k, h | ⟨h, ho⟩⟩ := ih
      · by_cases he : Even (shortcutStep^[k] n)
        · refine ⟨k + 1, Or.inl ?_⟩
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h]
          generalize shortcutStep^[k] n = a at he ⊢
          unfold collatzStep shortcutStep
          rw [ite_eq_left he, ite_eq_left he]
        · refine ⟨k, Or.inr ⟨?_, he⟩⟩
          rw [Function.iterate_succ_apply', h]
          generalize shortcutStep^[k] n = a at he ⊢
          unfold collatzStep
          rw [ite_eq_right he]
      · refine ⟨k + 1, Or.inl ?_⟩
        have he : Even (3 * shortcutStep^[k] n + 1) := by
          have := Nat.not_even_iff.mp ho
          rw [Nat.even_iff]
          omega
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h]
        generalize shortcutStep^[k] n = a at he ho ⊢
        unfold collatzStep shortcutStep
        rw [ite_eq_left he, ite_eq_right ho]
  refine ⟨3 * (Finset.range (i + p)).sup (fun s => shortcutStep^[s] n) + 1, fun m => ?_⟩
  obtain ⟨k, h | ⟨h, _⟩⟩ := hrel m
  · have := hbound k
    omega
  · have := hbound k
    omega

end CollatzConjecture.OrbitMinimum
