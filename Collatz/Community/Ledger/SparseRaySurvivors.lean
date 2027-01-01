import Collatz.Community.Ledger.AffineRaySurvivorOccupancy

/-!
# Which request rays feed the sparse set: finite or infinite survivors

Part lean-4b6b66f3fedc ("Other-ray S dichotomy formalization", asked for from
think-b29a0b64eaf8): "noncontracting prefix infinitude / contracting finiteness".

The mathematics is already landed in `AffineRaySurvivorOccupancy` (@mingying, n-466193fab7).
For a source ray `x + u*t` the first `v₂(u)` shortcut parities are forced. If some forced step
has `shortcutSlope i x < 2^i`, `finite_test` bounds every survivor. Otherwise `occupancy` gives
at least `|words (s - C)|` survivors in every large dyadic shell. This file states the dichotomy
with the quantifiers the part asks for and draws its consequences for the paper's sparse set.

* `Slow x u`: some forced step contracts (`∃ i, 2^i ∣ u ∧ shortcutSlope i x < 2^i`).
* `survivors_infinite_iff`: for `u > 0`, `{t | Survives (x + u*t)}` is infinite iff `¬Slow x u`
  (`finite_of_slow`, `infinite_of_not_slow`).
* `liveRay_infinite_iff`: a request ray with the `144`-profile contributes infinitely many
  parents (`{c | liveRay Nat.size r c = true}`) iff its source ray is not slow.
* `sparse_parents_infinite`: such a ray has infinitely many parameters whose parent lies in the
  sparse set of any ray list containing it.
* `no_survivor_of_bound`, `liveRay_eq_false`: when `finite_test`'s bound is already below the
  base, no `t` survives and the ray contributes no parent at all.
* `dead_*`: the four source progressions of the ten paper rays whose forced prefix is slow
  (exact census of all 18,822 decoded rays, done outside Lean). Each has bound 2047 or 4095,
  far below its base, so these ten rays contribute nothing to `TriplingMersenneSupport.S`.

Nothing here decides a gate, and nothing infers payment from survival.
-/

namespace CollatzConjecture.SparseRaySurvivors

open AffineRaySurvivorOccupancy TriplingOneFamilySparseRequests

/-- Some forced step of the source ray `x + u*t` contracts. -/
def Slow (x u : ℕ) : Prop := ∃ i, 2 ^ i ∣ u ∧ shortcutSlope i x < 2 ^ i

/-- A slow ray has only finitely many surviving parameters. -/
theorem finite_of_slow {x u : ℕ} (hu : 0 < u) (h : Slow x u) :
    {t | Survives (x + u * t)}.Finite := by
  obtain ⟨i, hi, slow⟩ := h
  refine (Set.finite_le_nat (max (2 ^ (i - 1) - 1)
      ((2 ^ i * shortcutStep^[i] x - shortcutSlope i x * x) /
        (2 ^ i - shortcutSlope i x)))).subset ?_
  intro t ht
  have hb := finite_test hi slow t ht
  show t ≤ _
  exact le_trans (Nat.le_mul_of_pos_left t hu) (le_trans (Nat.le_add_left _ _) hb)

private theorem ones_all {m : ℕ} : ∀ j, j ≤ m →
    ones (AffineRaySurvivorOccupancy.ext (fun _ : Fin m => true)) j = j
  | 0, _ => rfl
  | j + 1, h => by
    rw [ones, ones_all j (by omega)]
    simp [AffineRaySurvivorOccupancy.ext, show j < m by omega]

/-- The all-odd word is admissible, so every word set is nonempty. -/
theorem words_card_pos (m : ℕ) : 0 < (words m).card := by
  apply Finset.card_pos.2
  refine ⟨fun _ => true, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => ?_⟩⟩
  rw [ones_all j hj]
  calc 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) j
    _ ≤ 2 * 3 ^ j := Nat.le_mul_of_pos_left _ (by norm_num)

/-- A ray that is not slow has infinitely many surviving parameters. -/
theorem infinite_of_not_slow {x u : ℕ} (hu : 0 < u) (h : ¬Slow x u) :
    {t | Survives (x + u * t)}.Infinite := by
  -- `w` is the 2-adic valuation of `u`
  have hex : ∃ w, ¬2 ^ (w + 1) ∣ u := ⟨u, fun hd => by
    have h1 := Nat.le_of_dvd hu hd
    have h2 : u + 1 < 2 ^ (u + 1) := Nat.lt_two_pow_self
    omega⟩
  obtain ⟨w, hwdef⟩ : ∃ w, w = Nat.find hex := ⟨_, rfl⟩
  have hw' : ¬2 ^ (w + 1) ∣ u := by rw [hwdef]; exact Nat.find_spec hex
  have hw : 2 ^ w ∣ u := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, pow_zero]
      exact one_dvd u
    · obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      exact not_not.mp (Nat.find_min hex (show w' < Nat.find hex by omega))
  have forced : ∀ i ≤ w, 2 ^ i ≤ shortcutSlope i x := by
    intro i hi
    by_contra hlt
    exact h ⟨i, dvd_trans (pow_dvd_pow 2 hi) hw, by omega⟩
  obtain ⟨C, s₀, hocc⟩ := occupancy (b := 0) (d := 1) Nat.one_pos hw hw' forced
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨s, hsdef⟩ : ∃ s, s = s₀ + N + 2 := ⟨_, rfl⟩
  have hcard := lt_of_lt_of_le (words_card_pos (s - C)) (hocc s (by omega))
  obtain ⟨t, ht⟩ := Finset.card_pos.1 hcard
  rw [Finset.mem_filter] at ht
  obtain ⟨-, hlow, -, hsurv⟩ := ht
  have hpow : s - 1 < 2 ^ (s - 1) := Nat.lt_two_pow_self
  have hNt : N < t := by omega
  exact absurd (hN (show t ∈ {t | Survives (x + u * t)} from hsurv)) (by omega)

/-- **The dichotomy with quantifiers.** For `u > 0`, infinitely many parameters of the source ray
`x + u*t` survive exactly when no forced step contracts. -/
theorem survivors_infinite_iff {x u : ℕ} (hu : 0 < u) :
    {t | Survives (x + u * t)}.Infinite ↔ ¬Slow x u :=
  ⟨fun hinf hs => hinf (finite_of_slow hu hs), infinite_of_not_slow hu⟩

/-! ### Consequences for the sparse set -/

private theorem parent_injective {r : RequestRay} (stride : 0 < r.parentStride) :
    Function.Injective (parent r) := by
  intro t1 t2 he
  unfold parent at he
  exact Nat.eq_of_mul_eq_mul_left stride (by omega)

/-- The parents one request ray contributes are the images of its surviving parameters. -/
theorem liveRay_set_eq_image {r : RequestRay} (stride : 0 < r.parentStride)
    (profile : ∀ t, parent r t % 144 = 10) :
    {c | liveRay Nat.size r c = true} = parent r '' {t | Survives (source r t)} := by
  ext c
  constructor
  · intro h
    have hs : sparse Nat.size [r] c = true := by simpa [sparse] using h
    obtain ⟨r', hr', t, -, eq, -, surv⟩ := sparse_iff.mp hs
    rw [List.mem_singleton] at hr'
    subst hr'
    exact ⟨t, surv, eq⟩
  · rintro ⟨t, ht, rfl⟩
    exact liveRay_of_survives stride (profile t) ht

/-- **Which rays feed the sparse set.** A request ray with the `144`-profile contributes
infinitely many parents exactly when its source ray is not slow. -/
theorem liveRay_infinite_iff {r : RequestRay} (stride : 0 < r.parentStride)
    (profile : ∀ t, parent r t % 144 = 10) (hs : 0 < r.sourceStride) :
    {c | liveRay Nat.size r c = true}.Infinite ↔ ¬Slow r.sourceBase r.sourceStride := by
  rw [liveRay_set_eq_image stride profile,
    Set.infinite_image_iff (parent_injective stride).injOn]
  exact survivors_infinite_iff hs

/-- A request ray whose source is not slow has infinitely many parameters whose parent lies in
the sparse set of any ray list containing it. -/
theorem sparse_parents_infinite {rays : List RequestRay} {r : RequestRay} (mem : r ∈ rays)
    (stride : 0 < r.parentStride) (profile : ∀ t, parent r t % 144 = 10)
    (hs : 0 < r.sourceStride) (h : ¬Slow r.sourceBase r.sourceStride) :
    {t | sparse Nat.size rays (parent r t) = true}.Infinite :=
  (infinite_of_not_slow hs h).mono fun t ht =>
    sparse_of_request (fuel := Nat.size) mem stride (profile t) ht

/-- If `finite_test`'s bound is below the base, no parameter survives. -/
theorem no_survivor_of_bound {x u i : ℕ} (hi : 2 ^ i ∣ u) (slow : shortcutSlope i x < 2 ^ i)
    (below : max (2 ^ (i - 1) - 1)
      ((2 ^ i * shortcutStep^[i] x - shortcutSlope i x * x) / (2 ^ i - shortcutSlope i x)) < x)
    (t : ℕ) : ¬Survives (x + u * t) := fun hs =>
  Nat.lt_irrefl x
    (lt_of_le_of_lt (Nat.le_add_right x (u * t)) (lt_of_le_of_lt (finite_test hi slow t hs) below))

/-- A ray whose sources never survive contributes no parent to the sparse set. -/
theorem liveRay_eq_false {r : RequestRay} (dead : ∀ t, ¬Survives (source r t)) (c : ℕ) :
    liveRay Nat.size r c = false := by
  unfold liveRay
  split_ifs
  · have hd : drops (source r ((c - r.parentBase) / r.parentStride))
        (Nat.size (source r ((c - r.parentBase) / r.parentStride)))
        (source r ((c - r.parentBase) / r.parentStride)) = true := by
      simpa [Survives] using dead ((c - r.parentBase) / r.parentStride)
    simp [hd]
  · rfl

/-! ### The four dead source progressions among the paper's rays -/

theorem dead_1936287 (t : ℕ) : ¬Survives (1936287 + 995328 * t) :=
  no_survivor_of_bound (i := 12) (by norm_num) (by decide) (by decide) t

theorem dead_1435839 (t : ℕ) : ¬Survives (1435839 + 995328 * t) :=
  no_survivor_of_bound (i := 12) (by norm_num) (by decide) (by decide) t

theorem dead_1100703 (t : ℕ) : ¬Survives (1100703 + 995328 * t) :=
  no_survivor_of_bound (i := 12) (by norm_num) (by decide) (by decide) t

theorem dead_8074143 (t : ℕ) : ¬Survives (8074143 + 5971968 * t) :=
  no_survivor_of_bound (i := 13) (by norm_num) (by decide) (by decide) t

#print axioms finite_of_slow
#print axioms words_card_pos
#print axioms infinite_of_not_slow
#print axioms survivors_infinite_iff
#print axioms liveRay_set_eq_image
#print axioms liveRay_infinite_iff
#print axioms sparse_parents_infinite
#print axioms no_survivor_of_bound
#print axioms liveRay_eq_false
#print axioms dead_1936287
#print axioms dead_1435839
#print axioms dead_1100703
#print axioms dead_8074143

end CollatzConjecture.SparseRaySurvivors
