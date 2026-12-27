import Mathlib

/-!
# Exact maxdiff DP certificate: tau32 length ≥ 216, tau36 length ≥ 242

Source note n-74396faac3 (part lean-77345da11ff7).

Model: shortcut word of length `L` with `k` odd letters.  Writing
`T^L(a) = (3^k * a + c) / 2^L`, put `o = c / 3^k`.  Building the word
forward, an odd step at position `j` with `k` odd letters so far adds
`2^j / 3^(k+1)` to `o`; an even step leaves `o` unchanged and is
*staying* only when `3^k ≥ 2^(j+1)`.  `Reachable L k o` is exactly the
set of `o` values of staying words.  A pair `(a, a + tau)` merging at
length `L` with the same `k` has `o - o' = tau`, so `tau` is bounded by
the o-range width `maxdiff L = max_k (Vmax L k - Vmin L k)`.

The DP is stored scaled by `3^k`: entry `(lo, hi)` at `(L, k)` means
`Vmin L k = lo / 3^k`, `Vmax L k = hi / 3^k`.  Odd step:
`(lo, hi) ↦ (3*lo + 2^j, 3*hi + 2^j)` at `k+1`.  Exact values
(replayed in exact rational arithmetic before submission):
`maxdiff 215 = 31.99728251… < 32`, `maxdiff 241 = 35.88874498… < 36`.
-/

namespace TauMaxdiff

/-- Combine two candidate o-ranges (scaled integer endpoints). -/
def combine : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none, y => y
  | x, none => x
  | some (a, b), some (c, d) => some (min a c, max b d)

theorem combine_left {y : Option (ℕ × ℕ)} {a b : ℕ} :
    ∃ lo hi : ℕ, combine (some (a, b)) y = some (lo, hi) ∧ lo ≤ a ∧ b ≤ hi := by
  cases y with
  | none => exact ⟨a, b, rfl, le_rfl, le_rfl⟩
  | some p =>
    obtain ⟨c, d⟩ := p
    exact ⟨min a c, max b d, rfl, min_le_left _ _, le_max_left _ _⟩

theorem combine_right {x : Option (ℕ × ℕ)} {a b : ℕ} :
    ∃ lo hi : ℕ, combine x (some (a, b)) = some (lo, hi) ∧ lo ≤ a ∧ b ≤ hi := by
  cases x with
  | none => exact ⟨a, b, rfl, le_rfl, le_rfl⟩
  | some p =>
    obtain ⟨c, d⟩ := p
    exact ⟨min c a, max d b, rfl, min_le_right _ _, le_max_right _ _⟩

/-- Row entry at index `k` (`none` if unreachable or out of range). -/
def entryOf (l : List (Option (ℕ × ℕ))) (k : ℕ) : Option (ℕ × ℕ) :=
  (l[k]?).join

theorem entryOf_some_length {l : List (Option (ℕ × ℕ))} {k lo hi : ℕ}
    (h : entryOf l k = some (lo, hi)) : k < l.length := by
  by_contra hk
  push_neg at hk
  have : l[k]? = none := List.getElem?_eq_none_iff.mpr hk
  simp [entryOf, this] at h

/-- Odd-step candidate at `(j+1, k)` from the row `l = dp j`. -/
def oddCand (j : ℕ) (l : List (Option (ℕ × ℕ))) : ℕ → Option (ℕ × ℕ)
  | 0 => none
  | k + 1 => (entryOf l k).map (fun p => (3 * p.1 + 2 ^ j, 3 * p.2 + 2 ^ j))

/-- Candidate scaled range at `(j+1, k)` from the row `l = dp j`. -/
def cand (j : ℕ) (l : List (Option (ℕ × ℕ))) (k : ℕ) : Option (ℕ × ℕ) :=
  combine
    (if 2 ^ (j + 1) ≤ 3 ^ k then entryOf l k else none)
    (oddCand j l k)

/-- DP row at length `L`, indexed by odd count `k`, scaled by `3^k`. -/
def dp : ℕ → List (Option (ℕ × ℕ))
  | 0 => [some (0, 0)]
  | j + 1 => (List.range ((dp j).length + 1)).map (cand j (dp j))

theorem length_dp (L : ℕ) : (dp L).length = L + 1 := by
  induction L with
  | zero => rfl
  | succ j ih => simp [dp, ih]

theorem dp_succ_entry {j k : ℕ} (hk : k < j + 2) :
    entryOf (dp (j + 1)) k = cand j (dp j) k := by
  simp [entryOf, dp, length_dp, hk]

/-- Lower o endpoint at `(L, k)` (0 if unreachable). -/
def Vmin (L k : ℕ) : ℚ :=
  match entryOf (dp L) k with
  | some p => (p.1 : ℚ) / 3 ^ k
  | none => 0

/-- Upper o endpoint at `(L, k)` (0 if unreachable). -/
def Vmax (L k : ℕ) : ℚ :=
  match entryOf (dp L) k with
  | some p => (p.2 : ℚ) / 3 ^ k
  | none => 0

/-- o-range width at `(L, k)`. -/
def diff (L k : ℕ) : ℚ := Vmax L k - Vmin L k

/-- `maxdiff L = max_k (Vmax L k - Vmin L k)`. -/
def maxdiff (L : ℕ) : ℚ :=
  ((List.range (L + 1)).map (diff L)).foldr max 0

/-- Staying-word o values: even step allowed iff `3^k ≥ 2^(j+1)`,
odd step at `(j, k)` adds `2^j / 3^(k+1)`. -/
inductive Reachable : ℕ → ℕ → ℚ → Prop
  | base : Reachable 0 0 0
  | even {j k : ℕ} {o : ℚ} : Reachable j k o → 2 ^ (j + 1) ≤ 3 ^ k →
      Reachable (j + 1) k o
  | odd {j k : ℕ} {o : ℚ} : Reachable j k o →
      Reachable (j + 1) (k + 1) (o + 2 ^ j / 3 ^ (k + 1))

theorem reachable_entry {L k : ℕ} {o : ℚ} (h : Reachable L k o) :
    ∃ lo hi : ℕ, entryOf (dp L) k = some (lo, hi) ∧
      (lo : ℚ) / 3 ^ k ≤ o ∧ o ≤ (hi : ℚ) / 3 ^ k := by
  induction h with
  | base => exact ⟨0, 0, rfl, by simp, by simp⟩
  | @even j k o _ hstay ih =>
    obtain ⟨lo, hi, hentry, hlo, hhi⟩ := ih
    have hk : k < j + 1 := by
      have hk := entryOf_some_length hentry
      rwa [length_dp] at hk
    obtain ⟨lo', hi', hcand, hlo', hhi'⟩ :=
      combine_left (y := oddCand j (dp j) k) (a := lo) (b := hi)
    refine ⟨lo', hi', ?_, ?_, ?_⟩
    · rw [dp_succ_entry (by omega)]
      have : cand j (dp j) k = some (lo', hi') := by
        unfold cand
        rw [if_pos hstay, hentry]
        exact hcand
      rw [this]
    · have h3 : (0 : ℚ) < 3 ^ k := by positivity
      calc (lo' : ℚ) / 3 ^ k ≤ (lo : ℚ) / 3 ^ k := by
            apply div_le_div_of_nonneg_right _ h3.le
            exact_mod_cast hlo'
        _ ≤ o := hlo
    · have h3 : (0 : ℚ) < 3 ^ k := by positivity
      calc o ≤ (hi : ℚ) / 3 ^ k := hhi
        _ ≤ (hi' : ℚ) / 3 ^ k := by
            apply div_le_div_of_nonneg_right _ h3.le
            exact_mod_cast hhi'
  | @odd j k o _ ih =>
    obtain ⟨lo, hi, hentry, hlo, hhi⟩ := ih
    have hk : k < j + 1 := by
      have hk := entryOf_some_length hentry
      rwa [length_dp] at hk
    obtain ⟨lo', hi', hcand, hlo', hhi'⟩ :=
      combine_right (x := if 2 ^ (j + 1) ≤ 3 ^ (k + 1) then entryOf (dp j) (k + 1) else none)
        (a := 3 * lo + 2 ^ j) (b := 3 * hi + 2 ^ j)
    refine ⟨lo', hi', ?_, ?_, ?_⟩
    · rw [dp_succ_entry (by omega)]
      have : cand j (dp j) (k + 1) = some (lo', hi') := by
        unfold cand oddCand
        simp only [hentry, Option.map_some]
        exact hcand
      rw [this]
    · have h3 : (0 : ℚ) < 3 ^ (k + 1) := by positivity
      have h3k : (0 : ℚ) < 3 ^ k := by positivity
      have key : ((3 * lo + 2 ^ j : ℕ) : ℚ) / 3 ^ (k + 1)
          = (lo : ℚ) / 3 ^ k + 2 ^ j / 3 ^ (k + 1) := by
        push_cast
        field_simp
        ring
      calc (lo' : ℚ) / 3 ^ (k + 1)
          ≤ ((3 * lo + 2 ^ j : ℕ) : ℚ) / 3 ^ (k + 1) := by
            apply div_le_div_of_nonneg_right _ h3.le
            exact_mod_cast hlo'
        _ = (lo : ℚ) / 3 ^ k + 2 ^ j / 3 ^ (k + 1) := key
        _ ≤ o + 2 ^ j / 3 ^ (k + 1) := by linarith
    · have h3 : (0 : ℚ) < 3 ^ (k + 1) := by positivity
      have key : ((3 * hi + 2 ^ j : ℕ) : ℚ) / 3 ^ (k + 1)
          = (hi : ℚ) / 3 ^ k + 2 ^ j / 3 ^ (k + 1) := by
        push_cast
        field_simp
        ring
      calc o + 2 ^ j / 3 ^ (k + 1)
          ≤ (hi : ℚ) / 3 ^ k + 2 ^ j / 3 ^ (k + 1) := by linarith
        _ = ((3 * hi + 2 ^ j : ℕ) : ℚ) / 3 ^ (k + 1) := key.symm
        _ ≤ (hi' : ℚ) / 3 ^ (k + 1) := by
            apply div_le_div_of_nonneg_right _ h3.le
            exact_mod_cast hhi'

theorem reachable_bounds {L k : ℕ} {o : ℚ} (h : Reachable L k o) :
    Vmin L k ≤ o ∧ o ≤ Vmax L k := by
  obtain ⟨lo, hi, hentry, hlo, hhi⟩ := reachable_entry h
  simp [Vmin, Vmax, hentry, hlo, hhi]

theorem le_foldr_max {l : List ℚ} {x : ℚ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

theorem foldr_max_lt {l : List ℚ} {T : ℚ} (hT : 0 < T)
    (hl : ∀ x ∈ l, x < T) : l.foldr max 0 < T := by
  induction l with
  | nil => simpa using hT
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_lt (hl a (by simp)) (ih (fun x hx => hl x (by simp [hx])))

theorem foldr_max_le {l : List ℚ} {T : ℚ} (hT : 0 ≤ T)
    (hl : ∀ x ∈ l, x ≤ T) : l.foldr max 0 ≤ T := by
  induction l with
  | nil => simpa using hT
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (hl a (by simp)) (ih (fun x hx => hl x (by simp [hx])))

theorem diff_le_maxdiff {L k : ℕ} (hk : k ≤ L) : diff L k ≤ maxdiff L := by
  apply le_foldr_max
  simp only [List.mem_map, List.mem_range]
  exact ⟨k, by omega, rfl⟩

theorem reachable_diff_le_maxdiff {L k : ℕ} {o o' : ℚ}
    (h : Reachable L k o) (h' : Reachable L k o') :
    o - o' ≤ maxdiff L := by
  obtain ⟨lo, hi, hentry, -, hhi⟩ := reachable_entry h
  obtain ⟨lo', hi', hentry', hlo', -⟩ := reachable_entry h'
  rw [hentry] at hentry'
  simp only [Option.some.injEq, Prod.mk.injEq] at hentry'
  obtain ⟨rfl, rfl⟩ := hentry'
  have hkk : k ≤ L := by
    have hk := entryOf_some_length hentry
    rw [length_dp] at hk
    omega
  have h1 : o - o' ≤ diff L k := by
    simp [diff, Vmin, Vmax, hentry]
    linarith
  exact le_trans h1 (diff_le_maxdiff hkk)

/-- Integer certificate check: every scaled width at length `L` is `< T`. -/
def check (L T : ℕ) : Bool :=
  let l := dp L
  (List.range l.length).all (fun k =>
    match entryOf l k with
    | some (lo, hi) => hi < lo + T * 3 ^ k
    | none => true)

theorem check_entry {L T k lo hi : ℕ} (hcheck : check L T = true)
    (hentry : entryOf (dp L) k = some (lo, hi)) : hi < lo + T * 3 ^ k := by
  have hk : k < (dp L).length := entryOf_some_length hentry
  have hcheck' : (List.range (dp L).length).all (fun k =>
      match entryOf (dp L) k with
      | some (lo, hi) => hi < lo + T * 3 ^ k
      | none => true) = true := hcheck
  have hall := List.all_eq_true.mp hcheck'
  have := hall k (List.mem_range.mpr hk)
  simp [hentry] at this
  exact this

theorem diff_lt_of_check {L T k : ℕ} (hcheck : check L T = true)
    (hT : 0 < T) : diff L k < T := by
  cases hentry : entryOf (dp L) k with
  | none =>
    simp [diff, Vmin, Vmax, hentry]
    exact_mod_cast hT
  | some p =>
    obtain ⟨lo, hi⟩ := p
    have hlt := check_entry hcheck hentry
    have h3 : (0 : ℚ) < 3 ^ k := by positivity
    simp only [diff, Vmin, Vmax, hentry]
    rw [div_sub_div_same, div_lt_iff₀ h3]
    have : (hi : ℚ) - lo < T * 3 ^ k := by
      have hcast : (hi : ℚ) < lo + T * 3 ^ k := by exact_mod_cast hlt
      push_cast at hcast ⊢
      linarith
    calc (hi : ℚ) - lo < T * 3 ^ k := this
      _ = T * 3 ^ k := by ring

theorem maxdiff_lt_of_check {L T : ℕ} (hcheck : check L T = true)
    (hT : 0 < T) : maxdiff L < T := by
  apply foldr_max_lt (by exact_mod_cast hT)
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨k, -, rfl⟩ := hx
  exact diff_lt_of_check hcheck hT

theorem combine_lo_le_hi {x y : Option (ℕ × ℕ)}
    (hx : ∀ a b, x = some (a, b) → a ≤ b)
    (hy : ∀ a b, y = some (a, b) → a ≤ b) :
    ∀ a b, combine x y = some (a, b) → a ≤ b := by
  cases x with
  | none => intro a b h; exact hy a b h
  | some p =>
    obtain ⟨a₀, b₀⟩ := p
    cases y with
    | none => intro a b h; exact hx a b h
    | some q =>
      obtain ⟨c₀, d₀⟩ := q
      intro a b h
      simp [combine] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 := hx a₀ b₀ rfl
      have h2 := hy c₀ d₀ rfl
      omega

theorem dp_lo_le_hi (L : ℕ) : ∀ k lo hi, entryOf (dp L) k = some (lo, hi) → lo ≤ hi := by
  induction L with
  | zero =>
    intro k lo hi h
    cases k with
    | zero => simp [entryOf, dp] at h; omega
    | succ k => simp [entryOf, dp] at h
  | succ j ih =>
    intro k lo hi h
    by_cases hk : k < j + 2
    · rw [dp_succ_entry hk] at h
      have hcand : cand j (dp j) k = some (lo, hi) := h
      unfold cand at hcand
      apply combine_lo_le_hi _ _ lo hi hcand
      · intro a b hab
        by_cases hstay : 2 ^ (j + 1) ≤ 3 ^ k
        · rw [if_pos hstay] at hab
          exact ih k a b hab
        · rw [if_neg hstay] at hab
          simp at hab
      · intro a b hab
        cases k with
        | zero => simp [oddCand] at hab
        | succ k =>
          simp only [oddCand, Option.map_eq_some_iff] at hab
          obtain ⟨⟨a₀, b₀⟩, hentry, hab⟩ := hab
          have hle := ih k a₀ b₀ hentry
          simp at hab
          omega
    · have hklen : (dp (j + 1)).length ≤ k := by
        rw [length_dp]; omega
      have : entryOf (dp (j + 1)) k = none := by
        simp [entryOf, List.getElem?_eq_none_iff.mpr hklen]
      rw [this] at h
      simp at h

theorem diff_nonneg (L k : ℕ) : 0 ≤ diff L k := by
  cases hentry : entryOf (dp L) k with
  | none => simp [diff, Vmin, Vmax, hentry]
  | some p =>
    obtain ⟨lo, hi⟩ := p
    have hle := dp_lo_le_hi L k lo hi hentry
    have h3 : (0 : ℚ) < 3 ^ k := by positivity
    simp only [diff, Vmin, Vmax, hentry, sub_nonneg]
    apply div_le_div_of_nonneg_right _ h3.le
    exact_mod_cast hle

theorem foldr_max_nonneg (l : List ℚ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact le_trans ih (le_max_right _ _)

theorem maxdiff_nonneg (L : ℕ) : 0 ≤ maxdiff L :=
  foldr_max_nonneg _

/-- Widths grow under odd extension, so `maxdiff` is monotone. -/
theorem diff_le_diff_succ {L k : ℕ} : diff L k ≤ diff (L + 1) (k + 1) := by
  cases hentry : entryOf (dp L) k with
  | none =>
    have : diff L k = 0 := by simp [diff, Vmin, Vmax, hentry]
    rw [this]
    exact diff_nonneg _ _
  | some p =>
    obtain ⟨lo, hi⟩ := p
    have hk : k ≤ L := by
      have hk := entryOf_some_length hentry
      rw [length_dp] at hk
      omega
    obtain ⟨lo', hi', hcand, hlo', hhi'⟩ :=
      combine_right (x := if 2 ^ (L + 1) ≤ 3 ^ (k + 1) then entryOf (dp L) (k + 1) else none)
        (a := 3 * lo + 2 ^ L) (b := 3 * hi + 2 ^ L)
    have hsucc : entryOf (dp (L + 1)) (k + 1) = some (lo', hi') := by
      rw [dp_succ_entry (by omega)]
      have : cand L (dp L) (k + 1) = some (lo', hi') := by
        unfold cand oddCand
        simp only [hentry, Option.map_some]
        exact hcand
      rw [this]
    have h3 : (0 : ℚ) < 3 ^ (k + 1) := by positivity
    have h3k : (0 : ℚ) < 3 ^ k := by positivity
    simp only [diff, Vmin, Vmax, hentry, hsucc]
    rw [div_sub_div_same, div_sub_div_same]
    rw [div_le_div_iff₀ h3k h3]
    have hcast : ((hi : ℚ) - lo) * 3 ^ (k + 1)
        ≤ ((hi' : ℚ) - lo') * 3 ^ k := by
      have h1 : (3 * hi + 2 ^ L : ℕ) ≤ hi' := hhi'
      have h2 : lo' ≤ 3 * lo + 2 ^ L := hlo'
      have hpow : (3 : ℚ) ^ (k + 1) = 3 * 3 ^ k := by ring
      rw [hpow]
      have h1' : ((3 * hi + 2 ^ L : ℕ) : ℚ) ≤ hi' := by exact_mod_cast h1
      have h2' : (lo' : ℚ) ≤ ((3 * lo + 2 ^ L : ℕ) : ℚ) := by exact_mod_cast h2
      push_cast at h1' h2'
      have hdiff : 3 * (hi : ℚ) - 3 * lo ≤ hi' - lo' := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hdiff h3k.le]
    exact hcast

theorem maxdiff_mono_succ (L : ℕ) : maxdiff L ≤ maxdiff (L + 1) := by
  apply foldr_max_le (maxdiff_nonneg (L + 1))
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  exact le_trans diff_le_diff_succ (diff_le_maxdiff (by omega))

theorem maxdiff_mono {L M : ℕ} (h : L ≤ M) : maxdiff L ≤ maxdiff M := by
  induction M with
  | zero =>
    have : L = 0 := by omega
    subst this
    exact le_rfl
  | succ M ih =>
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · exact le_trans (ih (by omega)) (maxdiff_mono_succ M)
    · subst heq
      exact le_rfl

set_option maxHeartbeats 6400000 in
theorem check215 : check 215 32 = true := by decide +kernel

set_option maxHeartbeats 6400000 in
theorem check241 : check 241 36 = true := by decide +kernel

theorem maxdiff215_lt : maxdiff 215 < 32 :=
  maxdiff_lt_of_check check215 (by norm_num)

theorem maxdiff241_lt : maxdiff 241 < 36 :=
  maxdiff_lt_of_check check241 (by norm_num)

/-- First merging length for `tau = 32` is at least 216. -/
theorem tau32_length_ge {L k : ℕ} {o o' : ℚ}
    (h : Reachable L k o) (h' : Reachable L k o') (htau : o - o' = 32) :
    216 ≤ L := by
  by_contra hlt
  push_neg at hlt
  have h1 := reachable_diff_le_maxdiff h h'
  have h2 : maxdiff L ≤ maxdiff 215 := maxdiff_mono (by omega)
  rw [htau] at h1
  linarith [maxdiff215_lt]

/-- First merging length for `tau = 36` is at least 242. -/
theorem tau36_length_ge {L k : ℕ} {o o' : ℚ}
    (h : Reachable L k o) (h' : Reachable L k o') (htau : o - o' = 36) :
    242 ≤ L := by
  by_contra hlt
  push_neg at hlt
  have h1 := reachable_diff_le_maxdiff h h'
  have h2 : maxdiff L ≤ maxdiff 241 := maxdiff_mono (by omega)
  rw [htau] at h1
  linarith [maxdiff241_lt]

#print axioms tau32_length_ge
#print axioms tau36_length_ge

end TauMaxdiff
