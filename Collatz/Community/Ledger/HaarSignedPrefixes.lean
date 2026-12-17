import Mathlib

/-! ## Signed prefixes (n-89277aaf97, "Early chart collection")

Signed magnitudes start at `1` and move by `D : d ↦ 2d` and
`I : d ↦ (2d+1)/3`, the latter only when `d ≡ 1 (mod 3)`. Here a word is
read with its HEAD as the LAST letter applied, so `sgn (a :: t)` applies `a`
after `t`; "starts with D" is `u.getLast? = some false`, "ends at an I" is
`u.head? = some true`.

* `sgn_le`: the magnitude is at least 1 and at most `2^(number of D)`.
* `sgn_ne_one`: after an initial `D` the magnitude never returns to 1.
* `sgn_inj`: a word that starts with `D` is determined by its endpoint
  (the forward parent is `d/2` on evens and `(3d-1)/2` on odds).
* `prefix_count`: for every `h`, any finite set of such words that start with
  `D`, end at an `I` and contain `h` letters `D` has at most `2^(h-1)`
  members: their endpoints are distinct odd numbers `≤ 2^h`.
-/

namespace CollatzConjecture.HaarInverseWordSum

/-- Signed magnitude of a prefix (head = last letter applied). -/
def sgn : List Bool → Option ℕ
  | [] => some 1
  | false :: t =>
      match sgn t with
      | some d => some (2 * d)
      | none => none
  | true :: t =>
      match sgn t with
      | some d => if d % 3 = 1 then some ((2 * d + 1) / 3) else none
      | none => none

theorem sgn_le : ∀ (u : List Bool) (e : ℕ), sgn u = some e → 1 ≤ e ∧ e ≤ 2 ^ u.count false
  | [], e, h => by
      simp only [sgn, Option.some.injEq] at h
      subst h
      simp
  | false :: t, e, h => by
      cases ht : sgn t with
      | none => simp [sgn, ht] at h
      | some d =>
          simp only [sgn, ht, Option.some.injEq] at h
          obtain ⟨h1, h2⟩ := sgn_le t d ht
          have hc : (false :: t).count false = t.count false + 1 := by simp
          rw [hc, pow_succ]
          generalize 2 ^ t.count false = M at h2 ⊢
          omega
  | true :: t, e, h => by
      cases ht : sgn t with
      | none => simp [sgn, ht] at h
      | some d =>
          simp only [sgn, ht] at h
          split_ifs at h with hd
          · simp only [Option.some.injEq] at h
            obtain ⟨h1, h2⟩ := sgn_le t d ht
            have hc : (true :: t).count false = t.count false := by simp
            rw [hc]
            generalize 2 ^ t.count false = M at h2 ⊢
            omega

theorem getLast_tail {a : Bool} {t : List Bool} (h : (a :: t).getLast? = some false) :
    t = [] ∨ t.getLast? = some false := by
  cases t with
  | nil => exact Or.inl rfl
  | cons b s =>
      right
      simpa using h

theorem sgn_ne_one : ∀ (u : List Bool), u.getLast? = some false →
    ∀ e, sgn u = some e → e ≠ 1
  | [], hl, _, _ => by simp at hl
  | a :: t, hl, e, h => by
      rcases getLast_tail hl with rfl | ht'
      · simp only [List.getLast?_singleton, Option.some.injEq] at hl
        subst hl
        simp only [sgn, Option.some.injEq] at h
        omega
      · cases ht : sgn t with
        | none => cases a <;> simp [sgn, ht] at h
        | some d =>
            have hd1 := sgn_ne_one t ht' d ht
            have hd0 := (sgn_le t d ht).1
            cases a with
            | false =>
                simp only [sgn, ht, Option.some.injEq] at h
                omega
            | true =>
                simp only [sgn, ht] at h
                split_ifs at h with hd
                · simp only [Option.some.injEq] at h
                  omega

/-- An `I` step ends at an odd number. -/
theorem sgn_true_odd {t : List Bool} {e : ℕ} (h : sgn (true :: t) = some e) : e % 2 = 1 := by
  cases ht : sgn t with
  | none => simp [sgn, ht] at h
  | some d =>
      simp only [sgn, ht] at h
      split_ifs at h with hd
      · simp only [Option.some.injEq] at h
        omega

theorem sgn_inj : ∀ (u v : List Bool) (e : ℕ),
    (u = [] ∨ u.getLast? = some false) → (v = [] ∨ v.getLast? = some false) →
    sgn u = some e → sgn v = some e → u = v
  | [], v, e, _, hv, hu1, hv1 => by
      simp only [sgn, Option.some.injEq] at hu1
      subst hu1
      rcases hv with rfl | hv
      · rfl
      · exact absurd rfl (sgn_ne_one v hv 1 hv1)
  | a :: t, v, e, hu, hv, hu1, hv1 => by
      have hl : (a :: t).getLast? = some false := by
        rcases hu with h | h
        · simp at h
        · exact h
      have hne := sgn_ne_one _ hl e hu1
      rcases hv with rfl | hvl
      · simp only [sgn, Option.some.injEq] at hv1
        exact absurd hv1.symm hne
      cases v with
      | nil => simp at hvl
      | cons b s =>
          cases ht : sgn t with
          | none => cases a <;> simp [sgn, ht] at hu1
          | some d =>
              cases hs : sgn s with
              | none => cases b <;> simp [sgn, hs] at hv1
              | some d' =>
                  have tail_eq : d = d' → t = s := fun hdd =>
                    sgn_inj t s d (getLast_tail hl) (getLast_tail hvl) ht (hdd ▸ hs)
                  cases a <;> cases b
                  · simp only [sgn, ht, hs, Option.some.injEq] at hu1 hv1
                    rw [tail_eq (by omega)]
                  · have ho := sgn_true_odd hv1
                    simp only [sgn, ht, Option.some.injEq] at hu1
                    omega
                  · have ho := sgn_true_odd hu1
                    simp only [sgn, hs, Option.some.injEq] at hv1
                    omega
                  · simp only [sgn, ht, hs] at hu1 hv1
                    split_ifs at hu1 hv1 with h1 h2
                    · simp only [Option.some.injEq] at hu1 hv1
                      rw [tail_eq (by omega)]
                    all_goals first | (simp at hu1) | (simp at hv1)

/-- **Signed-prefix count.** For every `h`, the words that start with `D`, end
at an `I`, contain `h` letters `D` and are legal number at most `2^(h-1)`. -/
theorem prefix_count (h : ℕ) (S : Finset (List Bool))
    (hS : ∀ u ∈ S, u.getLast? = some false ∧ u.head? = some true ∧
      u.count false = h ∧ (sgn u).isSome = true) :
    S.card ≤ 2 ^ (h - 1) := by
  have key : ∀ u ∈ S, ∃ e, sgn u = some e ∧ e % 2 = 1 ∧ (e - 1) / 2 < 2 ^ (h - 1) := by
    intro u hu
    obtain ⟨hl, hh, hc, hs⟩ := hS u hu
    obtain ⟨e, he⟩ : ∃ e, sgn u = some e := by
      cases hse : sgn u with
      | none => simp [hse] at hs
      | some e => exact ⟨e, rfl⟩
    cases u with
    | nil => simp at hl
    | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        have hodd := sgn_true_odd he
        have hb := sgn_le _ e he
        have hpos : 0 < h := by
          rw [← hc]
          have hm : false ∈ true :: t := by
            first
              | exact List.mem_of_getLast? hl
              | exact List.mem_of_getLast?_eq_some hl
              | exact List.getLast?_mem hl
          first
            | exact List.count_pos_iff.mpr hm
            | exact List.count_pos_iff_mem.mpr hm
        refine ⟨e, he, hodd, ?_⟩
        rw [hc] at hb
        have hp : 2 ^ h = 2 * 2 ^ (h - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [hp] at hb
        generalize 2 ^ (h - 1) = M at hb ⊢
        omega
  classical
  let f : List Bool → ℕ := fun u => ((sgn u).getD 0 - 1) / 2
  have hmap : ∀ u ∈ S, f u ∈ Finset.range (2 ^ (h - 1)) := by
    intro u hu
    obtain ⟨e, he, _, hlt⟩ := key u hu
    simp only [f, he, Option.getD_some, Finset.mem_range]
    exact hlt
  have hinj : Set.InjOn f S := by
    intro u hu v hv huv
    obtain ⟨e, he, ho, _⟩ := key u hu
    obtain ⟨e', he', ho', _⟩ := key v hv
    simp only [f, he, he', Option.getD_some] at huv
    have hee : e = e' := by omega
    subst hee
    exact sgn_inj u v e (Or.inr (hS u hu).1) (Or.inr (hS v hv).1) he he'
  calc S.card ≤ (Finset.range (2 ^ (h - 1))).card :=
        Finset.card_le_card_of_injOn f hmap hinj
    _ = 2 ^ (h - 1) := Finset.card_range _


/-! ## The root after the extra `E` (n-89277aaf97, "After the extra E")

For a prefix that starts with `D` and contains at least two letters `I`, the
endpoint `w` satisfies `1 ≤ w` and `2w < 2^h`, so the new root
`a_h = 2^(h-1) - w` obeys `1 ≤ a_h < 2^(h-1)`. The first `I` acts at a power of
two at least 16 (at `4` it lands on `3` and no further `I` is possible), with
scale factor at most `11/16`; the second acts at a value at least `7` (never `1`
or `4`), with factor at most `5/7`; and `(11/16)(5/7) < 1/2`.
-/

theorem sgn_false {t : List Bool} {e : ℕ} (h : sgn (false :: t) = some e) :
    ∃ d, sgn t = some d ∧ e = 2 * d := by
  cases ht : sgn t with
  | none => simp [sgn, ht] at h
  | some d =>
      simp only [sgn, ht, Option.some.injEq] at h
      exact ⟨d, rfl, h.symm⟩

theorem sgn_true {t : List Bool} {e : ℕ} (h : sgn (true :: t) = some e) :
    ∃ d, sgn t = some d ∧ d % 3 = 1 ∧ e = (2 * d + 1) / 3 := by
  cases ht : sgn t with
  | none => simp [sgn, ht] at h
  | some d =>
      simp only [sgn, ht] at h
      split_ifs at h with hd
      simp only [Option.some.injEq] at h
      exact ⟨d, rfl, hd, h.symm⟩

theorem sgn_pureD : ∀ (u : List Bool), u.count true = 0 → sgn u = some (2 ^ u.count false)
  | [], _ => by simp [sgn]
  | false :: t, h => by
      have ht : t.count true = 0 := by simpa using h
      have hc : (false :: t).count false = t.count false + 1 := by simp
      have e := sgn_pureD t ht
      simp only [sgn, e, hc, pow_succ, Option.some.injEq]
      ring
  | true :: t, h => by simp at h

theorem getLast_of_cons {a : Bool} {t : List Bool} (hl : (a :: t).getLast? = some false)
    (htn : t ≠ []) : t.getLast? = some false := by
  rcases getLast_tail hl with h0 | h0
  · exact absurd h0 htn
  · exact h0

/-- A `D`-started prefix reaching `4` has no letter `I`. -/
theorem sgn_four : ∀ (u : List Bool), u.getLast? = some false → sgn u = some 4 →
    u.count true = 0
  | [], hl, _ => by simp at hl
  | true :: t, _, h => by
      obtain ⟨d, -, hd, he⟩ := sgn_true h
      omega
  | [false], _, h => by simp [sgn] at h
  | false :: true :: t, _, h => by
      obtain ⟨d, hd, he⟩ := sgn_false h
      obtain ⟨c, -, hc, hd'⟩ := sgn_true hd
      omega
  | [false, false], _, _ => by simp
  | false :: false :: b :: s, hl, h => by
      obtain ⟨d, hd, he⟩ := sgn_false h
      obtain ⟨c, hc, hd'⟩ := sgn_false hd
      have hl' : (b :: s).getLast? = some false := by simpa using hl
      exact absurd (by omega : c = 1) (sgn_ne_one (b :: s) hl' c hc)

/-- After the first `I` (and while not a multiple of 3): `16 w ≤ 11 · 2^h`. -/
theorem one_I_bound : ∀ (u : List Bool) (e : ℕ), u.getLast? = some false → sgn u = some e →
    1 ≤ u.count true → e % 3 ≠ 0 → 16 * e ≤ 11 * 2 ^ u.count false
  | [], _, hl, _, _, _ => by simp at hl
  | false :: t, e, hl, h, hc, h3 => by
      obtain ⟨d, hd, rfl⟩ := sgn_false h
      have htn : t ≠ [] := by rintro rfl; simp at hc
      have hl' := getLast_of_cons hl htn
      have hc' : 1 ≤ t.count true := by simpa using hc
      have ih := one_I_bound t d hl' hd hc' (by omega)
      have hcf : (false :: t).count false = t.count false + 1 := by simp
      rw [hcf, pow_succ]
      generalize 2 ^ t.count false = M at ih ⊢
      omega
  | true :: t, e, hl, h, hc, h3 => by
      obtain ⟨d, hd, hd3, rfl⟩ := sgn_true h
      have htn : t ≠ [] := by rintro rfl; simp at hl
      have hl' := getLast_of_cons hl htn
      have hcf : (true :: t).count false = t.count false := by simp
      rw [hcf]
      by_cases h0 : t.count true = 0
      · have hp := sgn_pureD t h0
        rw [hd, Option.some.injEq] at hp
        subst hp
        have hne := sgn_ne_one t hl' _ hd
        obtain ⟨k, hk⟩ : ∃ k, t.count false = k := ⟨_, rfl⟩
        rw [hk] at hne hd3 h3 ⊢
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with
          rfl | rfl | rfl | rfl | hk4
        · simp at hne
        · norm_num at hd3
        · norm_num at h3
        · norm_num at hd3
        · have h16 : 16 ≤ 2 ^ k :=
            calc 16 = 2 ^ 4 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk4
          generalize 2 ^ k = M at h16 ⊢
          omega
      · have ih := one_I_bound t d hl' hd (by omega) (by omega)
        have hd1 := (sgn_le t d hd).1
        generalize 2 ^ t.count false = M at ih ⊢
        omega

/-- After the second `I`: `112 w ≤ 55 · 2^h`. -/
theorem two_I_bound : ∀ (u : List Bool) (e : ℕ), u.getLast? = some false → sgn u = some e →
    2 ≤ u.count true → 112 * e ≤ 55 * 2 ^ u.count false
  | [], _, hl, _, _ => by simp at hl
  | false :: t, e, hl, h, hc => by
      obtain ⟨d, hd, rfl⟩ := sgn_false h
      have htn : t ≠ [] := by rintro rfl; simp at hc
      have hl' := getLast_of_cons hl htn
      have hc' : 2 ≤ t.count true := by simpa using hc
      have ih := two_I_bound t d hl' hd hc'
      have hcf : (false :: t).count false = t.count false + 1 := by simp
      rw [hcf, pow_succ]
      generalize 2 ^ t.count false = M at ih ⊢
      omega
  | true :: t, e, hl, h, hc => by
      obtain ⟨d, hd, hd3, rfl⟩ := sgn_true h
      have htn : t ≠ [] := by rintro rfl; simp at hl
      have hl' := getLast_of_cons hl htn
      have hcf : (true :: t).count false = t.count false := by simp
      have hct : (true :: t).count true = t.count true + 1 := by simp
      rw [hcf]
      rw [hct] at hc
      by_cases h1 : t.count true = 1
      · have hb := one_I_bound t d hl' hd (by omega) (by omega)
        have hne1 := sgn_ne_one t hl' d hd
        have hne4 : d ≠ 4 := by
          intro h4
          subst h4
          have := sgn_four t hl' hd
          omega
        generalize 2 ^ t.count false = M at hb ⊢
        omega
      · have ih := two_I_bound t d hl' hd (by omega)
        have hd1 := (sgn_le t d hd).1
        generalize 2 ^ t.count false = M at ih ⊢
        omega

/-- The root after the extra `E` is positive: with `w` the endpoint of a
`D`-started prefix with `h` letters `D` and at least two letters `I`,
`1 ≤ w` and `2 w < 2^h`, i.e. `1 ≤ a_h = 2^(h-1) - w < 2^(h-1)`. -/
theorem root_pos (u : List Bool) (e : ℕ) (hl : u.getLast? = some false)
    (h : sgn u = some e) (hc : 2 ≤ u.count true) :
    1 ≤ e ∧ 2 * e < 2 ^ u.count false := by
  have hb := two_I_bound u e hl h hc
  have h1 := (sgn_le u e h).1
  refine ⟨h1, ?_⟩
  generalize 2 ^ u.count false = M at hb ⊢
  omega


end CollatzConjecture.HaarInverseWordSum
