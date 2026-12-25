import Collatz.Community.Ledger.MaximalNumeratorPrefixesCore
import Collatz.Community.Ledger.SignedShortcutNumeratorInjectivity
import Collatz.Community.Ledger.SliceCard

/- Maximal signed numerator prefixes, full cardinality.
   Part lean-b34748a03383; source note n-26ee28e7f2.
   For each fixed-count tail word, take a same-numerator
   length-J word starting false with maximal true count
   (exists by bounded ascent).  Suffix substitution plus
   odd-numerator first-letter forcing shows every prefix
   of such a representative is count-maximal among
   same-length equal-numerator words.  Fixed-count
   injectivity makes representatives of distinct
   central-slice tails distinct, and the landed slice
   cardinality gives the central binomial bound. -/

namespace MaximalNumeratorPrefixes

open SignedShortcutNumeratorCore

/-- Every prefix has maximal true count among same-length
    words with the same signed numerator. -/
def MaximalPrefixes (w : List Bool) : Prop :=
  ∀ i : Nat, i ≤ w.length → ∀ u : List Bool,
    u.length = i →
    dAux 0 (-1) u = dAux 0 (-1) (w.take i) →
    count u ≤ count (w.take i)

theorem count_append (a b : List Bool) :
    count (a ++ b) = count a + count b := by
  induction a with
  | nil => simp [count]
  | cons x a ih =>
    cases x with
    | false => simpa [count] using ih
    | true => simp [count, ih]; omega

theorem dAux_append (j : Nat) (d : Int) (a b : List Bool) :
    dAux j d (a ++ b) = dAux (j + a.length) (dAux j d a) b := by
  induction a generalizing j d with
  | nil => simp [dAux]
  | cons x a ih =>
    cases x with
    | false =>
      have h := ih (j + 1) d
      simpa [dAux, show j + (a.length + 1) = j + 1 + a.length from by omega] using h
    | true =>
      have h := ih (j + 1) (3 * d + 2 ^ j)
      simpa [dAux, show j + (a.length + 1) = j + 1 + a.length from by omega] using h

theorem odd_dAux_of_odd {j : Nat} (hj : 1 ≤ j) {d : Int}
    (hd : Odd d) (w : List Bool) : Odd (dAux j d w) := by
  induction w generalizing j d with
  | nil => simpa [dAux] using hd
  | cons x w ih =>
    cases x with
    | false => exact ih (by omega) hd
    | true =>
      apply ih (by omega)
      obtain ⟨m, hm⟩ := hd
      have hpow : Even ((2 : Int) ^ j) := by
        obtain ⟨t, ht⟩ : ∃ t : Nat, j = t + 1 := ⟨j - 1, by omega⟩
        rw [ht, pow_succ]
        exact ⟨2 ^ t, by ring⟩
      obtain ⟨n, hn⟩ := hpow
      exact ⟨3 * m + n + 1, by omega⟩

theorem even_dAux_of_even {j : Nat} (hj : 1 ≤ j) {d : Int}
    (hd : Even d) (w : List Bool) : Even (dAux j d w) := by
  induction w generalizing j d with
  | nil => simpa [dAux] using hd
  | cons x w ih =>
    cases x with
    | false => exact ih (by omega) hd
    | true =>
      apply ih (by omega)
      obtain ⟨m, hm⟩ := hd
      have hpow : Even ((2 : Int) ^ j) := by
        obtain ⟨t, ht⟩ : ∃ t : Nat, j = t + 1 := ⟨j - 1, by omega⟩
        rw [ht, pow_succ]
        exact ⟨2 ^ t, by ring⟩
      obtain ⟨n, hn⟩ := hpow
      exact ⟨3 * m + n, by omega⟩

theorem odd_of_starts_false (t : List Bool) :
    Odd (dAux 0 (-1) (false :: t)) := by
  show Odd (dAux 1 (-1) t)
  exact odd_dAux_of_odd (by omega) ⟨-1, by norm_num⟩ t

theorem starts_false_of_odd {u : List Bool} (hu : u ≠ [])
    (hodd : Odd (dAux 0 (-1) u)) :
    ∃ t : List Bool, u = false :: t := by
  cases u with
  | nil => exact absurd rfl hu
  | cons x t =>
    cases x with
    | false => exact ⟨t, rfl⟩
    | true =>
      exfalso
      have heven : Even (dAux 0 (-1) (true :: t)) := by
        show Even (dAux 1 (-2) t)
        exact even_dAux_of_even (by omega) ⟨-1, by norm_num⟩ t
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := heven
      omega

/-- A total-count-maximal representative (among length-equal
    words starting false with the same numerator) has every
    prefix maximal, by suffix substitution. -/
theorem maximalPrefixes_of_total_maximal {w : List Bool}
    (hw : ∃ t : List Bool, w = false :: t)
    (hmax : ∀ v : List Bool, (∃ t : List Bool, v = false :: t) →
      v.length = w.length →
      dAux 0 (-1) v = dAux 0 (-1) w → count v ≤ count w) :
    MaximalPrefixes w := by
  intro i hi u hu hd
  cases i with
  | zero =>
    cases u with
    | nil => simp [count]
    | cons x u => simp at hu
  | succ i =>
    obtain ⟨t, rfl⟩ := hw
    have hpref : (false :: t).take (i + 1) = false :: t.take i := rfl
    have hodd : Odd (dAux 0 (-1) u) := by
      rw [hd, hpref]
      exact odd_of_starts_false _
    have hu' : u ≠ [] := by
      intro h; rw [h] at hu; simp at hu
    obtain ⟨s, rfl⟩ := starts_false_of_odd hu' hodd
    -- substituted word
    set suffix := (false :: t).drop (i + 1) with hsuffix
    have hsplit : (false :: t).take (i + 1) ++ suffix = false :: t :=
      List.take_append_drop _ _
    have hlen_suffix : suffix.length = t.length - i := by
      rw [hsuffix]; simp
    have hlen_u : (false :: s).length = i + 1 := hu
    have hsub_len : ((false :: s) ++ suffix).length
        = (false :: t).length := by
      have hslen : s.length = i := by simp at hu; omega
      simp [List.length_append, hlen_suffix, hslen]
      simp at hi
      omega
    have hsub_d : dAux 0 (-1) ((false :: s) ++ suffix)
        = dAux 0 (-1) (false :: t) := by
      have h1 : dAux 0 (-1) ((false :: s) ++ suffix)
          = dAux (0 + (false :: s).length)
              (dAux 0 (-1) (false :: s)) suffix :=
        dAux_append 0 (-1) _ _
      have h2 : dAux 0 (-1) ((false :: t).take (i + 1) ++ suffix)
          = dAux (0 + ((false :: t).take (i + 1)).length)
              (dAux 0 (-1) ((false :: t).take (i + 1))) suffix :=
        dAux_append 0 (-1) _ _
      rw [hsplit] at h2
      have htakelen : ((false :: t).take (i + 1)).length = i + 1 := by
        rw [List.length_take]
        simp at hi ⊢
        omega
      rw [h1, h2, hd, hlen_u, htakelen]
    have hle := hmax ((false :: s) ++ suffix)
      ⟨s ++ suffix, by simp⟩ hsub_len hsub_d
    have hcount_w : count (false :: t)
        = count ((false :: t).take (i + 1)) + count suffix := by
      conv_lhs => rw [← hsplit]
      exact count_append _ _
    rw [count_append] at hle
    omega

theorem count_le_length (w : List Bool) : count w ≤ w.length := by
  induction w with
  | nil => simp [count]
  | cons x w ih =>
    cases x with
    | false => simp only [count, List.length_cons]; omega
    | true => simp only [count, List.length_cons]; omega

/-- Bounded ascent: some same-numerator, same-length word
    starting false is total-count-maximal. -/
theorem exists_total_maximal_rep :
    ∀ (n : Nat) (v : List Bool),
      v.length ≤ count v + n →
      (∃ t : List Bool, v = false :: t) →
      ∃ w : List Bool, (∃ t : List Bool, w = false :: t) ∧
        w.length = v.length ∧
        dAux 0 (-1) w = dAux 0 (-1) v ∧
        count v ≤ count w ∧
        ∀ u : List Bool, (∃ t : List Bool, u = false :: t) →
          u.length = w.length →
          dAux 0 (-1) u = dAux 0 (-1) w → count u ≤ count w := by
  intro n
  induction n with
  | zero =>
    intro v hn hv
    refine ⟨v, hv, rfl, rfl, le_refl _, ?_⟩
    intro u _ hlen _
    have hcount_le := count_le_length u
    omega
  | succ n ih =>
    intro v hn hv
    by_cases hmax : ∀ u : List Bool,
        (∃ t : List Bool, u = false :: t) →
        u.length = v.length →
        dAux 0 (-1) u = dAux 0 (-1) v → count u ≤ count v
    · exact ⟨v, hv, rfl, rfl, le_refl _, hmax⟩
    · push_neg at hmax
      obtain ⟨u, hu, hlen, hd, hcount⟩ := hmax
      have hn' : u.length ≤ count u + n := by omega
      obtain ⟨w, hw, hwlen, hwd, hwcount, hwmax⟩ := ih u hn' hu
      exact ⟨w, hw, by rw [hwlen, hlen], by rw [hwd, hd],
        le_trans (le_of_lt hcount) hwcount, hwmax⟩

theorem exists_maximal_rep (v : List Bool)
    (hv : ∃ t : List Bool, v = false :: t) :
    ∃ w : List Bool, (∃ t : List Bool, w = false :: t) ∧
      w.length = v.length ∧
      dAux 0 (-1) w = dAux 0 (-1) v ∧
      MaximalPrefixes w := by
  have hcount_le := count_le_length v
  obtain ⟨w, hw, hwlen, hwd, -, hwmax⟩ :=
    exists_total_maximal_rep (v.length - count v) v (by omega) hv
  exact ⟨w, hw, hwlen, hwd,
    maximalPrefixes_of_total_maximal hw hwmax⟩

theorem ones_eq_count (w : List Bool) :
    TiltWeight.ones w = count w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | false => simpa [TiltWeight.ones, count] using ih
    | true => simp [TiltWeight.ones, count, ih]

/-- Full goal: at least `Nat.choose (J-1) ((J-1)/2)` words
    of length `J` starting false have every prefix maximal. -/
theorem exists_maximal_prefixes_card (J : Nat) (hJ : 1 ≤ J) :
    ∃ S : Finset (List Bool),
      Nat.choose (J - 1) ((J - 1) / 2) ≤ S.card ∧
      ∀ w ∈ S, w.length = J ∧
        (∃ t : List Bool, w = false :: t) ∧ MaximalPrefixes w := by
  classical
  set k := (J - 1) / 2 with hk
  set A := (TiltWeight.allWords (J - 1)).filter
    (fun v => TiltWeight.ones v = k) with hA
  have hchoice : ∀ v : List Bool, ∃ w : List Bool,
      v ∈ A → (∃ t : List Bool, w = false :: t) ∧
        w.length = J ∧
        dAux 0 (-1) w = dAux 0 (-1) (false :: v) ∧
        MaximalPrefixes w := by
    intro v
    by_cases hv : v ∈ A
    · obtain ⟨hvlen, -⟩ := Finset.mem_filter.mp hv
      have hlen : v.length = J - 1 := TiltWeight.mem_allWords.mp hvlen
      obtain ⟨w, hw, hwlen, hwd, hwmax⟩ :=
        exists_maximal_rep (false :: v) ⟨v, rfl⟩
      exact ⟨w, fun _ => ⟨hw, by simp [hwlen]; omega, hwd, hwmax⟩⟩
    · exact ⟨v, fun h => absurd h hv⟩
  choose rep hrep using hchoice
  refine ⟨A.image rep, ?_, ?_⟩
  · have hinj : Set.InjOn rep A := by
      intro v₁ hv₁ v₂ hv₂ heq
      obtain ⟨hv₁len, hv₁k⟩ := Finset.mem_filter.mp hv₁
      obtain ⟨hv₂len, hv₂k⟩ := Finset.mem_filter.mp hv₂
      have hlen₁ : v₁.length = J - 1 :=
        TiltWeight.mem_allWords.mp hv₁len
      have hlen₂ : v₂.length = J - 1 :=
        TiltWeight.mem_allWords.mp hv₂len
      have hd : dAux 0 (-1) (false :: v₁)
          = dAux 0 (-1) (false :: v₂) := by
        rw [← (hrep v₁ hv₁).2.2.1, ← (hrep v₂ hv₂).2.2.1, heq]
      have hcount : count (false :: v₁) = count (false :: v₂) := by
        simp [count, ← ones_eq_count, hv₁k, hv₂k]
      have h := SignedShortcutNumeratorInjectivity.d_injective
        (false :: v₁) (false :: v₂)
        (by simp [hlen₁, hlen₂]) hcount hd
      exact List.cons.inj h |>.2
    rw [Finset.card_image_of_injOn hinj, hA,
      TiltWeight.card_slice]
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hwstart, hwlen, -, hwmax⟩ := hrep v hv
    exact ⟨hwlen, hwstart, hwmax⟩

#print axioms maximalPrefixes_of_total_maximal
#print axioms exists_maximal_rep
#print axioms exists_maximal_prefixes_card

end MaximalNumeratorPrefixes
