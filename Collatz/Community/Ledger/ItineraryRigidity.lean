import Collatz.Community.Ledger.SingleHelperWall

/-!
# Shortcut itinerary rigidity

Part `lean-713c4ff5633b`, from note `n-539a886d67`.

The length-`L` parity itinerary of `n` under `shortcutStep` determines
`n` modulo `2^L`, and conversely: `itin L n = itin L m ↔
n % 2^L = m % 2^L`.  Hence every realised word has a unique residue
representative below `2^L`.  The affine iterate form
`2^L * T^[L] n = 3^o * n + c` with `o, c` depending only on the word
is the mechanism.  Also: the odd-predecessor branch exists uniquely
iff `x % 3 = 2`, backward detours are not unique
(`T 1 = T 4 = 2`, `T 5 = T 16 = 8`), and the single-helper
straight/crossed/prepaid wall against `Source` is restated from
`SingleHelperWall`.
-/

namespace CollatzConjecture.ItineraryRigidity

/-- Length-`L` parity itinerary: `n % 2` followed by the itinerary of
the shortcut step. -/
def itin : ℕ → ℕ → List ℕ
  | 0, _ => []
  | L + 1, n => (n % 2) :: itin L (shortcutStep n)

theorem step_even {n : ℕ} (h : Even n) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [if_pos h]

theorem step_odd {n : ℕ} (h : ¬ Even n) :
    shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg h]

/-- One step only depends on `n` modulo `2^(L+1)`, at the level of the
result modulo `2^L`. -/
theorem step_mod {L n m : ℕ} (h : n % 2 ^ (L + 1) = m % 2 ^ (L + 1)) :
    shortcutStep n % 2 ^ L = shortcutStep m % 2 ^ L := by
  have hpos : 0 < 2 ^ L := by positivity
  have hp2 : n % 2 = m % 2 := by
    have e1 : n % 2 = (n % 2 ^ (L + 1)) % 2 :=
      (Nat.mod_mod_of_dvd n (by
        use 2 ^ L; rw [pow_succ, mul_comm])).symm
    have e2 : m % 2 = (m % 2 ^ (L + 1)) % 2 :=
      (Nat.mod_mod_of_dvd m (by
        use 2 ^ L; rw [pow_succ, mul_comm])).symm
    rw [e1, e2, h]
  -- Write n = 2a + p, m = 2b + p with p = n % 2.
  set p := n % 2 with hp
  set a := n / 2 with ha
  set b := m / 2 with hb
  have hn : n = 2 * a + p := by omega
  have hm : m = 2 * b + p := by omega
  have hp_lt : p < 2 := Nat.mod_lt n (by norm_num)
  -- a % 2^L = b % 2^L, extracted from n % 2^(L+1) = m % 2^(L+1).
  have hab : a % 2 ^ L = b % 2 ^ L := by
    have key : ∀ x : ℕ, (2 * x + p) % 2 ^ (L + 1) = 2 * (x % 2 ^ L) + p := by
      intro x
      have hdecomp : x = 2 ^ L * (x / 2 ^ L) + x % 2 ^ L :=
        (Nat.div_add_mod x (2 ^ L)).symm
      have hlt : x % 2 ^ L < 2 ^ L := Nat.mod_lt x hpos
      have hmul : 2 ^ (L + 1) * (x / 2 ^ L) = 2 * (2 ^ L * (x / 2 ^ L)) := by
        rw [pow_succ]; ring
      have e : 2 * x + p = (2 * (x % 2 ^ L) + p) + 2 ^ (L + 1) * (x / 2 ^ L) := by
        omega
      rw [e, Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      rw [pow_succ]
      omega
    have e1 := key a
    have e2 := key b
    rw [← hn] at e1
    rw [← hm] at e2
    omega
  -- Now compare the steps.
  by_cases hp0 : p = 0
  · have hen : Even n := by
      rw [Nat.even_iff]; exact hp0
    have hem : Even m := by
      rw [Nat.even_iff]; omega
    rw [step_even hen, step_even hem]
    exact hab
  · have hp1 : p = 1 := by omega
    have hen : ¬ Even n := by
      rw [Nat.even_iff]; omega
    have hem : ¬ Even m := by
      rw [Nat.even_iff]; omega
    have e1 : shortcutStep n = 3 * a + 2 := by
      rw [step_odd hen]; omega
    have e2 : shortcutStep m = 3 * b + 2 := by
      rw [step_odd hem]; omega
    rw [e1, e2]
    have key : ∀ x : ℕ, (3 * x + 2) % 2 ^ L = (3 * (x % 2 ^ L) + 2) % 2 ^ L := by
      intro x
      have hdecomp : x = 2 ^ L * (x / 2 ^ L) + x % 2 ^ L :=
        (Nat.div_add_mod x (2 ^ L)).symm
      have hmul : 2 ^ L * (3 * (x / 2 ^ L)) = 3 * (2 ^ L * (x / 2 ^ L)) := by ring
      have e : 3 * x + 2 = (3 * (x % 2 ^ L) + 2) + 2 ^ L * (3 * (x / 2 ^ L)) := by
        omega
      rw [e, Nat.add_mul_mod_self_left]
    rw [key a, key b, hab]

/-- Converse direction: equal residues mod `2^L` give equal words. -/
theorem itin_eq_of_mod_eq : ∀ {L n m : ℕ},
    n % 2 ^ L = m % 2 ^ L → itin L n = itin L m := by
  intro L
  induction L with
  | zero => intro n m _; rfl
  | succ L ih =>
    intro n m h
    have hp2 : n % 2 = m % 2 := by
      have e1 : n % 2 = (n % 2 ^ (L + 1)) % 2 :=
        (Nat.mod_mod_of_dvd n (by use 2 ^ L; rw [pow_succ, mul_comm])).symm
      have e2 : m % 2 = (m % 2 ^ (L + 1)) % 2 :=
        (Nat.mod_mod_of_dvd m (by use 2 ^ L; rw [pow_succ, mul_comm])).symm
      rw [e1, e2, h]
    show (n % 2) :: itin L (shortcutStep n) =
      (m % 2) :: itin L (shortcutStep m)
    rw [hp2, ih (step_mod h)]

/-- Affine iterate form with constants depending only on the word:
equal words give the same `o` and `c`. -/
theorem affine_of_itin_eq : ∀ {L n m : ℕ}, itin L n = itin L m →
    ∃ o c : ℕ, o ≤ L ∧
      2 ^ L * shortcutStep^[L] n = 3 ^ o * n + c ∧
      2 ^ L * shortcutStep^[L] m = 3 ^ o * m + c := by
  intro L
  induction L with
  | zero =>
    intro n m _
    exact ⟨0, 0, le_refl 0, by simp, by simp⟩
  | succ L ih =>
    intro n m h
    have hhead : n % 2 = m % 2 := by
      have := congrArg List.head? h
      simpa [itin] using this
    have htail : itin L (shortcutStep n) = itin L (shortcutStep m) := by
      have := congrArg List.tail h
      simpa [itin] using this
    obtain ⟨o, c, ho, e1, e2⟩ := ih htail
    have hclock : ∀ x : ℕ,
        shortcutStep^[L + 1] x = shortcutStep^[L] (shortcutStep x) := by
      intro x
      rw [Function.iterate_succ_apply]
    by_cases hp0 : n % 2 = 0
    · have hen : Even n := by rw [Nat.even_iff]; exact hp0
      have hem : Even m := by rw [Nat.even_iff]; omega
      refine ⟨o, 2 * c, Nat.le_succ_of_le ho, ?_, ?_⟩
      · rw [hclock n, pow_succ]
        have hn : n = 2 * (n / 2) := by omega
        have hstep : shortcutStep n = n / 2 := step_even hen
        have hmul1 : (2 ^ L * 2) * shortcutStep^[L] (shortcutStep n) =
            2 * (2 ^ L * shortcutStep^[L] (shortcutStep n)) := by ring
        have hmul2 : 3 ^ o * n = 2 * (3 ^ o * (n / 2)) := by
          nth_rewrite 1 [hn]; ring
        have hmul3 : 3 ^ o * shortcutStep n = 3 ^ o * (n / 2) := by rw [hstep]
        omega
      · rw [hclock m, pow_succ]
        have hm : m = 2 * (m / 2) := by omega
        have hstep : shortcutStep m = m / 2 := step_even hem
        have hmul1 : (2 ^ L * 2) * shortcutStep^[L] (shortcutStep m) =
            2 * (2 ^ L * shortcutStep^[L] (shortcutStep m)) := by ring
        have hmul2 : 3 ^ o * m = 2 * (3 ^ o * (m / 2)) := by
          nth_rewrite 1 [hm]; ring
        have hmul3 : 3 ^ o * shortcutStep m = 3 ^ o * (m / 2) := by rw [hstep]
        omega
    · have hp1 : n % 2 = 1 := by
        have := Nat.mod_lt n (by norm_num : 0 < 2); omega
      have hen : ¬ Even n := by rw [Nat.even_iff]; omega
      have hem : ¬ Even m := by rw [Nat.even_iff]; omega
      refine ⟨o + 1, 3 ^ o + 2 * c, Nat.succ_le_succ ho, ?_, ?_⟩
      · rw [hclock n, pow_succ, pow_succ]
        have hstep : shortcutStep n = (3 * n + 1) / 2 := step_odd hen
        have hodd : 3 * n + 1 = 2 * shortcutStep n := by omega
        have hmul1 : (2 ^ L * 2) * shortcutStep^[L] (shortcutStep n) =
            2 * (2 ^ L * shortcutStep^[L] (shortcutStep n)) := by ring
        have hmul2 : (3 ^ o * 3) * n = 3 ^ o * (3 * n) := by ring
        have hmul3 : 3 ^ o * (2 * shortcutStep n) =
            2 * (3 ^ o * shortcutStep n) := by ring
        have hscale : 3 ^ o * (3 * n + 1) = 3 ^ o * (2 * shortcutStep n) := by
          rw [hodd]
        have hmul4 : 3 ^ o * (3 * n + 1) = 3 ^ o * (3 * n) + 3 ^ o := by ring
        omega
      · rw [hclock m, pow_succ, pow_succ]
        have hstep : shortcutStep m = (3 * m + 1) / 2 := step_odd hem
        have hodd : 3 * m + 1 = 2 * shortcutStep m := by omega
        have hmul1 : (2 ^ L * 2) * shortcutStep^[L] (shortcutStep m) =
            2 * (2 ^ L * shortcutStep^[L] (shortcutStep m)) := by ring
        have hmul2 : (3 ^ o * 3) * m = 3 ^ o * (3 * m) := by ring
        have hmul3 : 3 ^ o * (2 * shortcutStep m) =
            2 * (3 ^ o * shortcutStep m) := by ring
        have hscale : 3 ^ o * (3 * m + 1) = 3 ^ o * (2 * shortcutStep m) := by
          rw [hodd]
        have hmul4 : 3 ^ o * (3 * m + 1) = 3 ^ o * (3 * m) + 3 ^ o := by ring
        omega

/-- Itinerary rigidity: the length-`L` word determines `n` mod `2^L`
and conversely. -/
theorem itin_eq_iff_mod_eq {L n m : ℕ} :
    itin L n = itin L m ↔ n % 2 ^ L = m % 2 ^ L := by
  constructor
  · intro h
    obtain ⟨o, c, _ho, e1, e2⟩ := affine_of_itin_eq h
    have hpos : 0 < 2 ^ L := by positivity
    -- 2^L ∣ 3^o * (n - m) over ℤ, and gcd(2^L, 3^o) = 1.
    have hdvd : (2 ^ L : ℤ) ∣ (3 ^ o : ℤ) * ((n : ℤ) - m) := by
      use (shortcutStep^[L] n : ℤ) - shortcutStep^[L] m
      have f1 : (2 ^ L : ℤ) * shortcutStep^[L] n = 3 ^ o * n + c := by
        exact_mod_cast e1
      have f2 : (2 ^ L : ℤ) * shortcutStep^[L] m = 3 ^ o * m + c := by
        exact_mod_cast e2
      linear_combination f2 - f1
    have hcop : IsCoprime (2 ^ L : ℤ) (3 ^ o : ℤ) :=
      ((by norm_num : IsCoprime (2 : ℤ) 3).pow_left).pow_right
    obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left hdvd
    have hmod : n ≡ m [MOD 2 ^ L] := by
      rw [Nat.modEq_iff_dvd]
      exact ⟨-k, by push_cast; rw [mul_neg]; omega⟩
    exact hmod
  · intro h
    exact itin_eq_of_mod_eq h

/-- Every realised word has a unique residue representative. -/
theorem existsUnique_residue {L : ℕ} {w : List ℕ}
    (hw : ∃ n, itin L n = w) :
    ∃! r, r < 2 ^ L ∧ itin L r = w := by
  obtain ⟨n, hn⟩ := hw
  refine ⟨n % 2 ^ L, ⟨Nat.mod_lt n (by positivity), ?_⟩, ?_⟩
  · rw [← hn]
    apply itin_eq_of_mod_eq
    rw [Nat.mod_mod]
  · rintro r ⟨hr, hwr⟩
    have hmod : r % 2 ^ L = (n % 2 ^ L) % 2 ^ L := by
      rw [← itin_eq_iff_mod_eq]
      rw [hwr, ← hn]
      apply itin_eq_of_mod_eq
      rw [Nat.mod_mod]
    rw [Nat.mod_eq_of_lt hr, Nat.mod_mod] at hmod
    exact hmod

/-- The odd-predecessor branch: `x` has an odd shortcut predecessor
iff `x % 3 = 2`, and then it is unique. -/
theorem odd_predecessor_iff {x : ℕ} :
    (∃! y, ¬ Even y ∧ shortcutStep y = x) ↔ x % 3 = 2 := by
  constructor
  · rintro ⟨y, ⟨hy, hstep⟩, -⟩
    rw [step_odd hy] at hstep
    have h : 3 * y + 1 = 2 * x := by
      have hy1 : y % 2 = 1 := by
        have hne : y % 2 ≠ 0 := by
          intro h0; apply hy; rw [Nat.even_iff]; exact h0
        have := Nat.mod_lt y (by norm_num : 0 < 2)
        omega
      have hy_eq : 2 * (y / 2) + y % 2 = y := Nat.div_add_mod y 2
      omega
    clear hy hstep
    omega
  · intro hx
    refine ⟨(2 * x - 1) / 3, ⟨?_, ?_⟩, ?_⟩
    · rw [Nat.even_iff]
      omega
    · have hodd : ¬ Even ((2 * x - 1) / 3) := by
        rw [Nat.even_iff]; omega
      rw [step_odd hodd]
      omega
    · rintro y ⟨hy, hstep⟩
      rw [step_odd hy] at hstep
      have h : 3 * y + 1 = 2 * x := by
        have hy1 : y % 2 = 1 := by
          have hne : y % 2 ≠ 0 := by
            intro h0; apply hy; rw [Nat.even_iff]; exact h0
          have := Nat.mod_lt y (by norm_num : 0 < 2)
          omega
        have hy_eq : 2 * (y / 2) + y % 2 = y := Nat.div_add_mod y 2
        omega
      have h2 : 2 * x - 1 = 3 * y := by omega
      rw [h2]
      rw [mul_comm 3 y]
      exact (Nat.mul_div_cancel y (by norm_num)).symm

/-- Backward detours are not unique: distinct predecessors share a
step, so equal-clock forward detours do not retrace backward. -/
theorem backward_not_unique :
    shortcutStep 1 = 2 ∧ shortcutStep 4 = 2 ∧
    shortcutStep 5 = 8 ∧ shortcutStep 16 = 8 := by
  decide

/-- Single-helper wall restated: straight/crossed/prepaid single
helpers contradict the `Source` guards (see `SingleHelperWall`). -/
theorem not_source {h c : ℕ}
    (src : Row314ResidualBuyerRank.Source h)
    (cp : 0 < c) (cu : c % 9 = 1)
    (meet : SingleHelperWall.MeetsBoth h c)
    (ranklt : Row314PrepaidFrontier.rank c <
      Row314PrepaidFrontier.rank (Row314CommonRank.parent h))
    (transfer : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      ThreeLowPairRank.Q P c →
      ThreeLowPairRank.Q P (Row314CommonRank.parent h)) : False :=
  SingleHelperWall.wall src cp cu meet ranklt transfer

#print axioms itin_eq_iff_mod_eq
#print axioms existsUnique_residue
#print axioms odd_predecessor_iff
#print axioms not_source

end CollatzConjecture.ItineraryRigidity
