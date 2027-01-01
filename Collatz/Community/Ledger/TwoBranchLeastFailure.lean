import Collatz.Community.Ledger.TwoBranchLiftCount

/-!
# The least failure and its off-orbit branch pair (n-a3364890cb)

The two-branch reduction of n-a3364890cb starts from a least failure `m`. This file proves the
three facts about `m` that the reduction uses, in the `BjDefinitions` vocabulary (see also
n-5fa190cbf1, Lemmas 2–3, and the audit n-99928fe75d, §1).

* `exists_least_bad`, `least_persistent`: if some `n ≥ 1` never reaches `1`, there is a least `m`
  among the odd failing numbers prime to three, and `T^[i] m ≥ m` for every `i`. Hence `H_j(m)`
  holds at every scale (`H_of_least`), `m ≥ 5`, and `(m, e) ∈ pairs j` once `m^512 ≤ 2^j`
  (`mem_pairs_of`).
* `orbit_same_exponent`, `exists_off_orbit`: two odd predecessors `w₁, w₂` of `m` with
  `T wᵢ = 2^{fᵢ} m` that both lie on the forward orbit of `m` have `f₁ = f₂`. So among the four
  branches `b, c` of the two eligible exponents `e, e + 6` at most one lies on the orbit, and some
  eligible `e` has both `b = predB m e` and `c = 4 b + 1` off the orbit of `m`.
* `arrives_of_reach`: for such an off-orbit branch `w`, every odd start `n > m` other than `w` whose
  orbit reaches `w` makes a band-free first arrival at `m` with last odd state `w`
  (`TwoBranchSkeleton.ArrivesVia`). The orbit can neither meet `m` before `w` (that would put `w` on
  the orbit of `m`) nor go below `m` (the next odd value would be a smaller failure).

`least_failure_setup` packages these facts. With `TwoBranchLiftCount`, every population of odd
starts reaching `b` (or `c`) at scale `j'` within the upper clock lifts into `U_j(m,e)`
(or `V_j(m,e)`) up to the factor `13122` and the early sets. Lau's population bound, the clock
bounds and `B_j = o(4^j)` are not formalized here.
-/

namespace CollatzConjecture.TwoBranchLeastFailure

open Function CollatzConjecture.TwoBranchSkeleton
open BjDefinitions (predB)

/-- The shortcut orbit of `n` never meets `1`. -/
def SFails (n : ℕ) : Prop := ∀ k, shortcutStep^[k] n ≠ 1

theorem sFails_iff (n : ℕ) : SFails n ↔ ¬ ReachesOne n := by
  rw [reachesOne_iff_shortcut]
  exact ⟨fun h ⟨i, hi⟩ => h i hi, fun h k hk => h ⟨k, hk⟩⟩

/-- Odd, prime to three and failing. -/
def Bad (x : ℕ) : Prop := x % 2 = 1 ∧ x % 3 ≠ 0 ∧ SFails x

theorem fails_iterate {n : ℕ} (h : SFails n) (k : ℕ) : SFails (shortcutStep^[k] n) := by
  intro k' hk
  rw [← iterate_add_apply] at hk
  exact h _ hk

/-- A start whose orbit meets a failing `x > 2` fails. -/
theorem fails_of_reach {y x s : ℕ} (hs : shortcutStep^[s] y = x) (hx : SFails x) (hx2 : 2 < x) :
    SFails y := by
  intro k hk
  by_cases hks : k ≤ s
  · obtain ⟨d, rfl⟩ : ∃ d, s = d + k := ⟨s - k, by omega⟩
    rw [iterate_add_apply, hk, shortcutIterate_one] at hs
    split_ifs at hs <;> omega
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + s := ⟨k - s, by omega⟩
    rw [iterate_add_apply, hs] at hk
    exact hx d hk

theorem step_mod_three {x : ℕ} (h : x % 2 = 1 ∨ x % 3 ≠ 0) : shortcutStep x % 3 ≠ 0 := by
  rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
  · rw [shortcutStep_of_mod_two_eq_zero h2]; omega
  · obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
    rw [shortcutStep_two_mul_add_one]; omega

/-- After an odd step every value is prime to three. -/
theorem iter_mod_three {n : ℕ} (hn : n % 2 = 1) (k : ℕ) : shortcutStep^[k + 1] n % 3 ≠ 0 := by
  induction k with
  | zero => show shortcutStep n % 3 ≠ 0; exact step_mod_three (Or.inl hn)
  | succ k ih => rw [iterate_succ_apply']; exact step_mod_three (Or.inr ih)

/-- Halving a positive number reaches an odd value that is no larger and keeps primality to 3. -/
theorem odd_reach : ∀ y : ℕ, 0 < y → ∃ a, shortcutStep^[a] y % 2 = 1 ∧ shortcutStep^[a] y ≤ y ∧
    (y % 3 ≠ 0 → shortcutStep^[a] y % 3 ≠ 0) := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hy
    rcases Nat.mod_two_eq_zero_or_one y with h2 | h2
    · obtain ⟨a, ha1, ha2, ha3⟩ := ih (y / 2) (by omega) (by omega)
      refine ⟨a + 1, ?_, ?_, ?_⟩
      · rw [iterate_succ_apply, shortcutStep_of_mod_two_eq_zero h2]; exact ha1
      · rw [iterate_succ_apply, shortcutStep_of_mod_two_eq_zero h2]; omega
      · intro h3
        rw [iterate_succ_apply, shortcutStep_of_mod_two_eq_zero h2]
        exact ha3 (by omega)
    · exact ⟨0, h2, le_rfl, id⟩

/-- A failing start `n ≥ 1` gives a bad number. -/
theorem exists_bad {n : ℕ} (hn : 0 < n) (h : SFails n) : ∃ x, Bad x := by
  obtain ⟨a, ha1, -, -⟩ := odd_reach n hn
  have hy0 : 0 < shortcutStep (shortcutStep^[a] n) := shortcutStep_pos (shortcutIterate_pos hn a)
  obtain ⟨a', hb1, -, hb3⟩ := odd_reach _ hy0
  refine ⟨_, hb1, hb3 (step_mod_three (Or.inl ha1)), ?_⟩
  have := fails_iterate (fails_iterate h a) (a' + 1)
  rwa [iterate_succ_apply] at this

theorem exists_least_bad (h : ∃ x, Bad x) : ∃ m, Bad m ∧ ∀ x, Bad x → m ≤ x := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun x hx => Nat.find_min' h hx⟩

theorem bad_ge_five {m : ℕ} (hm : Bad m) : 5 ≤ m := by
  obtain ⟨h2, h3, hf⟩ := hm
  have h1 : m ≠ 1 := fun h => hf 0 (by rw [iterate_zero_apply, h])
  omega

/-- No value below `m` lies on a failing orbit after its first odd step. -/
theorem not_lt_of_least {m y : ℕ} (hleast : ∀ x, Bad x → m ≤ x) (hy0 : 0 < y)
    (hy3 : y % 3 ≠ 0) (hyf : SFails y) : m ≤ y := by
  obtain ⟨a, ha1, ha2, ha3⟩ := odd_reach y hy0
  exact (hleast _ ⟨ha1, ha3 hy3, fails_iterate hyf a⟩).trans ha2

/-- The least bad number is a persistent minimum of its orbit. -/
theorem least_persistent {m : ℕ} (hm : Bad m) (hleast : ∀ x, Bad x → m ≤ x) (i : ℕ) :
    m ≤ shortcutStep^[i] m := by
  rcases i with _ | k
  · exact le_refl _
  · have hm0 : 0 < m := by have := bad_ge_five hm; omega
    exact not_lt_of_least hleast (shortcutIterate_pos hm0 _) (iter_mod_three hm.1 k)
      (fails_iterate hm.2.2 _)

theorem H_of_least {m : ℕ} (hm : Bad m) (hleast : ∀ x, Bad x → m ≤ x) (j : ℕ) :
    BjDefinitions.H j m := by
  show ∀ i : ℕ, 1 ≤ i → i ≤ 5 * j → m ≤ BjDefinitions.shortcut^[i] m
  rw [shortcut_eq]
  exact fun i _ _ => least_persistent hm hleast i

/-! ## Branches off the orbit of `m` -/

/-- Two eligible exponents six apart. -/
theorem eligible {m : ℕ} (hm : m % 2 = 1) (h3 : m % 3 ≠ 0) :
    ∃ e, 2 ≤ e ∧ e ≤ 7 ∧ (2 ^ e * m) % 9 = 4 ∧ (2 ^ (e + 6) * m) % 9 = 4 := by
  have h9 : m % 9 = 1 ∨ m % 9 = 2 ∨ m % 9 = 4 ∨ m % 9 = 5 ∨ m % 9 = 7 ∨ m % 9 = 8 := by omega
  rcases h9 with h | h | h | h | h | h
  · exact ⟨2, by norm_num, by norm_num, by rw [Nat.mul_mod, h]; norm_num,
      by rw [Nat.mul_mod, h]; norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by rw [Nat.mul_mod, h]; norm_num,
      by rw [Nat.mul_mod, h]; norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by rw [Nat.mul_mod, h]; norm_num,
      by rw [Nat.mul_mod, h]; norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by rw [Nat.mul_mod, h]; norm_num,
      by rw [Nat.mul_mod, h]; norm_num⟩
  · exact ⟨4, by norm_num, by norm_num, by rw [Nat.mul_mod, h]; norm_num,
      by rw [Nat.mul_mod, h]; norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by rw [Nat.mul_mod, h]; norm_num,
      by rw [Nat.mul_mod, h]; norm_num⟩

/-- The halving chain from a predecessor `w` with `T w = 2^f m`. -/
theorem chain {w f m : ℕ} (hw : shortcutStep w = 2 ^ f * m) {i : ℕ} (hi : i ≤ f) :
    shortcutStep^[i + 1] w = 2 ^ (f - i) * m := by
  rw [iterate_succ_apply, hw, show 2 ^ f * m = 2 ^ i * (2 ^ (f - i) * m) by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi], shortcutIterate_two_pow_mul]

theorem iterate_periodic {m d : ℕ} (hd : shortcutStep^[d] m = m) (a t : ℕ) :
    shortcutStep^[a + d * t] m = shortcutStep^[a] m := by
  induction t with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ t ih => rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, iterate_add_apply, hd, ih]

/-- Positions before a common period: the last `f + 1` states before returning to `m`. -/
theorem before_return {w f m k c : ℕ} (hw : shortcutStep w = 2 ^ f * m)
    (hk : shortcutStep^[k] m = w) {j : ℕ} (hj : j ≤ f) :
    shortcutStep^[(k + f + 1) * (c + 1) - 1 - j] m = if j = f then w else 2 ^ (j + 1) * m := by
  have hd : shortcutStep^[k + f + 1] m = m := by
    have := chain hw (le_refl f)
    rw [Nat.sub_self, pow_zero, one_mul] at this
    rw [show k + f + 1 = (f + 1) + k by ring, iterate_add_apply, hk, this]
  have hpos : (k + f + 1) * (c + 1) - 1 - j = (k + (f - j)) + (k + f + 1) * c := by
    have : (k + f + 1) * (c + 1) = (k + f + 1) * c + (k + f + 1) := by ring
    rw [this]
    generalize (k + f + 1) * c = X
    omega
  rw [hpos, iterate_periodic hd]
  split_ifs with hjf
  · subst hjf
    rw [Nat.sub_self, Nat.add_zero, hk]
  · obtain ⟨i, hi⟩ : ∃ i, f - j = i + 1 := ⟨f - j - 1, by omega⟩
    rw [hi, show k + (i + 1) = (i + 1) + k by ring, iterate_add_apply, hk, chain hw (by omega),
      show f - i = j + 1 by omega]

/-- Two odd predecessors of `m` on its forward orbit have the same exponent. -/
theorem orbit_same_exponent {m w₁ w₂ f₁ f₂ k₁ k₂ : ℕ} (h₁ : w₁ % 2 = 1) (h₂ : w₂ % 2 = 1)
    (hw₁ : shortcutStep w₁ = 2 ^ f₁ * m) (hw₂ : shortcutStep w₂ = 2 ^ f₂ * m)
    (hk₁ : shortcutStep^[k₁] m = w₁) (hk₂ : shortcutStep^[k₂] m = w₂) : f₁ = f₂ := by
  have key : ∀ j, j ≤ f₁ → j ≤ f₂ →
      (if j = f₁ then w₁ else 2 ^ (j + 1) * m) = (if j = f₂ then w₂ else 2 ^ (j + 1) * m) := by
    intro j hj₁ hj₂
    have e1 := before_return (c := k₂ + f₂) hw₁ hk₁ hj₁
    have e2 := before_return (c := k₁ + f₁) hw₂ hk₂ hj₂
    rw [Nat.mul_comm (k₂ + f₂ + 1) (k₁ + f₁ + 1)] at e2
    rw [← e1, ← e2]
  have even_pow : ∀ j, (2 ^ (j + 1) * m) % 2 = 0 := fun j => by
    rw [pow_succ, mul_comm (2 ^ j) 2, mul_assoc]; omega
  rcases lt_trichotomy f₁ f₂ with h | h | h
  · have hk := key f₁ le_rfl h.le
    have he := even_pow f₁
    split_ifs at hk <;> omega
  · exact h
  · have hk := key f₂ h.le le_rfl
    have he := even_pow f₂
    split_ifs at hk <;> omega

theorem eligible_of {m e : ℕ} (h1 : 2 ≤ e) (h2 : e ≤ 13) (h3 : 2 ^ e * m % 9 = 4) :
    BjDefinitions.Eligible m e := by
  show 2 ≤ e ∧ e ≤ 13 ∧ 2 ^ e * m % 9 = 4
  exact ⟨h1, h2, h3⟩

/-- Facts about the two branches of an eligible exponent. -/
theorem branch_facts {m e : ℕ} (he : 1 ≤ e) (h9 : 2 ^ e * m % 9 = 4) :
    predB m e % 2 = 1 ∧ (4 * predB m e + 1) % 2 = 1 ∧
      shortcutStep (predB m e) = 2 ^ (e - 1) * m ∧
      shortcutStep (4 * predB m e + 1) = 2 ^ (e + 1) * m := by
  obtain ⟨-, h61, h2, -, hT, hTc, -, -⟩ := TwoFractionLemmas.pred_facts m e he h9
  exact ⟨by show (2 ^ e * m - 1) / 3 % 2 = 1; omega, h2, hT, hTc⟩

/-- Some eligible exponent has both branches off the forward orbit of `m`. -/
theorem exists_off_orbit {m : ℕ} (hm : m % 2 = 1) (h3 : m % 3 ≠ 0) :
    ∃ e, BjDefinitions.Eligible m e ∧ (∀ k, shortcutStep^[k] m ≠ predB m e) ∧
      ∀ k, shortcutStep^[k] m ≠ 4 * predB m e + 1 := by
  obtain ⟨e, he2, he7, h9, h9'⟩ := eligible hm h3
  obtain ⟨bo, co, bT, cT⟩ := branch_facts (by omega : 1 ≤ e) h9
  obtain ⟨bo', co', bT', cT'⟩ := branch_facts (by omega : 1 ≤ e + 6) h9'
  by_cases hoff : (∀ k, shortcutStep^[k] m ≠ predB m e) ∧
      ∀ k, shortcutStep^[k] m ≠ 4 * predB m e + 1
  · exact ⟨e, eligible_of he2 (by omega) h9, hoff⟩
  · refine ⟨e + 6, eligible_of (by omega) (by omega) h9', ?_, ?_⟩
    · intro k hk
      apply hoff
      constructor
      · intro k' hk'
        have := orbit_same_exponent bo bo' bT bT' hk' hk
        omega
      · intro k' hk'
        have := orbit_same_exponent co bo' cT bT' hk' hk
        omega
    · intro k hk
      apply hoff
      constructor
      · intro k' hk'
        have := orbit_same_exponent bo co' bT cT' hk' hk
        omega
      · intro k' hk'
        have := orbit_same_exponent co co' cT cT' hk' hk
        omega

/-! ## Reaching an off-orbit branch is a first arrival -/

/-- An odd start `n > m` (other than `w`) reaching an off-orbit branch `w` of the least bad `m`
arrives at `m` first through `w`. -/
theorem arrives_of_reach {m w f n s : ℕ} (hm : Bad m) (hleast : ∀ x, Bad x → m ≤ x)
    (hw : shortcutStep w = 2 ^ f * m) (hoff : ∀ k, shortcutStep^[k] m ≠ w)
    (hn : n % 2 = 1) (hnm : m < n) (hnw : n ≠ w) (hs : shortcutStep^[s] n = w) :
    ArrivesVia m w n (s + f + 1) := by
  have hm5 := bad_ge_five hm
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · rw [iterate_zero_apply] at hs; exact absurd hs hnw
    · exact h
  have hend : shortcutStep^[f + 1] w = m := by
    have := chain hw (le_refl f)
    rwa [Nat.sub_self, pow_zero, one_mul] at this
  have hlate : ∀ i, i < f → shortcutStep^[s + 1 + i] n = 2 ^ (f - i) * m := by
    intro i hi
    rw [show s + 1 + i = (i + 1) + s by ring, iterate_add_apply, hs, chain hw hi.le]
  refine ⟨?_, ?_, s, hs1, by omega, hs, ?_⟩
  · rw [show s + f + 1 = (f + 1) + s by ring, iterate_add_apply, hs, hend]
  · intro u hu
    by_cases hus : u ≤ s
    · have hreach : shortcutStep^[s - u] (shortcutStep^[u] n) = w := by
        rw [← iterate_add_apply, Nat.sub_add_cancel hus, hs]
      have hreachm : shortcutStep^[(f + 1) + (s - u)] (shortcutStep^[u] n) = m := by
        rw [iterate_add_apply, hreach, hend]
      have hne : shortcutStep^[u] n ≠ m := fun h => hoff (s - u) (by rw [← h]; exact hreach)
      rcases u with _ | u
      · rw [iterate_zero_apply]; exact hnm
      · have hle := not_lt_of_least hleast (shortcutIterate_pos (by omega) _)
          (iter_mod_three hn u) (fails_of_reach hreachm hm.2.2 (by omega))
        omega
    · obtain ⟨i, rfl⟩ : ∃ i, u = s + 1 + i := ⟨u - s - 1, by omega⟩
      rw [hlate i (by omega)]
      have h2 : 2 ≤ 2 ^ (f - i) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (f - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
  · intro u hu1 hu2
    obtain ⟨i, rfl⟩ : ∃ i, u = s + 1 + i := ⟨u - s - 1, by omega⟩
    rw [hlate i (by omega), Nat.even_iff]
    obtain ⟨g, hg⟩ : ∃ g, f - i = g + 1 := ⟨f - i - 1, by omega⟩
    rw [hg, pow_succ, mul_comm (2 ^ g) 2, mul_assoc]
    omega

open Classical in
/-- `(m, e)` lies in `BjDefinitions.pairs j` once `m^512 ≤ 2^j`. -/
theorem mem_pairs_of {m e j : ℕ} (hm : Bad m) (hleast : ∀ x, Bad x → m ≤ x)
    (he : BjDefinitions.Eligible m e) (hj : m ^ 512 ≤ 2 ^ j) : (m, e) ∈ BjDefinitions.pairs j := by
  have hm5 := bad_ge_five hm
  have hm2 := hm.1
  have hm3 := hm.2.1
  have hlt : m < 2 ^ j := lt_of_lt_of_le
    (by calc m = m ^ 1 := (pow_one m).symm
          _ < m ^ 512 := Nat.pow_lt_pow_right (by omega) (by norm_num)) hj
  have hcop : Nat.Coprime m 6 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.coprime_mul_iff_right]
    exact ⟨(Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))),
      (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)))⟩
  have he13 : e < 14 := by have : e ≤ 13 := he.2.1; omega
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hlt, Finset.mem_range.2 he13⟩,
    (show 1 < m by omega), hcop, hj, H_of_least hm hleast j, he⟩

/-- The setup of n-a3364890cb from a failing start: a least bad `m`, an eligible `e` whose branches
`b = predB m e` and `c = 4 b + 1` are off the orbit of `m`, membership of `(m, e)` in every
`pairs j` with `m^512 ≤ 2^j`, and first arrivals through `b` and `c` for every odd start above `m`
that reaches them. -/
theorem least_failure_setup {n : ℕ} (hn : 0 < n) (hfail : ¬ ReachesOne n) :
    ∃ m e, Bad m ∧ (∀ x, Bad x → m ≤ x) ∧ 5 ≤ m ∧ BjDefinitions.Eligible m e ∧
      (∀ j, m ^ 512 ≤ 2 ^ j → (m, e) ∈ BjDefinitions.pairs j) ∧
      (∀ x s, x % 2 = 1 → m < x → x ≠ predB m e → shortcutStep^[s] x = predB m e →
        ArrivesVia m (predB m e) x (s + e)) ∧
      (∀ x s, x % 2 = 1 → m < x → x ≠ 4 * predB m e + 1 →
        shortcutStep^[s] x = 4 * predB m e + 1 →
        ArrivesVia m (4 * predB m e + 1) x (s + e + 2)) := by
  obtain ⟨m, hm, hleast⟩ := exists_least_bad (exists_bad hn ((sFails_iff n).2 hfail))
  have hm5 := bad_ge_five hm
  obtain ⟨e, he, hoffb, hoffc⟩ := exists_off_orbit hm.1 hm.2.1
  have he1 : 1 ≤ e := by have : 2 ≤ e := he.1; omega
  obtain ⟨-, -, bT, cT⟩ := branch_facts he1 he.2.2
  refine ⟨m, e, hm, hleast, hm5, he, fun j hj => mem_pairs_of hm hleast he hj, ?_, ?_⟩
  · intro x s hx hxm hxb hs
    have := arrives_of_reach hm hleast bT hoffb hx hxm hxb hs
    rwa [show s + (e - 1) + 1 = s + e by omega] at this
  · intro x s hx hxm hxc hs
    have := arrives_of_reach hm hleast cT hoffc hx hxm hxc hs
    rwa [show s + (e + 1) + 1 = s + e + 2 by omega] at this

#print axioms CollatzConjecture.TwoBranchLeastFailure.sFails_iff
#print axioms CollatzConjecture.TwoBranchLeastFailure.exists_bad
#print axioms CollatzConjecture.TwoBranchLeastFailure.least_persistent
#print axioms CollatzConjecture.TwoBranchLeastFailure.H_of_least
#print axioms CollatzConjecture.TwoBranchLeastFailure.orbit_same_exponent
#print axioms CollatzConjecture.TwoBranchLeastFailure.exists_off_orbit
#print axioms CollatzConjecture.TwoBranchLeastFailure.arrives_of_reach
#print axioms CollatzConjecture.TwoBranchLeastFailure.mem_pairs_of
#print axioms CollatzConjecture.TwoBranchLeastFailure.least_failure_setup

end CollatzConjecture.TwoBranchLeastFailure
