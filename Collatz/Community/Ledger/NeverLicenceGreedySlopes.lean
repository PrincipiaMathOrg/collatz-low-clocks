import Mathlib
import Collatz.Community.Ledger.WidthForestCore

/-!
# NeverLicenceGreedySlopes

NEVER sibling clock and bounded width, adjacent licence non-forcing, greedy gamma raise and the tertiary deep-extension slope (bundled landing).
Sections: NeverSiblingClock, NeverWidthBounded, AdjacentLicenceNonForcing, GreedyGammaRaise, TertiaryDeepExtensionSlope.
Each section keeps its own namespace `CollatzConjecture.<Section>`.
-/

/-! ## Part NeverSiblingClock -/
/-! Sibling certificates need linearly growing clocks (`lean-9d132a78c638` part (2),
`n-4aeb483a2a` §2).

Work in `ℚ` with the `2`-adic valuation. The shortcut map `T x = (3x+1)/2` at odd `x`
(`x ≠ 0`, `v₂ x = 0`) and `x/2` otherwise. On `2`-integral rationals this is the usual map on
`ℤ₂ ∩ ℚ`. `cnt j x` counts the odd inputs among the first `j`.
* `agree` (word agreement): if the orbit of `x` avoids `0` with `v₂(T^j x) ≤ V` for all `j`,
  and `y ≠ x`, then for `j ≤ v₂(y-x) - V` we have `T^j y - T^j x = 3^(cnt j x)/2^j · (y-x)`,
  equal odd counts, and equal parities at every step `i < j`.
* `sibling_agree`: for an affine label `X + Y t` with `v₂ Y = 0` and `t` in the sibling
  `v₂(t - t0) = d - 1`, the parity word at `t` agrees with that at `t0` before step `d - 1 - V`.
* `hop_transfer`, `walk_transfer`, `clock_lower` (Theorem 2): a hop identifying two labels at
  step `M ≤ d - 1 - V` with equal coefficients `3^o Y` at `t` is the same hop at `t0`. So if
  the labels are separated at `t0` (no walk), every walk closing the sibling uses a hop with
  `M ≥ d - V`. -/

namespace CollatzConjecture.NeverSiblingClock
open Function

noncomputable section

/-- Odd in `ℤ₂`: nonzero `2`-adic unit. -/
def odd2 (x : ℚ) : Prop := x ≠ 0 ∧ padicValRat 2 x = 0

instance : DecidablePred odd2 := fun x => inferInstanceAs (Decidable (x ≠ 0 ∧ _))

/-- The shortcut map on `ℚ` (meaningful on `2`-integral rationals). -/
def Tq (x : ℚ) : ℚ := if odd2 x then (3 * x + 1) / 2 else x / 2

/-- Odd inputs among the first `j`. -/
def cnt : ℕ → ℚ → ℕ
  | 0, _ => 0
  | j + 1, x => cnt j x + if odd2 (Tq^[j] x) then 1 else 0

lemma val_scale {δ : ℚ} (hδ : δ ≠ 0) (c j : ℕ) :
    padicValRat 2 (3 ^ c / 2 ^ j * δ) = padicValRat 2 δ - j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : padicValRat 2 (3 : ℚ) = 0 := by
    rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by norm_num)]; rfl
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
  rw [padicValRat.mul (by positivity) hδ, padicValRat.div (by positivity) (by positivity),
    padicValRat.pow, padicValRat.pow, h3, h2]
  ring

theorem agree {x y : ℚ} {V : ℤ} (hx : ∀ j, Tq^[j] x ≠ 0 ∧ padicValRat 2 (Tq^[j] x) ≤ V)
    (hδ : y - x ≠ 0) :
    ∀ j : ℕ, (j : ℤ) ≤ padicValRat 2 (y - x) - V →
      Tq^[j] y - Tq^[j] x = 3 ^ cnt j x / 2 ^ j * (y - x) ∧ cnt j y = cnt j x ∧
        ∀ i < j, (odd2 (Tq^[i] y) ↔ odd2 (Tq^[i] x)) := by
  intro j
  induction j with
  | zero => intro _; simp [cnt]
  | succ j ih =>
    intro hj
    obtain ⟨hd, hc, hp⟩ := ih (by omega)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨ha0, haV⟩ := hx j
    have hD0 : 3 ^ cnt j x / 2 ^ j * (y - x) ≠ 0 := by positivity
    have vD := val_scale hδ (cnt j x) j
    have hb : Tq^[j] y = Tq^[j] x + 3 ^ cnt j x / 2 ^ j * (y - x) := by rw [← hd]; ring
    have hlt : padicValRat 2 (Tq^[j] x) < padicValRat 2 (3 ^ cnt j x / 2 ^ j * (y - x)) := by
      rw [vD]; omega
    have hb0 : Tq^[j] y ≠ 0 := by
      intro h0
      have e : 3 ^ cnt j x / 2 ^ j * (y - x) = -Tq^[j] x := by rw [hb] at h0; linarith
      rw [e, padicValRat.neg] at hlt; exact lt_irrefl _ hlt
    have hvb : padicValRat 2 (Tq^[j] y) = padicValRat 2 (Tq^[j] x) := by
      rw [hb]; exact padicValRat.add_eq_of_lt (hb ▸ hb0) ha0 hD0 hlt
    have hpar : odd2 (Tq^[j] y) ↔ odd2 (Tq^[j] x) := by
      unfold odd2; rw [hvb]; exact ⟨fun h => ⟨ha0, h.2⟩, fun h => ⟨hb0, h.2⟩⟩
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · rw [iterate_succ_apply', iterate_succ_apply']
      by_cases ho : odd2 (Tq^[j] x)
      · rw [show Tq (Tq^[j] y) = (3 * Tq^[j] y + 1) / 2 from if_pos (hpar.mpr ho),
          show Tq (Tq^[j] x) = (3 * Tq^[j] x + 1) / 2 from if_pos ho]
        simp only [cnt, if_pos ho, pow_succ]
        rw [show (3 * Tq^[j] y + 1) / 2 - (3 * Tq^[j] x + 1) / 2 = 3 / 2 * (Tq^[j] y - Tq^[j] x) by ring,
          hd]
        ring
      · rw [show Tq (Tq^[j] y) = Tq^[j] y / 2 from if_neg (fun h => ho (hpar.mp h)),
          show Tq (Tq^[j] x) = Tq^[j] x / 2 from if_neg ho]
        simp only [cnt, if_neg ho, add_zero, pow_succ]
        rw [show Tq^[j] y / 2 - Tq^[j] x / 2 = (Tq^[j] y - Tq^[j] x) / 2 by ring, hd]
        ring
    · simp only [cnt, hc]
      by_cases ho : odd2 (Tq^[j] x)
      · rw [if_pos (hpar.mpr ho), if_pos ho]
      · rw [if_neg (fun h => ho (hpar.mp h)), if_neg ho]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      exacts [hp i hi, hpar]

/-- Sibling version for an affine label `X + Y t` with odd slope. -/
theorem sibling_agree {X Y t t0 : ℚ} {V d : ℤ} (hY : Y ≠ 0) (hY2 : padicValRat 2 Y = 0)
    (ht : t ≠ t0) (htd : padicValRat 2 (t - t0) = d - 1)
    (hx : ∀ j, Tq^[j] (X + Y * t0) ≠ 0 ∧ padicValRat 2 (Tq^[j] (X + Y * t0)) ≤ V)
    (j : ℕ) (hj : (j : ℤ) ≤ d - 1 - V) :
    Tq^[j] (X + Y * t) - Tq^[j] (X + Y * t0) = 3 ^ cnt j (X + Y * t0) / 2 ^ j * (Y * (t - t0)) ∧
      cnt j (X + Y * t) = cnt j (X + Y * t0) ∧
      ∀ i < j, (odd2 (Tq^[i] (X + Y * t)) ↔ odd2 (Tq^[i] (X + Y * t0))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have e : X + Y * t - (X + Y * t0) = Y * (t - t0) := by ring
  have hne : Y * (t - t0) ≠ 0 := mul_ne_zero hY (sub_ne_zero.mpr ht)
  have hv : padicValRat 2 (Y * (t - t0)) = d - 1 := by
    rw [padicValRat.mul hY (sub_ne_zero.mpr ht), hY2, htd]; ring
  have := agree hx (by rw [e]; exact hne) j (by rw [e, hv]; omega)
  rwa [e] at this

variable {ι : Type*} (X Y : ι → ℚ)

/-- Labels `X i + Y i t`. -/
def lab (i : ι) (t : ℚ) : ℚ := X i + Y i * t

/-- A hop identifying labels `a, b` at step `M ≤ B` with equal coefficients `3^o Y`. -/
def Hop (t : ℚ) (B : ℤ) (a b : ι) : Prop :=
  ∃ M : ℕ, (M : ℤ) ≤ B ∧ 3 ^ cnt M (lab X Y a t) * Y a = 3 ^ cnt M (lab X Y b t) * Y b ∧
    Tq^[M] (lab X Y a t) = Tq^[M] (lab X Y b t)

variable {X Y} {t t0 : ℚ} {V d : ℤ}

theorem hop_transfer (hY : ∀ i, Y i ≠ 0) (hY2 : ∀ i, padicValRat 2 (Y i) = 0)
    (ht : t ≠ t0) (htd : padicValRat 2 (t - t0) = d - 1)
    (hx : ∀ i j, Tq^[j] (lab X Y i t0) ≠ 0 ∧ padicValRat 2 (Tq^[j] (lab X Y i t0)) ≤ V)
    {a b : ι} (h : Hop X Y t (d - 1 - V) a b) : Hop X Y t0 (d - 1 - V) a b := by
  obtain ⟨M, hM, hk, he⟩ := h
  obtain ⟨da, ca, -⟩ := sibling_agree (hY a) (hY2 a) ht htd (hx a) M hM
  obtain ⟨db, cb, -⟩ := sibling_agree (hY b) (hY2 b) ht htd (hx b) M hM
  unfold lab at hk he
  rw [ca, cb] at hk
  refine ⟨M, hM, by simpa only [lab] using hk, ?_⟩
  simp only [lab]
  have : Tq^[M] (X a + Y a * t0) - Tq^[M] (X b + Y b * t0) =
      Tq^[M] (X a + Y a * t) - Tq^[M] (X b + Y b * t) := by
    rw [show Tq^[M] (X a + Y a * t) = Tq^[M] (X a + Y a * t0) +
        3 ^ cnt M (X a + Y a * t0) / 2 ^ M * (Y a * (t - t0)) by rw [← da]; ring,
      show Tq^[M] (X b + Y b * t) = Tq^[M] (X b + Y b * t0) +
        3 ^ cnt M (X b + Y b * t0) / 2 ^ M * (Y b * (t - t0)) by rw [← db]; ring]
    have : 3 ^ cnt M (X a + Y a * t0) / 2 ^ M * (Y a * (t - t0)) =
        3 ^ cnt M (X b + Y b * t0) / 2 ^ M * (Y b * (t - t0)) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_assoc, ← mul_assoc, hk]
    rw [this]; ring
  rw [he, sub_self] at this
  exact sub_eq_zero.mp this

theorem walk_transfer (hY : ∀ i, Y i ≠ 0) (hY2 : ∀ i, padicValRat 2 (Y i) = 0)
    (ht : t ≠ t0) (htd : padicValRat 2 (t - t0) = d - 1)
    (hx : ∀ i j, Tq^[j] (lab X Y i t0) ≠ 0 ∧ padicValRat 2 (Tq^[j] (lab X Y i t0)) ≤ V) {a b : ι}
    (w : Relation.ReflTransGen (Hop X Y t (d - 1 - V)) a b) :
    Relation.ReflTransGen (Hop X Y t0 (d - 1 - V)) a b :=
  by
    induction w with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (hop_transfer hY hY2 ht htd hx h)

/-- Theorem 2: if `a, b` are separated at `t0` by hops of any clock, no walk of hops with
clocks `M ≤ d - 1 - V` joins them on the sibling; a closing walk needs a hop with `M ≥ d - V`. -/
theorem clock_lower (hY : ∀ i, Y i ≠ 0) (hY2 : ∀ i, padicValRat 2 (Y i) = 0)
    (ht : t ≠ t0) (htd : padicValRat 2 (t - t0) = d - 1)
    (hx : ∀ i j, Tq^[j] (lab X Y i t0) ≠ 0 ∧ padicValRat 2 (Tq^[j] (lab X Y i t0)) ≤ V) {a b : ι}
    (sep : ∀ B, ¬ Relation.ReflTransGen (Hop X Y t0 B) a b) :
    ¬ Relation.ReflTransGen (Hop X Y t (d - 1 - V)) a b :=
  fun w => sep _ (walk_transfer hY hY2 ht htd hx w)

end

end CollatzConjecture.NeverSiblingClock

/-! ## Part NeverWidthBounded -/
/-! NEVER set finiteness via width (`lean-9d132a78c638` part (1), `n-4aeb483a2a` Theorem 1).

On an abstract binary forest (`WidthForestCore.Forest`, hereditary open nodes), with `N` the
points on infinite open paths and `R_d = RN F d` the number of depth-`d` cylinders meeting `N`
(the open cylinders after hereditary closure): `R_d` is nondecreasing
(`WidthForestCore.RN_mono`); `R_d → |N|` for finite `N` and `R_d → ∞` otherwise
(`RN_finite`, `RN_infinite`). The branching formula `R_(d+1) - R_d = #{both children meet N}`
is `WidthForestBranch.branching`. This file adds `finite_iff_bounded` (`N` is finite iff `R_d` is
bounded) and `exceed` (if `R_d` exceeds `k` at some depth, then `N` has more than `k` points,
or is infinite). -/

namespace CollatzConjecture.NeverWidthBounded
open CollatzConjecture.WidthForestCore

theorem finite_iff_bounded (F : Forest) : (N F).Finite ↔ ∃ B, ∀ d, RN F d ≤ B := by
  constructor
  · intro h; exact ⟨_, (RN_finite F h).1⟩
  · rintro ⟨B, hB⟩
    by_contra hinf
    obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp
      ((Filter.tendsto_atTop.mp (RN_infinite F hinf)) (B + 1))
    have := hd d le_rfl
    have := hB d
    omega

theorem exceed (F : Forest) {k d : ℕ} (h : k < RN F d) : (N F).Infinite ∨ k < (N F).ncard := by
  by_cases hf : (N F).Finite
  · exact Or.inr (lt_of_lt_of_le h ((RN_finite F hf).1 d))
  · exact Or.inl hf

end CollatzConjecture.NeverWidthBounded

/-! ## Part AdjacentLicenceNonForcing -/
/-!
# Adjacent licences do not force the middle licence

Spec: part lean-039cda36050b, note n-c4bfabc671.

Licence balls are `U r a = {v | v ≡ r a [ZMOD 3^(2a+125)]}` over an index set
`I`. Then:

* `forcing_iff_RC`: adjacent forcing (licences at `h-1` and `h+1` give one at
  `h`, for all `h`) is equivalent to the residue-covering property `RC`.
* `not_forcing_example`: with the actual precisions, the centres `I = {0,1}`,
  `r 0 = 0`, `r 1 = 2` violate forcing at `h = 1`, so `RC` is a genuine extra
  hypothesis on the centre sequence.
* `ball_excludes`: a ball of precision `l ≥ 1` centred at `h ± 1` misses `h`.
* Finite model mod `3^6`: `U = {x | x mod 9 ∈ {0,2}}` has 162 points; every
  `h ≡ 1 mod 9` has both neighbours in `U` and `h ∉ U`; there are 81 such
  `h` mod 729.

No row-314 callback is discharged.
-/

namespace CollatzConjecture.AdjacentLicenceNonForcing

/-- The licence ball of index `a`, precision `2a+125`. -/
def U (r : ℕ → ℤ) (a : ℕ) : Set ℤ := {v | v ≡ r a [ZMOD 3 ^ (2*a+125)]}

/-- `h` carries some licence. -/
def Lic (I : Set ℕ) (r : ℕ → ℤ) (h : ℤ) : Prop := ∃ a ∈ I, h ∈ U r a

/-- Adjacent forcing for every `h`. -/
def Forcing (I : Set ℕ) (r : ℕ → ℤ) : Prop :=
  ∀ h : ℤ, Lic I r (h-1) → Lic I r (h+1) → Lic I r h

/-- Residue covering of the centre sequence. -/
def RC (I : Set ℕ) (r : ℕ → ℤ) : Prop :=
  ∀ (h : ℤ) (am ap : ℕ), am ∈ I → ap ∈ I → h-1 ∈ U r am → h+1 ∈ U r ap →
    ∃ a ∈ I, h ∈ U r a

theorem forcing_iff_RC (I : Set ℕ) (r : ℕ → ℤ) : Forcing I r ↔ RC I r := by
  constructor
  · intro hF h am ap ham hap hm hp
    exact hF h ⟨am, ham, hm⟩ ⟨ap, hap, hp⟩
  · rintro hR h ⟨am, ham, hm⟩ ⟨ap, hap, hp⟩
    exact hR h am ap ham hap hm hp

/-- `3^l` does not divide `±1` once `l ≥ 1`. -/
theorem not_dvd_one {l : ℕ} (hl : 1 ≤ l) : ¬ (3:ℤ)^l ∣ 1 := by
  intro h
  have h3 : (3:ℤ) ∣ 1 := (dvd_pow_self 3 (by omega)).trans h
  omega

/-- A ball of precision `l ≥ 1` centred at `h - 1` or `h + 1` misses `h`. -/
theorem ball_excludes (h : ℤ) {l : ℕ} (hl : 1 ≤ l) :
    ¬ h ≡ h - 1 [ZMOD 3^l] ∧ ¬ h ≡ h + 1 [ZMOD 3^l] := by
  constructor
  · intro hc
    have := (Int.ModEq.dvd hc.symm)
    rw [show h - (h - 1) = 1 by ring] at this
    exact not_dvd_one hl this
  · intro hc
    have := (Int.ModEq.dvd hc)
    rw [show h + 1 - h = 1 by ring] at this
    exact not_dvd_one hl this

/-- Centres `0` and `2` at indices `0` and `1`. -/
def r2 : ℕ → ℤ := fun a => if a = 1 then 2 else 0

theorem not_forcing_example : ¬ Forcing {0, 1} r2 := by
  intro hF
  obtain ⟨a, ha, hU⟩ := hF 1 ⟨0, by simp, by simp [U, r2]⟩
    ⟨1, by simp, by simp [U, r2]⟩
  have ha' : a = 0 ∨ a = 1 := by simpa using ha
  rcases ha' with rfl | rfl
  · have hd := Int.ModEq.dvd (show (1:ℤ) ≡ 0 [ZMOD 3^(2*0+125)] by simpa [U, r2] using hU)
    exact not_dvd_one (l := 2*0+125) (by omega) (by simpa using dvd_neg.mpr hd)
  · have hd := Int.ModEq.dvd (show (1:ℤ) ≡ 2 [ZMOD 3^(2*1+125)] by simpa [U, r2] using hU)
    exact not_dvd_one (l := 2*1+125) (by omega) (by simpa using hd)

theorem not_RC_example : ¬ RC {0, 1} r2 :=
  fun h => not_forcing_example ((forcing_iff_RC _ _).mpr h)

/-! ### Finite model modulo `3^6` -/

/-- Membership in `U = {x | x mod 9 ∈ {0, 2}}`. -/
def inU (x : ℕ) : Bool := x % 9 = 0 || x % 9 = 2

theorem card_U : ((Finset.range 729).filter fun x => inU x).card = 162 := by decide +kernel

/-- Residues `h` mod 729 whose two neighbours are in `U` but `h` is not. -/
theorem card_violations :
    ((Finset.range 729).filter fun h =>
      inU ((h + 728) % 729) && inU ((h + 1) % 729) && !inU h).card = 81 := by decide +kernel

theorem violation_of_mod_nine {h : ℤ} (h1 : h % 9 = 1) :
    (h - 1) % 9 = 0 ∧ (h + 1) % 9 = 2 ∧ h % 9 ≠ 0 ∧ h % 9 ≠ 2 := by omega

end CollatzConjecture.AdjacentLicenceNonForcing

/-! ## Part GreedyGammaRaise -/
/-! Greedy-gamma raise criterion for the `(k,c)` state machine (`lean-97f901b9bbb9`, spec
`n-7f37e36936` §§1-2, setup `n-ec82060109`).

State `β = -c/3^k > 0`, `ε = 3^{-k}`, `v = v₂ c`. Halve `β ↦ β/2`, raise `β ↦ (3β+1-ε)/2`
(valuation `v'` after it). Potential `Φ = 2k + log₂(β+1) + γ·min(v,4)`. Greedy (at `v ≥ 1`)
raises iff `Φ` after a raise is strictly smaller than after a halve. Proved here:
(1) `phi_gap`: `Φ_halve - Φ_raise = log₂((β+2)/(3β+3-ε)) + γ D`, `D = min(v-1,4) - min(v',4)`;
for `γ = 3/2`, `gap_pos_iff`: the gap is positive iff `(3β+3-ε)^2 < 2^(3D) (β+2)^2`
(`GreedyRaise`, the exact surrogate without logs);
(2) `no_raise_of_D_nonpos`, `raise_D`: a greedy raise has `D ≥ 1`, hence `v' ≤ 3` and `v ≥ 2`
(no re-entering raises);
(3) `raise_of_two_le_D`: `D ≥ 2` forces a raise; the `D = 1` window `raise_D_one_small`
(`β ≤ 15`) and `halve_D_one_large` (`β ≥ 18`, `ε ≤ 1/3`);
(4) `v3_odd`, `v3_even`, `v_ge3_ne1`: at `v = 3` the raise lands at `v' = 0` for odd `k` and at
`v' ≥ 2` for even `k`, so greedy raises at a `v = 3` state iff `k` is odd (`greedy_v3`). Of two
`v = 3` states whose clocks `k` differ by one, greedy raises at one (`escape_two`).
No frequency or drift bound is claimed. -/

namespace CollatzConjecture.GreedyGammaRaise

/-- The exact log-free greedy test at `γ = 3/2`. -/
def GreedyRaise (β ε : ℝ) (D : ℤ) : Prop := (3 * β + 3 - ε) ^ 2 < (2 : ℝ) ^ (3 * D) * (β + 2) ^ 2

/-- Potential `Φ = 2k + log₂(β+1) + γ·min(v,4)`. -/
noncomputable def Phi (γ k β : ℝ) (v : ℕ) : ℝ := 2 * k + Real.logb 2 (β + 1) + γ * (min v 4 : ℕ)

theorem phi_gap (γ k β ε : ℝ) (v v' : ℕ) (hβ : 0 < β) (hε : ε < 3) :
    Phi γ k (β / 2) (v - 1) - Phi γ k ((3 * β + 1 - ε) / 2) v' =
      Real.logb 2 ((β + 2) / (3 * β + 3 - ε)) + γ * (((min (v - 1) 4 : ℕ) : ℝ) - (min v' 4 : ℕ)) := by
  have h1 : β / 2 + 1 ≠ 0 := by positivity
  have h2 : (3 * β + 1 - ε) / 2 + 1 ≠ 0 := by intro h; linarith
  have h3 : 3 * β + 3 - ε ≠ 0 := by intro h; linarith
  have : (β + 2) / (3 * β + 3 - ε) = (β / 2 + 1) / ((3 * β + 1 - ε) / 2 + 1) := by
    field_simp; ring
  rw [this, Real.logb_div h1 h2]
  unfold Phi; ring

theorem gap_pos_iff {β ε : ℝ} (D : ℤ) (hβ : 0 < β) (hε : ε < 3) :
    0 < Real.logb 2 ((β + 2) / (3 * β + 3 - ε)) + 3 / 2 * D ↔ GreedyRaise β ε D := by
  have hA : 0 < 3 * β + 3 - ε := by linarith
  have hx : 0 < (β + 2) / (3 * β + 3 - ε) := by positivity
  have hp : (0 : ℝ) < 2 ^ (3 * D) := by positivity
  have key : Real.logb 2 (((β + 2) / (3 * β + 3 - ε)) ^ 2 * (2 : ℝ) ^ (3 * D)) =
      2 * (Real.logb 2 ((β + 2) / (3 * β + 3 - ε)) + 3 / 2 * D) := by
    rw [Real.logb_mul (by positivity) hp.ne', Real.logb_pow, ← Real.rpow_intCast,
      Real.logb_rpow (by norm_num) (by norm_num)]
    push_cast; ring
  have e : ((β + 2) / (3 * β + 3 - ε)) ^ 2 * (2 : ℝ) ^ (3 * D) =
      (2 ^ (3 * D) * (β + 2) ^ 2) / (3 * β + 3 - ε) ^ 2 := by
    rw [div_pow]; ring
  constructor
  · intro h
    have : 0 < Real.logb 2 (((β + 2) / (3 * β + 3 - ε)) ^ 2 * (2 : ℝ) ^ (3 * D)) := by
      rw [key]; linarith
    rw [Real.logb_pos_iff (by norm_num) (by positivity), e, one_lt_div (by positivity)] at this
    exact this
  · intro h
    have : 0 < Real.logb 2 (((β + 2) / (3 * β + 3 - ε)) ^ 2 * (2 : ℝ) ^ (3 * D)) := by
      rw [Real.logb_pos_iff (by norm_num) (by positivity), e, one_lt_div (by positivity)]
      exact h
    rw [key] at this; linarith

/-- (2) `D ≤ 0` forces a halve. -/
theorem no_raise_of_D_nonpos {β ε : ℝ} {D : ℤ} (hβ : 0 < β) (hε : ε ≤ 1) (hD : D ≤ 0) :
    ¬ GreedyRaise β ε D := by
  unfold GreedyRaise
  have hp : (2 : ℝ) ^ (3 * D) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have h0 : (0 : ℝ) ≤ 2 ^ (3 * D) := by positivity
  have : (β + 2) ^ 2 ≤ (3 * β + 3 - ε) ^ 2 := by nlinarith
  nlinarith

/-- (2) A greedy raise has `D ≥ 1`, so it lands at `v' ≤ 3`, and it happens only at `v ≥ 2`. -/
theorem raise_D {β ε : ℝ} {v v' : ℕ} (hβ : 0 < β) (hε : ε ≤ 1)
    (h : GreedyRaise β ε ((min (v - 1) 4 : ℕ) - (min v' 4 : ℕ))) : v' ≤ 3 ∧ 2 ≤ v := by
  by_contra hc
  exact no_raise_of_D_nonpos hβ hε (by omega) h

/-- (3) `D ≥ 2` forces a raise. -/
theorem raise_of_two_le_D {β ε : ℝ} {D : ℤ} (hβ : 0 < β) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hD : 2 ≤ D) : GreedyRaise β ε D := by
  unfold GreedyRaise
  have hp : (64 : ℝ) ≤ 2 ^ (3 * D) := by
    calc (64 : ℝ) = 2 ^ (6 : ℤ) := by norm_num
      _ ≤ 2 ^ (3 * D) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  nlinarith

theorem raise_D_one_small {β ε : ℝ} (hβ : 0 < β) (hβ15 : β ≤ 15) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    GreedyRaise β ε 1 := by
  unfold GreedyRaise; norm_num; nlinarith

theorem halve_D_one_large {β ε : ℝ} (hβ : 18 ≤ β) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    ¬ GreedyRaise β ε 1 := by
  unfold GreedyRaise; norm_num; nlinarith

/-! ### (4) Raise valuations in integers: `b = -c`, raise `b ↦ (3b + 3^k - 1)/2`. -/

lemma three_pow_mod (k : ℕ) : (k % 2 = 0 ∧ 3 ^ k % 16 = 1) ∨ (k % 2 = 0 ∧ 3 ^ k % 16 = 9) ∨
    (k % 2 = 1 ∧ 3 ^ k % 16 = 3) ∨ (k % 2 = 1 ∧ 3 ^ k % 16 = 11) := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; generalize 3 ^ k = X at ih ⊢; omega

theorem v3_odd {k b : ℕ} (hb : b % 16 = 8) (hk : k % 2 = 1) : (3 * b + 3 ^ k - 1) / 2 % 2 = 1 := by
  have := three_pow_mod k; generalize 3 ^ k = X at this ⊢; omega

theorem v3_even {k b : ℕ} (hb : b % 16 = 8) (hk : k % 2 = 0) : 4 ∣ (3 * b + 3 ^ k - 1) / 2 := by
  have := three_pow_mod k; generalize 3 ^ k = X at this ⊢; omega

/-- `v ≥ 3` never lands at `v' = 1`. -/
theorem v_ge3_ne1 {k b : ℕ} (hb : 8 ∣ b) : (3 * b + 3 ^ k - 1) / 2 % 4 ≠ 2 := by
  have := three_pow_mod k; generalize 3 ^ k = X at this ⊢; omega

/-- At a `v = 3` state the greedy control raises iff `k` is odd. -/
theorem greedy_v3 {k b v' : ℕ} {β ε : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hb : b % 16 = 8) (hv' : 2 ^ min v' 4 ∣ (3 * b + 3 ^ k - 1) / 2)
    (hv'' : ¬ 2 ^ (v' + 1) ∣ (3 * b + 3 ^ k - 1) / 2) :
    GreedyRaise β ε ((min (3 - 1) 4 : ℕ) - (min v' 4 : ℕ)) ↔ k % 2 = 1 := by
  constructor
  · intro h
    by_contra hk
    have h4 := v3_even (k := k) hb (by omega)
    have : 2 ≤ v' := by
      by_contra hlt
      have h2 : 2 ^ (v' + 1) ∣ 4 := pow_dvd_pow 2 (by omega : v' + 1 ≤ 2)
      exact hv'' (dvd_trans h2 h4)
    exact no_raise_of_D_nonpos hβ hε1 (by omega) h
  · intro hk
    have h1 := v3_odd hb hk
    have : v' = 0 := by
      by_contra hne
      have : 2 ∣ 2 ^ min v' 4 := dvd_pow_self 2 (by omega)
      have := dvd_trans this hv'; omega
    subst this
    exact raise_of_two_le_D hβ hε hε1 (by norm_num)

/-- Two `v = 3` states at clocks `k` and `k+1`: greedy raises at one of them. -/
theorem escape_two (k : ℕ) : k % 2 = 1 ∨ (k + 1) % 2 = 1 := by omega

end CollatzConjecture.GreedyGammaRaise

/-! ## Part TertiaryDeepExtensionSlope -/
/-!
# Tertiary deep-extension slope identity and first-crossing reduction

Spec: part lean-fbe1f717aef7, note n-cfc3da9d0d (abstract core only).

1. `deficit`: with `γ = cK + d`, `θ = n - γ`, `l = n - 1` and
   `G₁ = c(K - δ) - l`, the price exponent gap is `(1 - θ) - G₁ = d + δc`.
2. `three_pow_dvd`, `residue_dvd`, `residue_unique`: from
   `2^l t + 1 = 3^(K-δ) V`, the residue `t mod 3^(K-δ)` is forced, and any word
   imposing `t ≡ r mod 3^f` with `f ≤ K - δ` has `3^f ∣ 2^l r + 1`.
3. `extension_slope`, `slope_ratio`: the canonical-plus-extension receiver has
   slope `2^(h₂-1) 3^(e-f₂)` in `U`, and its ratio against
   `2^(J+28)/3^21` is `2^(h₂-J-29) 3^(e+21-f₂)`. `near_miss`: the found
   pair `(r,b) = (-11,7)` gives `2187/2048 > 1`.
4. `first_crossing`: a gain sequence that stays `≤ T` through `K'` and exceeds
   `T` at `F` first crosses at some `f₀ > K'`, overshooting by at most one
   increment.

No DP search is formalized and no extension word is claimed to beat the
deficit. Neither row-314 callback is discharged.
-/

namespace CollatzConjecture.TertiaryDeepExtensionSlope

/-! ### 1. Canonical deficit -/

theorem deficit {c K δ d n γ θ l G₁ : ℝ} (hγ : γ = c*K + d) (hθ : θ = n - γ)
    (hl : l = n - 1) (hG : G₁ = c*(K - δ) - l) :
    (1 - θ) - G₁ = d + δ*c := by
  subst hγ hθ hl hG; ring

theorem deficit_ratio {c K δ d n γ θ l G₁ : ℝ} (hγ : γ = c*K + d) (hθ : θ = n - γ)
    (hl : l = n - 1) (hG : G₁ = c*(K - δ) - l) :
    (2:ℝ) ^ ((1 - θ) - G₁) = (2:ℝ) ^ (d + δ*c) := by
  rw [deficit hγ hθ hl hG]

/-! ### 2. Residue precision -/

theorem three_pow_dvd {l k : ℕ} {t V : ℤ} (h : 2^l*t + 1 = 3^k*V) :
    (3:ℤ)^k ∣ 2^l*t + 1 := ⟨V, h⟩

theorem residue_dvd {l k f : ℕ} {t V r : ℤ} (h : 2^l*t + 1 = 3^k*V) (hf : f ≤ k)
    (hr : t ≡ r [ZMOD 3^f]) : (3:ℤ)^f ∣ 2^l*r + 1 := by
  have h1 : (3:ℤ)^f ∣ 2^l*t + 1 := (pow_dvd_pow 3 hf).trans (three_pow_dvd h)
  have h2 : (3:ℤ)^f ∣ 2^l*t - 2^l*r := by
    rw [← mul_sub]; exact Dvd.dvd.mul_left (Int.ModEq.dvd hr.symm) _
  have := dvd_sub h1 h2
  rwa [show 2^l*t + 1 - (2^l*t - 2^l*r) = (2:ℤ)^l*r + 1 by ring] at this

theorem residue_unique {l k : ℕ} {t V r : ℤ} (h : 2^l*t + 1 = 3^k*V)
    (hr : (3:ℤ)^k ∣ 2^l*r + 1) : t ≡ r [ZMOD 3^k] := by
  have hcop : IsCoprime ((3:ℤ)^k) ((2:ℤ)^l) :=
    IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
  have hd : (3:ℤ)^k ∣ 2^l*(r - t) := by
    have := dvd_sub hr (three_pow_dvd h)
    rwa [show 2^l*r + 1 - (2^l*t + 1) = (2:ℤ)^l*(r - t) by ring] at this
  exact (Int.modEq_iff_dvd).mpr (hcop.dvd_of_dvd_mul_left hd)

/-! ### 3. Extension slope identity -/

theorem extension_slope {U A D₂ N₀ c : ℚ} {e f₂ h : ℕ}
    (hN : N₀ = (3^e*U - A)/2 - 1) (hc : c = (2^(h+1)*N₀ - D₂)/3^f₂) :
    c = 2^h * (3:ℚ)^((e:ℤ) - f₂) * U - (2^h*(A+2) + D₂)/3^f₂ := by
  subst hN hc
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  field_simp
  ring

theorem slope_ratio (a b c d : ℤ) :
    (2:ℚ)^a * 3^b / ((2:ℚ)^c / 3^d) = 2^(a - c) * 3^(b + d) := by
  rw [zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num)]
  field_simp

/-- The actual slope ratio with `h₂ = h + 1`. -/
theorem slope_ratio_actual (h e f₂ J : ℕ) :
    (2:ℚ)^(h:ℤ) * 3^((e:ℤ) - f₂) / ((2:ℚ)^((J:ℤ) + 28) / 3^(21:ℤ)) =
      2^(((h+1:ℕ):ℤ) - J - 29) * 3^((e:ℤ) + 21 - f₂) := by
  rw [slope_ratio]; push_cast; ring_nf

theorem near_miss : (2:ℚ)^(-11:ℤ) * 3^(7:ℤ) = 2187/2048 ∧ 1 < (2187/2048 : ℚ) := by
  constructor <;> norm_num

/-! ### 4. First-crossing reduction -/

theorem first_crossing {G : ℕ → ℝ} {T s : ℝ} {K' F : ℕ}
    (hpre : ∀ f ≤ K', G f ≤ T) (hF : T < G F) (hinc : ∀ f, G (f+1) ≤ G f + s) :
    ∃ f₀, K' < f₀ ∧ f₀ ≤ F ∧ T < G f₀ ∧ G f₀ ≤ T + s ∧ ∀ f < f₀, G f ≤ T := by
  classical
  have hex : ∃ f, T < G f := ⟨F, hF⟩
  set f₀ := Nat.find hex with hf₀
  have hspec : T < G f₀ := Nat.find_spec hex
  have hmin : ∀ f < f₀, G f ≤ T := fun f hf => not_lt.mp (Nat.find_min hex hf)
  have hK : K' < f₀ := by
    by_contra hle
    exact absurd (hpre f₀ (not_lt.mp hle)) (not_le.mpr hspec)
  refine ⟨f₀, hK, Nat.find_min' hex hF, hspec, ?_, hmin⟩
  obtain ⟨g, hg⟩ : ∃ g, f₀ = g + 1 := ⟨f₀ - 1, by omega⟩
  have := hinc g
  rw [← hg] at this
  have := hmin g (by omega)
  linarith

end CollatzConjecture.TertiaryDeepExtensionSlope
