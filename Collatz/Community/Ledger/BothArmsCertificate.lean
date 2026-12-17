import Collatz.Community.Ledger.Row314PrepaidRank
import Collatz.Community.Ledger.ThreeLowPairRank
import Collatz.Community.Ledger.PhiDonorObstruction
import Collatz.Community.Ledger.Row314FootData

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

namespace CollatzConjecture.BothArmsCertificate

/-- Invariance of `P` under one shortcut step iterates to every finite clock. -/
theorem invariant_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (k n : ℕ), P n ↔ P (shortcutStep^[k] n) := by
  intro k
  induction k with
  | zero =>
    intro n
    simp
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (ih (shortcutStep n))

/-- Both arms reach `1` in finitely many shortcut steps, so the comparison
`Q P b` (`P b ↔ P (9*b-1)`) holds for every shortcut-invariant `P`. -/
theorem q_of_both_reach_one {P : ℕ → Prop} {b : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hb : ∃ k, shortcutStep^[k] b = 1) (h9 : ∃ k, shortcutStep^[k] (9 * b - 1) = 1) :
    ThreeLowPairRank.Q P b := by
  obtain ⟨i, hi⟩ := hb
  obtain ⟨j, hj⟩ := h9
  show P b ↔ P (9 * b - 1)
  rw [invariant_iterate inv i b, hi, invariant_iterate inv j (9 * b - 1), hj]

/-- Both arms reach `1`, so `b` carries a prepaid `Certificate` at every
weight `W` (the helper hypothesis in the certificate is not needed). -/
theorem certificate_of_both_reach_one {b : ℕ}
    (hb : ∃ k, shortcutStep^[k] b = 1) (h9 : ∃ k, shortcutStep^[k] (9 * b - 1) = 1)
    (W : ℕ → ℕ) : Row314PrepaidRank.Certificate W b := by
  intro P inv _
  exact q_of_both_reach_one inv hb h9

theorem certificate_all_of_both_reach_one {b : ℕ}
    (hb : ∃ k, shortcutStep^[k] b = 1) (h9 : ∃ k, shortcutStep^[k] (9 * b - 1) = 1) :
    ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W b :=
  fun W => certificate_of_both_reach_one hb h9 W

/-! ## The `Phi <= 16` census members, `h < 400000` (recomputed exactly;
both arms reach `1`; step counts are the first hitting times). -/

/-- Census member `h = 6`: base `1810` reaches `1` in `46` steps;
`9*1810-1` reaches `1` in `30` steps. Hence a certificate at every weight. -/
theorem cert_census_6 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 1810 :=
  certificate_all_of_both_reach_one ⟨46, by decide⟩ ⟨30, by decide⟩

/-- Census member `h = 10`: base `2962` reaches `1` in `26` steps;
`9*2962-1` reaches `1` in `48` steps. Hence a certificate at every weight. -/
theorem cert_census_10 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 2962 :=
  certificate_all_of_both_reach_one ⟨26, by decide⟩ ⟨48, by decide⟩

/-- Census member `h = 50`: base `14482` reaches `1` in `68` steps;
`9*14482-1` reaches `1` in `33` steps. Hence a certificate at every weight. -/
theorem cert_census_50 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 14482 :=
  certificate_all_of_both_reach_one ⟨68, by decide⟩ ⟨33, by decide⟩

/-- Census member `h = 226`: base `65170` reaches `1` in `32` steps;
`9*65170-1` reaches `1` in `105` steps. Hence a certificate at every weight. -/
theorem cert_census_226 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 65170 :=
  certificate_all_of_both_reach_one ⟨32, by decide⟩ ⟨105, by decide⟩

/-- Census member `h = 266`: base `76690` reaches `1` in `29` steps;
`9*76690-1` reaches `1` in `121` steps. Hence a certificate at every weight. -/
theorem cert_census_266 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 76690 :=
  certificate_all_of_both_reach_one ⟨29, by decide⟩ ⟨121, by decide⟩

/-- Census member `h = 1508`: base `434386` reaches `1` in `33` steps;
`9*434386-1` reaches `1` in `149` steps. Hence a certificate at every weight. -/
theorem cert_census_1508 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 434386 :=
  certificate_all_of_both_reach_one ⟨33, by decide⟩ ⟨149, by decide⟩

/-- Census member `h = 6046`: base `1741330` reaches `1` in `35` steps;
`9*1741330-1` reaches `1` in `135` steps. Hence a certificate at every weight. -/
theorem cert_census_6046 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 1741330 :=
  certificate_all_of_both_reach_one ⟨35, by decide⟩ ⟨135, by decide⟩

/-- Census member `h = 10228`: base `2945746` reaches `1` in `31` steps;
`9*2945746-1` reaches `1` in `101` steps. Hence a certificate at every weight. -/
theorem cert_census_10228 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 2945746 :=
  certificate_all_of_both_reach_one ⟨31, by decide⟩ ⟨101, by decide⟩

/-- Census member `h = 12066`: base `3475090` reaches `1` in `36` steps;
`9*3475090-1` reaches `1` in `87` steps. Hence a certificate at every weight. -/
theorem cert_census_12066 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 3475090 :=
  certificate_all_of_both_reach_one ⟨36, by decide⟩ ⟨87, by decide⟩

/-- Census member `h = 12122`: base `3491218` reaches `1` in `36` steps;
`9*3491218-1` reaches `1` in `106` steps. Hence a certificate at every weight. -/
theorem cert_census_12122 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 3491218 :=
  certificate_all_of_both_reach_one ⟨36, by decide⟩ ⟨106, by decide⟩

/-- Census member `h = 12146`: base `3498130` reaches `1` in `79` steps;
`9*3498130-1` reaches `1` in `41` steps. Hence a certificate at every weight. -/
theorem cert_census_12146 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 3498130 :=
  certificate_all_of_both_reach_one ⟨79, by decide⟩ ⟨41, by decide⟩

/-- Census member `h = 24122`: base `6947218` reaches `1` in `37` steps;
`9*6947218-1` reaches `1` in `88` steps. Hence a certificate at every weight. -/
theorem cert_census_24122 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 6947218 :=
  certificate_all_of_both_reach_one ⟨37, by decide⟩ ⟨88, by decide⟩

/-- Census member `h = 27194`: base `7831954` reaches `1` in `34` steps;
`9*7831954-1` reaches `1` in `131` steps. Hence a certificate at every weight. -/
theorem cert_census_27194 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 7831954 :=
  certificate_all_of_both_reach_one ⟨34, by decide⟩ ⟨131, by decide⟩

/-- Census member `h = 28962`: base `8341138` reaches `1` in `39` steps;
`9*8341138-1` reaches `1` in `207` steps. Hence a certificate at every weight. -/
theorem cert_census_28962 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 8341138 :=
  certificate_all_of_both_reach_one ⟨39, by decide⟩ ⟨207, by decide⟩

/-- Census member `h = 33242`: base `9573778` reaches `1` in `36` steps;
`9*9573778-1` reaches `1` in `250` steps. Hence a certificate at every weight. -/
theorem cert_census_33242 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 9573778 :=
  certificate_all_of_both_reach_one ⟨36, by decide⟩ ⟨250, by decide⟩

/-- Census member `h = 36332`: base `10463698` reaches `1` in `36` steps;
`9*10463698-1` reaches `1` in `106` steps. Hence a certificate at every weight. -/
theorem cert_census_36332 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 10463698 :=
  certificate_all_of_both_reach_one ⟨36, by decide⟩ ⟨106, by decide⟩

/-- Census member `h = 44322`: base `12764818` reaches `1` in `38` steps;
`9*12764818-1` reaches `1` in `176` steps. Hence a certificate at every weight. -/
theorem cert_census_44322 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 12764818 :=
  certificate_all_of_both_reach_one ⟨38, by decide⟩ ⟨176, by decide⟩

/-- Census member `h = 68154`: base `19628434` reaches `1` in `37` steps;
`9*19628434-1` reaches `1` in `118` steps. Hence a certificate at every weight. -/
theorem cert_census_68154 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 19628434 :=
  certificate_all_of_both_reach_one ⟨37, by decide⟩ ⟨118, by decide⟩

/-- Census member `h = 136378`: base `39276946` reaches `1` in `38` steps;
`9*39276946-1` reaches `1` in `100` steps. Hence a certificate at every weight. -/
theorem cert_census_136378 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 39276946 :=
  certificate_all_of_both_reach_one ⟨38, by decide⟩ ⟨100, by decide⟩

/-- Census member `h = 173882`: base `50078098` reaches `1` in `40` steps;
`9*50078098-1` reaches `1` in `159` steps. Hence a certificate at every weight. -/
theorem cert_census_173882 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 50078098 :=
  certificate_all_of_both_reach_one ⟨40, by decide⟩ ⟨159, by decide⟩

/-- Census member `h = 193754`: base `55801234` reaches `1` in `40` steps;
`9*55801234-1` reaches `1` in `110` steps. Hence a certificate at every weight. -/
theorem cert_census_193754 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 55801234 :=
  certificate_all_of_both_reach_one ⟨40, by decide⟩ ⟨110, by decide⟩

/-- Census member `h = 193954`: base `55858834` reaches `1` in `40` steps;
`9*55858834-1` reaches `1` in `140` steps. Hence a certificate at every weight. -/
theorem cert_census_193954 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 55858834 :=
  certificate_all_of_both_reach_one ⟨40, by decide⟩ ⟨140, by decide⟩

/-- Census member `h = 290222`: base `83584018` reaches `1` in `39` steps;
`9*83584018-1` reaches `1` in `139` steps. Hence a certificate at every weight. -/
theorem cert_census_290222 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 83584018 :=
  certificate_all_of_both_reach_one ⟨39, by decide⟩ ⟨139, by decide⟩

/-- Census member `h = 354586`: base `102120850` reaches `1` in `133` steps;
`9*102120850-1` reaches `1` in `41` steps. Hence a certificate at every weight. -/
theorem cert_census_354586 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 102120850 :=
  certificate_all_of_both_reach_one ⟨133, by decide⟩ ⟨41, by decide⟩

/-- Census member `h = 363508`: base `104690386` reaches `1` in `41` steps;
`9*104690386-1` reaches `1` in `149` steps. Hence a certificate at every weight. -/
theorem cert_census_363508 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 104690386 :=
  certificate_all_of_both_reach_one ⟨41, by decide⟩ ⟨149, by decide⟩

/-- Census member `h = 387502`: base `111600658` reaches `1` in `41` steps;
`9*111600658-1` reaches `1` in `138` steps. Hence a certificate at every weight. -/
theorem cert_census_387502 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 111600658 :=
  certificate_all_of_both_reach_one ⟨41, by decide⟩ ⟨138, by decide⟩

/-- Census member `h = 387898`: base `111714706` reaches `1` in `41` steps;
`9*111714706-1` reaches `1` in `168` steps. Hence a certificate at every weight. -/
theorem cert_census_387898 : ∀ W : ℕ → ℕ, Row314PrepaidRank.Certificate W 111714706 :=
  certificate_all_of_both_reach_one ⟨41, by decide⟩ ⟨168, by decide⟩

/-- The two step functions are definitionally equal. -/
theorem step_eq_shortcutStep : PhiDonorObstruction.step = shortcutStep :=
  funext fun _n => rfl

/-- Lower-arm reach for the landed `famB` family: `famB r` reaches `1` in
`123 + 486*r` shortcut steps. -/
theorem famB_lower_reaches_one (r : ℕ) :
    ∃ k, shortcutStep^[k] (PhiDonorObstruction.famB r) = 1 := by
  refine ⟨123 + 486 * r, ?_⟩
  rw [← step_eq_shortcutStep]
  exact (PhiDonorObstruction.famB_hitting_full r).2.1

/-- The mod-`576` Foot exclusion, conditional on the explicit catalogue
congruence: every companion-book gate has slope divisible by `576` and
constant congruent to `82` or `370` mod `576`. Hence no `b ≡ 424 (mod 576)`
lies in `Foot`. -/
theorem not_foot_of_mod576_eq_424 {b : ℕ} (hb : b % 576 = 424)
    (hcat : ∀ gs, Row314FootRank.CompanionBook gs → ∀ g ∈ gs,
      576 ∣ g.form.slope ∧ (g.form.constant % 576 = 82 ∨ g.form.constant % 576 = 370)) :
    ¬ Row314FootRank.Foot b := by
  intro h
  obtain ⟨gs, book, g, hg, hmatch⟩ := h
  obtain ⟨hdvd, hconst⟩ := hcat gs book g hg
  have h1 : b % 576 = g.form.constant % 576 := by
    calc b % 576 = (b % g.form.slope) % 576 := (Nat.mod_mod_of_dvd b hdvd).symm
      _ = (g.form.constant % g.form.slope) % 576 := by rw [hmatch]
      _ = g.form.constant % 576 := Nat.mod_mod_of_dvd _ hdvd
  rw [hb] at h1
  rcases hconst with h | h <;> omega

end CollatzConjecture.BothArmsCertificate
