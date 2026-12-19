import Collatz.Community.Ledger.TriplingAlternative235CrossReuse
import Collatz.Community.Ledger.ThreeAllRowsDropRank

/-! The two chains and fixed ordinary clocks are reused from the accepted
ThreeAllRowsDropRank source. Every payment below is reproved at the alternative
rank, which preserves the prior235 and nonbottom proofs at their own callers. -/
namespace CollatzConjecture.TriplingAlternativeLowTailRank
open ThreeGradeLadder ThreeSourceNormalForms
open private cheap_rank old_below
  from Collatz.Community.Ledger.TriplingAlternative235CoveredRank
open private covered_new
  from Collatz.Community.Ledger.TriplingAlternative235DirectReturns
open private cell402
  from Collatz.Community.Ledger.TriplingAlternative235CrossReuse
open private rank rank_eq_W Free tier bottom_left step5 step4 step3 step314 step325 charged_step
  from Collatz.Community.Ledger.TriplingAlternativeThreeRank
open private gate_step r224_run_0 r224_run_1 r224_run_2 r224_run_3 r224_run_4 r224_run_5 r224_run_6 r224_run_7 r224_run_8 r224_run_9 r224_run_10 r224_run_11 r224_run_12 r224_run_13 r224_run_14 r224_run_15 r224_run_16 r224_run_17 r224_run_18 r224_run_19 r224_run_20 run179_12 r303_run_0 r303_run_1 r303_run_2 r303_run_3 r303_run_4 r303_run_5 r303_run_6 r303_run_7 r303_run_8 r303_run_9 r303_run_10 r303_run_11 r303_run_12 r303_run_13 r303_run_14 r303_run_15 r303_run_16 r303_run_17 r303_run_18
  from Collatz.Community.Ledger.ThreeAllRowsDropRank

def W (b : ℕ) : ℕ :=
  if (b % 288 = 244 ∧ ¬2^13 ∣ 56 + 72 * (b / 288)) ∨
      (b % 144 = 91 ∧ ¬2^12 ∣ 3 * b - 1) then
    TriplingAlternative235CoveredRank.W b
  else 77460406272 * TriplingAlternative235CoveredRank.W b

private abbrev Cheap (b : ℕ) : Prop :=
  (b % 288 = 244 ∧ ¬2^13 ∣ 56 + 72 * (b / 288)) ∨
    (b % 144 = 91 ∧ ¬2^12 ∣ 3*b-1)

private theorem cap (c : ℕ) : W c ≤ 77460406272 * TriplingAlternative235CoveredRank.W c := by
  unfold W
  split_ifs <;> omega

private theorem scaled (b : ℕ) (h : ¬Cheap b) :
    W b = 77460406272 * TriplingAlternative235CoveredRank.W b :=
  ite_eq_right h

private theorem prior_below {P : ℕ → Prop} {b : ℕ} (h : ¬Cheap b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith TriplingAlternative235CoveredRank.W P b := by
  intro c pc ac lt
  apply below c pc ac
  calc W c ≤ 77460406272 * TriplingAlternative235CoveredRank.W c := cap c
       _ < 77460406272 * TriplingAlternative235CoveredRank.W b :=
         Nat.mul_lt_mul_of_pos_left lt (by decide)
       _ = W b := (scaled b h).symm

private theorem w224_le (k : ℕ) (lo : ¬2^13 ∣ 56+72*k) :
    W (244+288*k) ≤ 7296*(244+288*k) := by
  have hq : (244+288*k)/288=k := by omega
  have hc : Cheap (244+288*k) :=
    Or.inl ⟨by omega, by simpa only [hq] using lo⟩
  rw [W, ite_eq_left hc, cheap_rank _ (Or.inl (by omega))]
  omega

private theorem w303_le (i : ℕ) (lo : ¬2^12 ∣ 272+432*i) :
    W (91+144*i) ≤ 122*(91+144*i) := by
  have hc : Cheap (91+144*i) := Or.inr ⟨by omega, by
    simpa only [show 3*(91+144*i)-1=272+432*i by omega] using lo⟩
  rw [W, ite_eq_left hc, cheap_rank _ (Or.inr (by omega))]
  omega

private theorem w224_caller_floor (k : ℕ) (hi : 2^13 ∣ 56+72*k) :
    77460406272*(244+288*k) ≤ W (244+288*k) := by
  have hq : (244+288*k)/288=k := by omega
  have hc : ¬Cheap (244+288*k) := by
    rintro (⟨_,lo⟩|⟨bad,_⟩)
    · exact lo (by simpa only [hq] using hi)
    · omega
  rw [scaled _ hc, cheap_rank _ (Or.inl (by omega))]

private theorem w303_caller_floor (i : ℕ) (hi : 2^12 ∣ 272+432*i) :
    1358954496*(91+144*i) ≤ W (91+144*i) := by
  have hc : ¬Cheap (91+144*i) := by
    rintro (⟨bad,_⟩|⟨_,lo⟩)
    · omega
    · apply lo
      simpa only [show 3*(91+144*i)-1=272+432*i by omega] using hi
  rw [scaled _ hc, cheap_rank _ (Or.inr (by omega))]
  omega

private theorem preserved235 {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) (k : ℕ)
    (paid : TriplingAlternative235DirectReturns.Covered235 k ∨ k % 1679616 = 186931)
    (below : TriplingAgreementBelowWith W P (568+576*k)) :
    P (568+576*k) ↔ P (9*(568+576*k)-1) := by
  have old := prior_below (by unfold Cheap; omega : ¬Cheap (568+576*k)) below
  rcases paid with hc | hc
  · exact covered_new hp k hc old
  · have key : k = 186931 + 1679616*(k/1679616) := by omega
    rw [key] at old ⊢
    exact cell402 hp (k/1679616) old


private theorem r224_g0 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (1 + 2^(a - 10) * 3^4 * n) ↔ P (2297 + 2^(a - 2) * 3^6 * n) := by
  let c0 := 25812
  have hform : c0 + 2^(a + 11) * 3^0 * n = 244 + 288 * (487 + 512 * idx) := by
    have hm : 2^(a + 11) * 3^0 * n = 2048 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (487 + 512 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 11) * 3^0 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (487 + 512 * idx)) + 20 = c0 + 2^(a + 11) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (487 + 512 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 11) r224_run_0.1 r224_run_0.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 21 = a - 10 := by omega
  have he2 : a + 11 - 13 = a - 2 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r224_g1 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (2297 + 2^(a - 2) * 3^6 * n) ↔ P (19622 + 2^(a - 10) * 3^13 * n) := by
  let c0 := 25803
  have hform : c0 + 2^(a + 11) * 3^0 * n = 91 + 144 * (975 + 1024 * idx) := by
    have hm : 2^(a + 11) * 3^0 * n = 2048 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (975 + 1024 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 11) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (975 + 1024 * idx) + 1 = 3 * (c0 + 2^(a + 11) * 3^0 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have hup := w303_le (975 + 1024 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 11) r224_run_1.1 r224_run_1.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 13 = a - 2 := by omega
  have he2 : a + 11 - 21 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r224_g2 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (19622 + 2^(a - 10) * 3^13 * n) ↔ P (182 + 2^(a - 12) * 3^10 * n) := by
  let c0 := 29035
  have hform : c0 + 2^(a + 8) * 3^2 * n = 91 + 144 * (1097 + 1152 * idx) := by
    have hm : 2^(a + 8) * 3^2 * n = 2304 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 8) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 8) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (1097 + 1152 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (128 : ℕ) ∣ 2^12).trans hd
      have hdiv : 128 ∣ 2^(a + 8) * 3^2 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 8))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (1097 + 1152 * idx) + 1 = 3 * (c0 + 2^(a + 8) * 3^2 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have hup := w303_le (1097 + 1152 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 8) r224_run_2.1 r224_run_2.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 8 - 20 = a - 12 := by omega
  have he2 : a + 8 - 18 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem r224_g3 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (182 + 2^(a - 12) * 3^10 * n) ↔ P (1619 + 2^(a - 12) * 3^12 * n) := by
  let c0 := 1195
  have hform : c0 + 2^(a + 5) * 3^1 * n = 91 + 144 * (45 + 48 * idx) := by
    have hm : 2^(a + 5) * 3^1 * n = 96 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 5) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 5) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (45 + 48 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (1024 : ℕ) ∣ 2^12).trans hd
      have hdiv : 1024 ∣ 2^(a + 5) * 3^1 * n :=
        ((by decide : (1024 : ℕ) ∣ 2^10).trans
          (Nat.pow_dvd_pow 2 (by omega : 10 ≤ a + 5))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (45 + 48 * idx) + 1 = 3 * (c0 + 2^(a + 5) * 3^1 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have hup := w303_le (45 + 48 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 5) r224_run_3.1 r224_run_3.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 5 - 17 = a - 12 := by omega
  rw [he1] at hstep
  exact hstep

private theorem r224_g4 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (1619 + 2^(a - 12) * 3^12 * n) ↔ P (20 + 2^(a - 12) * 3^8 * n) := by
  let c0 := 102219
  have hform : c0 + 2^(a + 13) * 3^0 * n = 91 + 144 * (3895 + 4096 * idx) := by
    have hm : 2^(a + 13) * 3^0 * n = 8192 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (3895 + 4096 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 13) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (3895 + 4096 * idx) + 1 = 3 * (c0 + 2^(a + 13) * 3^0 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have hup := w303_le (3895 + 4096 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 13) r224_run_4.1 r224_run_4.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 25 = a - 12 := by omega
  rw [he1] at hstep
  exact hstep.symm

private theorem r224_g5 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (20 + 2^(a - 12) * 3^8 * n) ↔ P (215 + 2^(a - 10) * 3^9 * n) := by
  let c0 := 1428
  have hform : c0 + 2^(a + 7) * 3^0 * n = 244 + 288 * (29 + 32 * idx) := by
    have hm : 2^(a + 7) * 3^0 * n = 128 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 7) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 7) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (29 + 32 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^13).trans hd
      have hdiv : 256 ∣ 2^(a + 7) * 3^0 * n :=
        ((by decide : (256 : ℕ) ∣ 2^8).trans
          (Nat.pow_dvd_pow 2 (by omega : 8 ≤ a + 7))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (29 + 32 * idx)) + 20 = c0 + 2^(a + 7) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (29 + 32 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 7) r224_run_5.1 r224_run_5.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 7 - 19 = a - 12 := by omega
  have he2 : a + 7 - 17 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r224_g6 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (215 + 2^(a - 10) * 3^9 * n) ↔ P (5159 + 2^(a - 7) * 3^10 * n) := by
  let c0 := 103060
  have hform : c0 + 2^(a + 10) * 3^2 * n = 244 + 288 * (2149 + 2304 * idx) := by
    have hm : 2^(a + 10) * 3^2 * n = 9216 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 10) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 10) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (2149 + 2304 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^13).trans hd
      have hdiv : 256 ∣ 2^(a + 10) * 3^2 * n :=
        ((by decide : (256 : ℕ) ∣ 2^8).trans
          (Nat.pow_dvd_pow 2 (by omega : 8 ≤ a + 10))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (2149 + 2304 * idx)) + 20 = c0 + 2^(a + 10) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (2149 + 2304 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 10) r224_run_6.1 r224_run_6.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 10 - 20 = a - 10 := by omega
  have he2 : a + 10 - 17 = a - 7 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r224_g7 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (5159 + 2^(a - 7) * 3^10 * n) ↔ P (20627 + 2^(a - 5) * 3^10 * n) := by
  let c0 := 91572
  have hform : c0 + 2^(a + 13) * 3^0 * n = 244 + 288 * (1910 + 2048 * idx) := by
    have hm : 2^(a + 13) * 3^0 * n = 8192 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (1910 + 2048 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^13).trans hd
      have hdiv : 64 ∣ 2^(a + 13) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (1910 + 2048 * idx)) + 20 = c0 + 2^(a + 13) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (1910 + 2048 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 13) r224_run_7.1 r224_run_7.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 20 = a - 7 := by omega
  have he2 : a + 13 - 18 = a - 5 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r224_g8 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (20627 + 2^(a - 5) * 3^10 * n) ↔ P (1937 + 2^(a - 10) * 3^11 * n) := by
  let c0 := 51508
  have hform : c0 + 2^(a + 9) * 3^2 * n = 244 + 288 * (1074 + 1152 * idx) := by
    have hm : 2^(a + 9) * 3^2 * n = 4608 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (1074 + 1152 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^13).trans hd
      have hdiv : 64 ∣ 2^(a + 9) * 3^2 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 9))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (1074 + 1152 * idx)) + 20 = c0 + 2^(a + 9) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (1074 + 1152 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 9) r224_run_8.1 r224_run_8.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 19 = a - 10 := by omega
  have he2 : a + 9 - 14 = a - 5 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem r224_g9 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (1937 + 2^(a - 10) * 3^11 * n) ↔ P (1 + 2^(a - 13) * 3^6 * n) := by
  let c0 := 22923
  have hform : c0 + 2^(a + 11) * 3^0 * n = 91 + 144 * (955 + 1024 * idx) := by
    have hm : 2^(a + 11) * 3^0 * n = 2048 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (955 + 1024 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 11) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (955 + 1024 * idx) + 1 = 3 * (c0 + 2^(a + 11) * 3^0 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have hup := w303_le (955 + 1024 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 11) r224_run_9.1 r224_run_9.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 21 = a - 10 := by omega
  have he2 : a + 11 - 24 = a - 13 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r224_g10 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (1 + 2^(a - 7) * 3^3 * n) ↔ P (971 + 2^(a - 5) * 3^8 * n) := by
  let c0 := 14548
  have hform : c0 + 2^(a + 10) * 3^1 * n = 244 + 288 * (647 + 768 * idx) := by
    have hm : 2^(a + 10) * 3^1 * n = 3072 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 10) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 10) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (647 + 768 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 10) * 3^1 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 10))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (647 + 768 * idx)) + 20 = c0 + 2^(a + 10) * 3^1 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (647 + 768 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 10) r224_run_10.1 r224_run_10.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 10 - 17 = a - 7 := by omega
  have he2 : a + 10 - 15 = a - 5 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r224_g11 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (971 + 2^(a - 5) * 3^8 * n) ↔ P (722 + 2^(a - 7) * 3^9 * n) := by
  let c0 := 3604
  have hform : c0 + 2^(a + 8) * 3^1 * n = 244 + 288 * (161 + 192 * idx) := by
    have hm : 2^(a + 8) * 3^1 * n = 768 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 8) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 8) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (161 + 192 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (256 : ℕ) ∣ 2^13).trans hd
      have hdiv : 1024 ∣ 2^(a + 8) * 3^1 * n :=
        ((by decide : (1024 : ℕ) ∣ 2^10).trans
          (Nat.pow_dvd_pow 2 (by omega : 10 ≤ a + 8))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (161 + 192 * idx)) + 20 = c0 + 2^(a + 8) * 3^1 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (161 + 192 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 8) r224_run_11.1 r224_run_11.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 8 - 13 = a - 5 := by omega
  have he2 : a + 8 - 15 = a - 7 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r224_g12 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (722 + 2^(a - 7) * 3^9 * n) ↔ P (80 + 2^(a - 7) * 3^7 * n) := by
  let c0 := 3595
  have hform : c0 + 2^(a + 8) * 3^1 * n = 91 + 144 * (323 + 384 * idx) := by
    have hm : 2^(a + 8) * 3^1 * n = 768 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 8) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 8) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (323 + 384 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 8) * 3^1 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 8))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (323 + 384 * idx) + 1 = 3 * (c0 + 2^(a + 8) * 3^1 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have hup := w303_le (323 + 384 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 8) r224_run_12.1 r224_run_12.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 8 - 15 = a - 7 := by omega
  rw [he1] at hstep
  exact hstep

private theorem r224_g13 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (80 + 2^(a - 7) * 3^7 * n) ↔ P (299 + 2^(a - 13) * 3^12 * n) := by
  let c0 := 56596
  have hform : c0 + 2^(a + 12) * 3^1 * n = 244 + 288 * (2585 + 3072 * idx) := by
    have hm : 2^(a + 12) * 3^1 * n = 12288 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 12) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 12) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (2585 + 3072 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (128 : ℕ) ∣ 2^13).trans hd
      have hdiv : 512 ∣ 2^(a + 12) * 3^1 * n :=
        ((by decide : (512 : ℕ) ∣ 2^9).trans
          (Nat.pow_dvd_pow 2 (by omega : 9 ≤ a + 12))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (2585 + 3072 * idx)) + 20 = c0 + 2^(a + 12) * 3^1 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (2585 + 3072 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 12) r224_run_13.1 r224_run_13.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 12 - 19 = a - 7 := by omega
  have he2 : a + 12 - 25 = a - 13 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r224_g14 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (299 + 2^(a - 13) * 3^12 * n) ↔ P (182 + 2^(a - 9) * 3^9 * n) := by
  let c0 := 1172
  have hform : c0 + 2^(a + 8) * 3^0 * n = 244 + 288 * (53 + 64 * idx) := by
    have hm : 2^(a + 8) * 3^0 * n = 256 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 8) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 8) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (53 + 64 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^13).trans hd
      have hdiv : 256 ∣ 2^(a + 8) * 3^0 * n :=
        ((by decide : (256 : ℕ) ∣ 2^8).trans
          (Nat.pow_dvd_pow 2 (by omega : 8 ≤ a + 8))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (53 + 64 * idx)) + 20 = c0 + 2^(a + 8) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (53 + 64 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 8) r224_run_14.1 r224_run_14.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 8 - 17 = a - 9 := by omega
  have he2 : a + 8 - 21 = a - 13 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem r224_g15 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (182 + 2^(a - 9) * 3^9 * n) ↔ P (14762 + 2^(a - 9) * 3^13 * n) := by
  let c0 := 10900
  have hform : c0 + 2^(a + 8) * 3^2 * n = 244 + 288 * (485 + 576 * idx) := by
    have hm : 2^(a + 8) * 3^2 * n = 2304 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 8) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 8) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (485 + 576 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^13).trans hd
      have hdiv : 256 ∣ 2^(a + 8) * 3^2 * n :=
        ((by decide : (256 : ℕ) ∣ 2^8).trans
          (Nat.pow_dvd_pow 2 (by omega : 8 ≤ a + 8))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (485 + 576 * idx)) + 20 = c0 + 2^(a + 8) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (485 + 576 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 8) r224_run_15.1 r224_run_15.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 8 - 17 = a - 9 := by omega
  rw [he1] at hstep
  exact hstep.symm

private theorem r224_g16 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (14762 + 2^(a - 9) * 3^13 * n) ↔ P (7379 + 2^(a - 10) * 3^13 * n) := by
  let c0 := 21835
  have hform : c0 + 2^(a + 9) * 3^2 * n = 91 + 144 * (1943 + 2304 * idx) := by
    have hm : 2^(a + 9) * 3^2 * n = 4608 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (1943 + 2304 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 9) * 3^2 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 9))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (1943 + 2304 * idx) + 1 = 3 * (c0 + 2^(a + 9) * 3^2 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have hup := w303_le (1943 + 2304 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 9) r224_run_16.1 r224_run_16.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 18 = a - 9 := by omega
  have he2 : a + 9 - 19 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r224_g17 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (7379 + 2^(a - 10) * 3^13 * n) ↔ P (35 + 2^(a - 13) * 3^10 * n) := by
  let c0 := 19412
  have hform : c0 + 2^(a + 12) * 3^0 * n = 244 + 288 * (863 + 1024 * idx) := by
    have hm : 2^(a + 12) * 3^0 * n = 4096 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 12) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 12) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (863 + 1024 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 12) * 3^0 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 12))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (863 + 1024 * idx)) + 20 = c0 + 2^(a + 12) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (863 + 1024 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 12) r224_run_17.1 r224_run_17.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 12 - 25 = a - 13 := by omega
  have he2 : a + 12 - 22 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem r224_g18 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (35 + 2^(a - 13) * 3^10 * n) ↔ P (30152 + 2^(a - 8) * 3^13 * n) := by
  let c0 := 89236
  have hform : c0 + 2^(a + 11) * 3^2 * n = 244 + 288 * (3893 + 4608 * idx) := by
    have hm : 2^(a + 11) * 3^2 * n = 18432 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (3893 + 4608 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^13).trans hd
      have hdiv : 256 ∣ 2^(a + 11) * 3^2 * n :=
        ((by decide : (256 : ℕ) ∣ 2^8).trans
          (Nat.pow_dvd_pow 2 (by omega : 8 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (3893 + 4608 * idx)) + 20 = c0 + 2^(a + 11) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (3893 + 4608 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 11) r224_run_18.1 r224_run_18.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 24 = a - 13 := by omega
  have he2 : a + 11 - 19 = a - 8 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r224_g19 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (30152 + 2^(a - 8) * 3^13 * n) ↔ P (629 + 2^(a - 12) * 3^12 * n) := by
  let c0 := 89227
  have hform : c0 + 2^(a + 11) * 3^2 * n = 91 + 144 * (7787 + 9216 * idx) := by
    have hm : 2^(a + 11) * 3^2 * n = 18432 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (7787 + 9216 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 11) * 3^2 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (7787 + 9216 * idx) + 1 = 3 * (c0 + 2^(a + 11) * 3^2 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have hup := w303_le (7787 + 9216 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 11) r224_run_19.1 r224_run_19.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 19 = a - 8 := by omega
  have he2 : a + 11 - 23 = a - 12 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r224_g20 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 13 ≤ a) (heq : 56 + 72 * idx = 2^a * n)
    (hfloor : 77460406272 * (244 + 288 * idx) ≤ W (244 + 288 * idx)) (below : TriplingAgreementBelowWith W P (244 + 288 * idx)) :
    P (629 + 2^(a - 12) * 3^12 * n) ↔ P (11 + 2^(a - 10) * 3^7 * n) := by
  let c0 := 1396
  have hform : c0 + 2^(a + 5) * 3^2 * n = 244 + 288 * (60 + 72 * idx) := by
    have hm : 2^(a + 5) * 3^2 * n = 288 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 5) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 5) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (60 + 72 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^13).trans hd
      have hdiv : 64 ∣ 2^(a + 5) * 3^2 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 5))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (60 + 72 * idx)) + 20 = c0 + 2^(a + 5) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (60 + 72 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 5) r224_run_20.1 r224_run_20.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 5 - 15 = a - 10 := by omega
  have he2 : a + 5 - 17 = a - 12 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem q224_from13 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (k j n : ℕ) (hj : 13 ≤ j) (heq : 56 + 72 * k = 2^j * n)
    (below : TriplingAgreementBelowWith W P (244 + 288 * k)) :
    P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1) := by
  have h13 : 2^13 ∣ 56 + 72 * k :=
    (Nat.pow_dvd_pow 2 hj).trans (heq ▸ dvd_mul_right _ _)
  have hfl := w224_caller_floor k h13
  have s0 := r224_g0 hp k j n hj heq hfl below
  have s1 := r224_g1 hp k j n hj heq hfl below
  have s2 := r224_g2 hp k j n hj heq hfl below
  have s3 := r224_g3 hp k j n hj heq hfl below
  have s4 := r224_g4 hp k j n hj heq hfl below
  have s5 := r224_g5 hp k j n hj heq hfl below
  have s6 := r224_g6 hp k j n hj heq hfl below
  have s7 := r224_g7 hp k j n hj heq hfl below
  have s8 := r224_g8 hp k j n hj heq hfl below
  have s9 := r224_g9 hp k j n hj heq hfl below
  have s10 := r224_g10 hp k j n hj heq hfl below
  have s11 := r224_g11 hp k j n hj heq hfl below
  have s12 := r224_g12 hp k j n hj heq hfl below
  have s13 := r224_g13 hp k j n hj heq hfl below
  have s14 := r224_g14 hp k j n hj heq hfl below
  have s15 := r224_g15 hp k j n hj heq hfl below
  have s16 := r224_g16 hp k j n hj heq hfl below
  have s17 := r224_g17 hp k j n hj heq hfl below
  have s18 := r224_g18 hp k j n hj heq hfl below
  have s19 := r224_g19 hp k j n hj heq hfl below
  have s20 := r224_g20 hp k j n hj heq hfl below
  have hlo : P (244 + 288 * k) ↔ P (1 + 2^(j - 2) * n) := by
    have e1 : 244 + 288 * k = 20 + 2^(6 + (j - 4)) * 3^0 * n := by
      have hp1 : 2^(6 + (j - 4)) * 3^0 * n = 4 * (2^j * n) := by
        rw [show 6 + (j - 4) = 2 + j by omega, pow_add]; ring
      rw [hp1, ← heq]; ring
    rw [e1, centre_one hp run20.1 run20.2, show j - 4 + 2 * (0 + 1) = j - 2 by omega]
  have hup : P (9 * (244 + 288 * k) - 1) ↔ P (11 + 2^(j - 10) * 3^7 * n) := by
    have e1 : 9 * (244 + 288 * k) - 1 = 179 + 2^12 * (2^(j - 10) * 3^2 * n) := by
      have hp1 : 2^12 * 2^(j - 10) = 4 * 2^j := by
        rw [← pow_add, show 12 + (j - 10) = 2 + j by omega, pow_add]; ring
      have hmul : 2^12 * (2^(j - 10) * 3^2 * n) = 36 * (2^j * n) := by
        calc 2^12 * (2^(j - 10) * 3^2 * n)
            = (2^12 * 2^(j - 10)) * (3^2 * n) := by ring
          _ = (4 * 2^j) * (9 * n) := by rw [hp1]; ring
          _ = 36 * (2^j * n) := by ring
      rw [hmul, ← heq]; omega
    have e2 : 11 + 3^5 * (2^(j - 10) * 3^2 * n) = 11 + 2^(j - 10) * 3^7 * n := by ring
    rw [e1, affine_run hp 12, run179_12.1, run179_12.2, e2]
  have e01 : P (1 + 2^(j - 2) * n) ↔ P (1 + 2^(j - 1) * n) := by
    have a0 := grade_transport hp 4 (j - 10) n
    rw [show j - 10 + 2 * 4 = j - 2 by omega] at a0
    have a1 := grade_transport hp 6 (j - 13) n
    rw [show j - 13 + 2 * 6 = j - 1 by omega] at a1
    exact a0.symm.trans ((s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9))))))))).trans a1)
  have e12 : P (1 + 2^(j - 1) * n) ↔ P (11 + 2^(j - 10) * 3^7 * n) := by
    have a0 := grade_transport hp 3 (j - 7) n
    rw [show j - 7 + 2 * 3 = j - 1 by omega] at a0
    exact a0.symm.trans (s10.trans (s11.trans (s12.trans (s13.trans (s14.trans (s15.trans (s16.trans (s17.trans (s18.trans (s19.trans s20))))))))))
  exact hlo.trans ((e01.trans e12).trans hup.symm)


/-! ## Part 2: Row 303 from height `12` (19 cheap helpers) -/

private theorem r303_g0 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (1 + 2^(a - 5) * 3^2 * n) ↔ P (182 + 2^(a - 7) * 3^8 * n) := by
  let c0 := 1812
  have hform : c0 + 2^(a + 9) * 3^0 * n = 244 + 288 * (489 + 768 * idx) := by
    have hm : 2^(a + 9) * 3^0 * n = 512 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (489 + 768 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (128 : ℕ) ∣ 2^13).trans hd
      have hdiv : 512 ∣ 2^(a + 9) * 3^0 * n :=
        ((by decide : (512 : ℕ) ∣ 2^9).trans
          (Nat.pow_dvd_pow 2 (by omega : 9 ≤ a + 9))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (489 + 768 * idx)) + 20 = c0 + 2^(a + 9) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (489 + 768 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 9) r303_run_0.1 r303_run_0.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 14 = a - 5 := by omega
  have he2 : a + 9 - 16 = a - 7 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r303_g1 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (182 + 2^(a - 7) * 3^8 * n) ↔ P (7229 + 2^(a - 8) * 3^12 * n) := by
  let c0 := 42772
  have hform : c0 + 2^(a + 12) * 3^1 * n = 244 + 288 * (11753 + 18432 * idx) := by
    have hm : 2^(a + 12) * 3^1 * n = 12288 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 12) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 12) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (11753 + 18432 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (128 : ℕ) ∣ 2^13).trans hd
      have hdiv : 512 ∣ 2^(a + 12) * 3^1 * n :=
        ((by decide : (512 : ℕ) ∣ 2^9).trans
          (Nat.pow_dvd_pow 2 (by omega : 9 ≤ a + 12))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (11753 + 18432 * idx)) + 20 = c0 + 2^(a + 12) * 3^1 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (11753 + 18432 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 12) r303_run_1.1 r303_run_1.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 12 - 19 = a - 7 := by omega
  have he2 : a + 12 - 20 = a - 8 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r303_g2 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (7229 + 2^(a - 8) * 3^12 * n) ↔ P (1208 + 2^(a - 9) * 3^11 * n) := by
  let c0 := 57044
  have hform : c0 + 2^(a + 14) * 3^0 * n = 244 + 288 * (15671 + 24576 * idx) := by
    have hm : 2^(a + 14) * 3^0 * n = 16384 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 14) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 14) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (15671 + 24576 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 14) * 3^0 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 14))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (15671 + 24576 * idx)) + 20 = c0 + 2^(a + 14) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (15671 + 24576 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 14) r303_run_2.1 r303_run_2.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 14 - 23 = a - 9 := by omega
  have he2 : a + 14 - 22 = a - 8 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem r303_g3 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (1208 + 2^(a - 9) * 3^11 * n) ↔ P (1619 + 2^(a - 7) * 3^10 * n) := by
  let c0 := 16084
  have hform : c0 + 2^(a + 9) * 3^2 * n = 244 + 288 * (4407 + 6912 * idx) := by
    have hm : 2^(a + 9) * 3^2 * n = 4608 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (4407 + 6912 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 9) * 3^2 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 9))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (4407 + 6912 * idx)) + 20 = c0 + 2^(a + 9) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (4407 + 6912 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 9) r303_run_3.1 r303_run_3.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 16 = a - 7 := by omega
  have he2 : a + 9 - 18 = a - 9 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem r303_g4 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (1619 + 2^(a - 7) * 3^10 * n) ↔ P (8 + 2^(a - 10) * 3^7 * n) := by
  let c0 := 114996
  have hform : c0 + 2^(a + 15) * 3^0 * n = 244 + 288 * (31346 + 49152 * idx) := by
    have hm : 2^(a + 15) * 3^0 * n = 32768 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 15) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 15) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (31346 + 49152 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^13).trans hd
      have hdiv : 64 ∣ 2^(a + 15) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 15))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (31346 + 49152 * idx)) + 20 = c0 + 2^(a + 15) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (31346 + 49152 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 15) r303_run_4.1 r303_run_4.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 15 - 25 = a - 10 := by omega
  have he2 : a + 15 - 22 = a - 7 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem r303_g5 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (8 + 2^(a - 10) * 3^7 * n) ↔ P (8129 + 2^(a + 0) * 3^7 * n) := by
  let c0 := 91348
  have hform : c0 + 2^(a + 13) * 3^1 * n = 244 + 288 * (23527 + 36864 * idx) := by
    have hm : 2^(a + 13) * 3^1 * n = 24576 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (23527 + 36864 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 13) * 3^1 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (23527 + 36864 * idx)) + 20 = c0 + 2^(a + 13) * 3^1 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (23527 + 36864 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 13) r303_run_5.1 r303_run_5.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 23 = a - 10 := by omega
  have he2 : a + 13 - 13 = a + 0 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r303_g6 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (8129 + 2^(a + 0) * 3^7 * n) ↔ P (1286 + 2^(a - 9) * 3^11 * n) := by
  let c0 := 91339
  have hform : c0 + 2^(a + 13) * 3^1 * n = 91 + 144 * (47055 + 73728 * idx) := by
    have hm : 2^(a + 13) * 3^1 * n = 24576 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (47055 + 73728 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 13) * 3^1 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (47055 + 73728 * idx) + 1 = 3 * (c0 + 2^(a + 13) * 3^1 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have hup := w303_le (47055 + 73728 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 13) r303_run_6.1 r303_run_6.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 13 = a + 0 := by omega
  have he2 : a + 13 - 22 = a - 9 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r303_g7 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (1286 + 2^(a - 9) * 3^11 * n) ↔ P (107 + 2^(a - 11) * 3^10 * n) := by
  let c0 := 22795
  have hform : c0 + 2^(a + 11) * 3^1 * n = 91 + 144 * (11763 + 18432 * idx) := by
    have hm : 2^(a + 11) * 3^1 * n = 6144 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (11763 + 18432 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 11) * 3^1 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (11763 + 18432 * idx) + 1 = 3 * (c0 + 2^(a + 11) * 3^1 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have hup := w303_le (11763 + 18432 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 11) r303_run_7.1 r303_run_7.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 20 = a - 9 := by omega
  have he2 : a + 11 - 22 = a - 11 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r303_g8 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (107 + 2^(a - 11) * 3^10 * n) ↔ P (2693 + 2^(a + 0) * 3^6 * n) := by
  let c0 := 30228
  have hform : c0 + 2^(a + 13) * 3^0 * n = 244 + 288 * (7841 + 12288 * idx) := by
    have hm : 2^(a + 13) * 3^0 * n = 8192 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (7841 + 12288 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (256 : ℕ) ∣ 2^13).trans hd
      have hdiv : 1024 ∣ 2^(a + 13) * 3^0 * n :=
        ((by decide : (1024 : ℕ) ∣ 2^10).trans
          (Nat.pow_dvd_pow 2 (by omega : 10 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (7841 + 12288 * idx)) + 20 = c0 + 2^(a + 13) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (7841 + 12288 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 13) r303_run_8.1 r303_run_8.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 13 = a + 0 := by omega
  have he2 : a + 13 - 24 = a - 11 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem r303_g9 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (2693 + 2^(a + 0) * 3^6 * n) ↔ P (44 + 2^(a - 6) * 3^6 * n) := by
  let c0 := 532
  have hform : c0 + 2^(a + 4) * 3^2 * n = 244 + 288 * (137 + 216 * idx) := by
    have hm : 2^(a + 4) * 3^2 * n = 144 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 4) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 4) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (137 + 216 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (256 : ℕ) ∣ 2^13).trans hd
      have hdiv : 1024 ∣ 2^(a + 4) * 3^2 * n :=
        ((by decide : (1024 : ℕ) ∣ 2^10).trans
          (Nat.pow_dvd_pow 2 (by omega : 10 ≤ a + 4))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (137 + 216 * idx)) + 20 = c0 + 2^(a + 4) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (137 + 216 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 4) r303_run_9.1 r303_run_9.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 4 - 10 = a - 6 := by omega
  have he2 : a + 4 - 4 = a + 0 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem r303_g10 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (44 + 2^(a - 6) * 3^6 * n) ↔ P (470 + 2^(a - 1) * 3^5 * n) := by
  let c0 := 1483
  have hform : c0 + 2^(a + 7) * 3^1 * n = 91 + 144 * (735 + 1152 * idx) := by
    have hm : 2^(a + 7) * 3^1 * n = 384 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 7) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 7) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (735 + 1152 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 7) * 3^1 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 7))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (735 + 1152 * idx) + 1 = 3 * (c0 + 2^(a + 7) * 3^1 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have hup := w303_le (735 + 1152 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 7) r303_run_10.1 r303_run_10.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 7 - 8 = a - 1 := by omega
  have he2 : a + 7 - 13 = a - 6 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem r303_g11 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (470 + 2^(a - 1) * 3^5 * n) ↔ P (1505 + 2^(a - 12) * 3^13 * n) := by
  let c0 := 17812
  have hform : c0 + 2^(a + 9) * 3^2 * n = 244 + 288 * (4413 + 6912 * idx) := by
    have hm : 2^(a + 9) * 3^2 * n = 4608 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^2 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^2 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (4413 + 6912 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^13).trans hd
      have hdiv : 256 ∣ 2^(a + 9) * 3^2 * n :=
        ((by decide : (256 : ℕ) ∣ 2^8).trans
          (Nat.pow_dvd_pow 2 (by omega : 8 ≤ a + 9))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (4413 + 6912 * idx)) + 20 = c0 + 2^(a + 9) * 3^2 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (4413 + 6912 * idx) hlo
    omega
  have hstep := gate_step hp (e := 2) (rsh := 9) r303_run_11.1 r303_run_11.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 10 = a - 1 := by omega
  have he2 : a + 9 - 21 = a - 12 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r303_g12 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (1505 + 2^(a - 12) * 3^13 * n) ↔ P (236 + 2^(a - 2) * 3^5 * n) := by
  let c0 := 3956
  have hform : c0 + 2^(a + 10) * 3^0 * n = 244 + 288 * (980 + 1536 * idx) := by
    have hm : 2^(a + 10) * 3^0 * n = 1024 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 10) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 10) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (980 + 1536 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^13).trans hd
      have hdiv : 64 ∣ 2^(a + 10) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 10))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (980 + 1536 * idx)) + 20 = c0 + 2^(a + 10) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (980 + 1536 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 10) r303_run_12.1 r303_run_12.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 10 - 12 = a - 2 := by omega
  have he2 : a + 10 - 22 = a - 12 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem r303_g13 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (236 + 2^(a - 2) * 3^5 * n) ↔ P (1 + 2^(a - 10) * 3^5 * n) := by
  let c0 := 7956
  have hform : c0 + 2^(a + 11) * 3^0 * n = 244 + 288 * (1961 + 3072 * idx) := by
    have hm : 2^(a + 11) * 3^0 * n = 2048 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 11) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 11) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (1961 + 3072 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (128 : ℕ) ∣ 2^13).trans hd
      have hdiv : 512 ∣ 2^(a + 11) * 3^0 * n :=
        ((by decide : (512 : ℕ) ∣ 2^9).trans
          (Nat.pow_dvd_pow 2 (by omega : 9 ≤ a + 11))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (1961 + 3072 * idx)) + 20 = c0 + 2^(a + 11) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (1961 + 3072 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 11) r303_run_13.1 r303_run_13.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 11 - 21 = a - 10 := by omega
  have he2 : a + 11 - 13 = a - 2 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem r303_g14 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (1 + 2^(a - 6) * 3^3 * n) ↔ P (1448 + 2^(a - 5) * 3^9 * n) := by
  let c0 := 19284
  have hform : c0 + 2^(a + 13) * 3^0 * n = 244 + 288 * (7803 + 12288 * idx) := by
    have hm : 2^(a + 13) * 3^0 * n = 8192 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (7803 + 12288 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 13) * 3^0 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (7803 + 12288 * idx)) + 20 = c0 + 2^(a + 13) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (7803 + 12288 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 13) r303_run_14.1 r303_run_14.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 19 = a - 6 := by omega
  have he2 : a + 13 - 18 = a - 5 := by omega
  rw [he1, he2] at hstep
  exact hstep

private theorem r303_g15 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (1448 + 2^(a - 5) * 3^9 * n) ↔ P (206 + 2^(a - 11) * 3^11 * n) := by
  let c0 := 19275
  have hform : c0 + 2^(a + 13) * 3^0 * n = 91 + 144 * (15607 + 24576 * idx) := by
    have hm : 2^(a + 13) * 3^0 * n = 8192 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^12 ∣ 272 + 432 * (15607 + 24576 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^12).trans hd
      have hdiv : 64 ∣ 2^(a + 13) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h3 : 272 + 432 * (15607 + 24576 * idx) + 1 = 3 * (c0 + 2^(a + 13) * 3^0 * n) := by
        rw [hform]; ring
      rw [hq_div] at h3
      dsimp [c0] at h3
      omega
    have hup := w303_le (15607 + 24576 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 13) r303_run_15.1 r303_run_15.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 24 = a - 11 := by omega
  have he2 : a + 13 - 18 = a - 5 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem r303_g16 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (206 + 2^(a - 11) * 3^11 * n) ↔ P (620 + 2^(a - 11) * 3^12 * n) := by
  let c0 := 58516
  have hform : c0 + 2^(a + 13) * 3^1 * n = 244 + 288 * (23413 + 36864 * idx) := by
    have hm : 2^(a + 13) * 3^1 * n = 24576 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^1 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^1 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (23413 + 36864 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (64 : ℕ) ∣ 2^13).trans hd
      have hdiv : 256 ∣ 2^(a + 13) * 3^1 * n :=
        ((by decide : (256 : ℕ) ∣ 2^8).trans
          (Nat.pow_dvd_pow 2 (by omega : 8 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (23413 + 36864 * idx)) + 20 = c0 + 2^(a + 13) * 3^1 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (23413 + 36864 * idx) hlo
    omega
  have hstep := gate_step hp (e := 1) (rsh := 13) r303_run_16.1 r303_run_16.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 24 = a - 11 := by omega
  rw [he1] at hstep
  exact hstep.symm

private theorem r303_g17 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (620 + 2^(a - 11) * 3^12 * n) ↔ P (47 + 2^(a - 10) * 3^9 * n) := by
  let c0 := 19572
  have hform : c0 + 2^(a + 13) * 3^0 * n = 244 + 288 * (7804 + 12288 * idx) := by
    have hm : 2^(a + 13) * 3^0 * n = 8192 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 13) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 13) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (7804 + 12288 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2^13).trans hd
      have hdiv : 64 ∣ 2^(a + 13) * 3^0 * n :=
        ((by decide : (64 : ℕ) ∣ 2^6).trans
          (Nat.pow_dvd_pow 2 (by omega : 6 ≤ a + 13))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (7804 + 12288 * idx)) + 20 = c0 + 2^(a + 13) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (7804 + 12288 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 13) r303_run_17.1 r303_run_17.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 13 - 23 = a - 10 := by omega
  have he2 : a + 13 - 24 = a - 11 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem r303_g18 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (idx a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * idx = 2^a * n)
    (hfloor : 1358954496 * (91 + 144 * idx) ≤ W (91 + 144 * idx)) (below : TriplingAgreementBelowWith W P (91 + 144 * idx)) :
    P (47 + 2^(a - 10) * 3^9 * n) ↔ P (1 + 2^(a - 11) * 3^6 * n) := by
  let c0 := 1236
  have hform : c0 + 2^(a + 9) * 3^0 * n = 244 + 288 * (487 + 768 * idx) := by
    have hm : 2^(a + 9) * 3^0 * n = 512 * (2^a * n) := by rw [pow_add]; ring
    rw [hm, ← heq]; dsimp [c0]; ring
  have hq : P (c0 + 2^(a + 9) * 3^0 * n) ↔ P (9 * (c0 + 2^(a + 9) * 3^0 * n) - 1) := by
    rw [hform]
    apply below _ (by omega) (by omega)
    have hlo : ¬ 2^13 ∣ 56 + 72 * (487 + 768 * idx) := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (32 : ℕ) ∣ 2^13).trans hd
      have hdiv : 128 ∣ 2^(a + 9) * 3^0 * n :=
        ((by decide : (128 : ℕ) ∣ 2^7).trans
          (Nat.pow_dvd_pow 2 (by omega : 7 ≤ a + 9))).trans
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      obtain ⟨q, hq_div⟩ := hdiv
      have h4 : 4 * (56 + 72 * (487 + 768 * idx)) + 20 = c0 + 2^(a + 9) * 3^0 * n := by
        rw [hform]; ring
      rw [hq_div] at h4
      dsimp [c0] at h4
      omega
    have hup := w224_le (487 + 768 * idx) hlo
    omega
  have hstep := gate_step hp (e := 0) (rsh := 9) r303_run_18.1 r303_run_18.2 (by omega) (by omega) (by decide) hq
  have he1 : a + 9 - 20 = a - 11 := by omega
  have he2 : a + 9 - 19 = a - 10 := by omega
  rw [he1, he2] at hstep
  exact hstep.symm

private theorem q303_from12 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (i a n : ℕ) (ha : 12 ≤ a) (heq : 272 + 432 * i = 2^a * n)
    (below : TriplingAgreementBelowWith W P (91 + 144 * i)) :
    P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1) := by
  have h12 : 2^12 ∣ 272 + 432 * i :=
    (Nat.pow_dvd_pow 2 ha).trans (heq ▸ dvd_mul_right _ _)
  have hfl := w303_caller_floor i h12
  have s0 := r303_g0 hp i a n ha heq hfl below
  have s1 := r303_g1 hp i a n ha heq hfl below
  have s2 := r303_g2 hp i a n ha heq hfl below
  have s3 := r303_g3 hp i a n ha heq hfl below
  have s4 := r303_g4 hp i a n ha heq hfl below
  have s5 := r303_g5 hp i a n ha heq hfl below
  have s6 := r303_g6 hp i a n ha heq hfl below
  have s7 := r303_g7 hp i a n ha heq hfl below
  have s8 := r303_g8 hp i a n ha heq hfl below
  have s9 := r303_g9 hp i a n ha heq hfl below
  have s10 := r303_g10 hp i a n ha heq hfl below
  have s11 := r303_g11 hp i a n ha heq hfl below
  have s12 := r303_g12 hp i a n ha heq hfl below
  have s13 := r303_g13 hp i a n ha heq hfl below
  have s14 := r303_g14 hp i a n ha heq hfl below
  have s15 := r303_g15 hp i a n ha heq hfl below
  have s16 := r303_g16 hp i a n ha heq hfl below
  have s17 := r303_g17 hp i a n ha heq hfl below
  have s18 := r303_g18 hp i a n ha heq hfl below
  have e01 : P (1 + 2^(a - 1) * n) ↔ P (1 + 2^a * n) := by
    have a0 := grade_transport hp 2 (a - 5) n
    rw [show a - 5 + 2 * 2 = a - 1 by omega] at a0
    have a1 := grade_transport hp 5 (a - 10) n
    rw [show a - 10 + 2 * 5 = a by omega] at a1
    exact a0.symm.trans ((s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans (s10.trans (s11.trans (s12.trans s13))))))))))))).trans a1)
  have e12 : P (1 + 2^a * n) ↔ P (1 + 2^(a + 1) * n) := by
    have a0 := grade_transport hp 3 (a - 6) n
    rw [show a - 6 + 2 * 3 = a by omega] at a0
    have a1 := grade_transport hp 6 (a - 11) n
    rw [show a - 11 + 2 * 6 = a + 1 by omega] at a1
    exact a0.symm.trans ((s14.trans (s15.trans (s16.trans (s17.trans s18)))).trans a1)
  exact (src303 hp i a n (by omega) heq).mpr (e01.trans e12)

theorem agreement_iff_remaining {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ b : ℕ, 0 < b → b % 9 = 1 → (P b ↔ P (9 * b - 1))) ↔
      (∀ k : ℕ, ¬2^13 ∣ 56 + 72 * k →
        TriplingAgreementBelowWith W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
      (∀ k : ℕ, ¬ TriplingAlternative235DirectReturns.Covered235 k → k % 1679616 ≠ 186931 →
        TriplingAgreementBelowWith W P (568 + 576 * k) →
        (P (568 + 576 * k) ↔ P (9 * (568 + 576 * k) - 1))) ∧
      (∀ i : ℕ, ¬2^12 ∣ 272 + 432 * i →
        TriplingAgreementBelowWith W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) := by
  constructor
  · intro all
    refine ⟨?_,?_,?_⟩
    · intro k _ _; exact all _ (by omega) (by omega)
    · intro k _ _ _; exact all _ (by omega) (by omega)
    · intro i _ _; exact all _ (by omega) (by omega)
  · rintro ⟨cb224,cb235,cb303⟩
    intro n pn an
    refine TriplingLowClockRank.agreement_of_rank_step (V:=W) ?_ pn an
    intro b pb ab below
    by_cases h224 : b%288=244
    · have e : b=244+288*(b/288) := by omega
      rw [e] at below ⊢
      by_cases hh : 2^13 ∣ 56+72*(b/288)
      · obtain ⟨m,eqn⟩ := hh
        exact q224_from13 hp _ 13 m le_rfl eqn below
      · exact cb224 _ hh below
    by_cases h303 : b%144=91
    · have e : b=91+144*(b/144) := by omega
      rw [e] at below ⊢
      by_cases hh : 2^12 ∣ 272+432*(b/144)
      · obtain ⟨m,eqn⟩ := hh
        exact q303_from12 hp _ 12 m le_rfl eqn below
      · exact cb303 _ hh below
    by_cases h235 : b%576=568
    · have e : b=568+576*(b/576) := by omega
      rw [e] at below ⊢
      by_cases hc : TriplingAlternative235DirectReturns.Covered235 (b/576)
      · exact preserved235 hp _ (Or.inl hc) below
      by_cases hm : (b/576)%1679616=186931
      · exact preserved235 hp _ (Or.inr hm) below
      · exact cb235 _ hc hm below
    have prior := prior_below (by unfold Cheap; tauto : ¬Cheap b) below
    have old := old_below (by tauto : ¬(b%288=244 ∨ b%144=91)) prior
    rw [←rank_eq_W] at old
    by_cases fb : Free b
    · by_cases h5 : b%144=10
      · exact step5 hp h5 old
      by_cases h4 : b%144=46
      · exact step4 hp h4 old
      by_cases h3 : b%288=118
      · exact step3 hp h3 old
      by_cases h2 : b%288=82
      · exact step314 hp h2 old
      by_cases h1 : b%576=460
      · exact step325 hp h1 old
      have bot := bottom_left b fb ab (by simp [tier,h5,h4,h3,h2,h1])
      rcases bot with h|h|h
      · exact False.elim (h224 h)
      · exact False.elim (h235 h)
      · exact False.elim (h303 h)
    · exact charged_step hp pb fb old

#print axioms W
#print axioms agreement_iff_remaining
end CollatzConjecture.TriplingAlternativeLowTailRank
