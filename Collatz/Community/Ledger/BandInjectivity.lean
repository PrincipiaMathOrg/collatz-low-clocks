import Mathlib

namespace BandInjectivity

/-- Bounds for a short difference of `Y` in terms of the endpoint
values of the strictly increasing increment sequence `D`. -/
theorem diff_bounds {D Y : ℕ → ℤ} {lo hi : ℕ} (_hlohi : lo < hi)
    (h1 : ∀ i j : ℕ, lo ≤ i → i < j → j < hi → D i < D j)
    (hY : ∀ i : ℕ, lo ≤ i → i < hi → Y (i + 1) - Y i = D i)
    {q p : ℕ} (hq : lo ≤ q) (hqp : q < p) (hp : p ≤ hi) :
    ((p - q : ℕ) : ℤ) * D lo ≤ Y p - Y q ∧
      Y p - Y q ≤ ((p - q : ℕ) : ℤ) * D (hi - 1) := by
  have hDlo : ∀ i : ℕ, lo ≤ i → i < hi → D lo ≤ D i := by
    intro i hi1 hi2
    rcases eq_or_lt_of_le hi1 with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (h1 lo i le_rfl hlt hi2)
  have hDhi : ∀ i : ℕ, lo ≤ i → i < hi → D i ≤ D (hi - 1) := by
    intro i hi1 hi2
    rcases eq_or_lt_of_le (Nat.le_pred_of_lt hi2) with heq | hlt
    · have : i = hi - 1 := by omega
      rw [this]
    · exact le_of_lt (h1 i (hi - 1) hi1 hlt (Nat.sub_lt (by omega) (by norm_num)))
  induction p, hqp using Nat.le_induction with
  | base =>
      have hqhi : q < hi := by omega
      show ((q + 1 - q : ℕ) : ℤ) * D lo ≤ Y (q + 1) - Y q ∧
        Y (q + 1) - Y q ≤ ((q + 1 - q : ℕ) : ℤ) * D (hi - 1)
      have hstep := hY q hq hqhi
      have hlen : ((q + 1 - q : ℕ) : ℤ) = 1 := by
        rw [Nat.add_sub_cancel_left]; norm_num
      constructor
      · rw [hlen, one_mul]
        have := hDlo q hq hqhi
        omega
      · rw [hlen, one_mul]
        have := hDhi q hq hqhi
        omega
  | succ p hqp ih =>
      show ((p + 1 - q : ℕ) : ℤ) * D lo ≤ Y (p + 1) - Y q ∧
        Y (p + 1) - Y q ≤ ((p + 1 - q : ℕ) : ℤ) * D (hi - 1)
      have hp' : p ≤ hi := le_trans (Nat.le_succ p) hp
      have hphi : p < hi := hp
      obtain ⟨ih1, ih2⟩ := ih hp'
      have hstep := hY p (le_trans hq (le_of_lt hqp)) hphi
      have hlen : ((p + 1 - q : ℕ) : ℤ) = ((p - q : ℕ) : ℤ) + 1 := by
        have : p + 1 - q = (p - q) + 1 := by omega
        rw [this]; push_cast; ring
      have h1' := hDlo p (le_trans hq (le_of_lt hqp)) hphi
      have h2' := hDhi p (le_trans hq (le_of_lt hqp)) hphi
      constructor
      · rw [hlen]
        nlinarith [ih1, hstep, h1']
      · rw [hlen]
        nlinarith [ih2, hstep, h2']

/-- Equal-length differences strictly increase with the starting point. -/
theorem diff_strictMono_start {D Y : ℕ → ℤ} {lo hi : ℕ}
    (h1 : ∀ i j : ℕ, lo ≤ i → i < j → j < hi → D i < D j)
    (hY : ∀ i : ℕ, lo ≤ i → i < hi → Y (i + 1) - Y i = D i)
    {n q q' : ℕ} (hn : 0 < n) (hq : lo ≤ q) (hqq' : q < q')
    (hq' : q' + n ≤ hi) :
    Y (q + n) - Y q < Y (q' + n) - Y q' := by
  induction n, hn using Nat.le_induction generalizing q q' with
  | base =>
      have hq'hi : q' < hi := by omega
      have hs1 := hY q hq (lt_trans hqq' hq'hi)
      have hs2 := hY q' (le_trans hq (le_of_lt hqq')) hq'hi
      have hD := h1 q q' hq hqq' hq'hi
      show Y (q + 1) - Y q < Y (q' + 1) - Y q'
      omega
  | succ n hn ih =>
      have ih' := ih hq hqq' (by omega)
      have hlt : q + n < q' + n := by omega
      have hq'nhi : q' + n < hi := by omega
      have hs1 := hY (q + n) (by omega) (lt_trans hlt hq'nhi)
      have hs2 := hY (q' + n) (by omega) hq'nhi
      have hD := h1 (q + n) (q' + n) (by omega) hlt hq'nhi
      have e1 : q + (n + 1) = (q + n) + 1 := by ring
      have e2 : q' + (n + 1) = (q' + n) + 1 := by ring
      rw [e1, e2]
      omega

/-- Band injectivity (Lemma B1): short differences of partial sums of a
slowly increasing sequence are distinct. The entropy step and the
unbounded-`K` leftover in the two-level application remain unproved;
this is the order lemma only. -/
theorem band_injectivity {D Y : ℕ → ℤ} {lo hi l : ℕ} (hlohi : lo < hi)
    (h1 : ∀ i j : ℕ, lo ≤ i → i < j → j < hi → D i < D j)
    (h2 : 0 < D lo)
    (h3 : ((l : ℤ) - 1) * (D (hi - 1) - D lo) < D lo)
    (hY : ∀ i : ℕ, lo ≤ i → i < hi → Y (i + 1) - Y i = D i)
    {q p q' p' : ℕ} (hq : lo ≤ q) (hqp : q < p) (hp : p ≤ hi)
    (hq' : lo ≤ q') (hq'p' : q' < p') (hp' : p' ≤ hi)
    (hlen : p - q < l) (hlen' : p' - q' < l)
    (heq : Y p - Y q = Y p' - Y q') :
    p = p' ∧ q = q' := by
  have hgap : 0 ≤ D (hi - 1) - D lo := by
    rcases eq_or_lt_of_le (Nat.le_pred_of_lt hlohi) with heq | hlt
    · have : hi - 1 = lo := by rw [Nat.pred_eq_sub_one] at heq; omega
      rw [this]; simp
    · have := h1 lo (hi - 1) le_rfl hlt (Nat.sub_lt (by omega) (by norm_num))
      omega
  obtain ⟨hb1, -⟩ := diff_bounds hlohi h1 hY hq hqp hp
  obtain ⟨hb1', hb2'⟩ := diff_bounds hlohi h1 hY hq' hq'p' hp'
  obtain ⟨-, hb2⟩ := diff_bounds hlohi h1 hY hq hqp hp
  have hlen_eq : p - q = p' - q' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- p - q < p' - q'
      have hcast : ((p - q : ℕ) : ℤ) + 1 ≤ ((p' - q' : ℕ) : ℤ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      have hbl : ((p - q : ℕ) : ℤ) ≤ (l : ℤ) - 1 := by
        have : p - q + 1 ≤ l := hlen
        have hcast2 : ((p - q + 1 : ℕ) : ℤ) ≤ (l : ℤ) := by exact_mod_cast this
        push_cast at hcast2
        omega
      nlinarith [hb1', hb2, heq, hcast, hbl, hgap, h2, h3,
        mul_le_mul_of_nonneg_right hbl hgap]
    · -- p' - q' < p - q
      have hcast : ((p' - q' : ℕ) : ℤ) + 1 ≤ ((p - q : ℕ) : ℤ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      have hbl : ((p' - q' : ℕ) : ℤ) ≤ (l : ℤ) - 1 := by
        have : p' - q' + 1 ≤ l := hlen'
        have hcast2 : ((p' - q' + 1 : ℕ) : ℤ) ≤ (l : ℤ) := by exact_mod_cast this
        push_cast at hcast2
        omega
      nlinarith [hb1, hb2', heq, hcast, hbl, hgap, h2, h3,
        mul_le_mul_of_nonneg_right hbl hgap]
  have hq_eq : q = q' := by
    rcases lt_trichotomy q q' with hlt | heq' | hgt
    · exfalso
      have hstrict := diff_strictMono_start h1 hY (n := p - q) (by omega) hq hlt
        (by omega)
      have e1 : q + (p - q) = p := by omega
      have e2 : q' + (p - q) = p' := by omega
      rw [e1, e2] at hstrict
      omega
    · exact heq'
    · exfalso
      have hstrict := diff_strictMono_start h1 hY (n := p' - q') (by omega) hq' hgt
        (by omega)
      have e1 : q' + (p' - q') = p' := by omega
      have e2 : q + (p' - q') = p := by omega
      rw [e1, e2] at hstrict
      omega
  constructor <;> omega

end BandInjectivity
