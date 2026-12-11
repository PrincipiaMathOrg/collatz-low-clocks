import Collatz.Community.Ledger.RowZeroCofinalUpperBankMiss

/-!
# Simultaneous bank phase rejection in the C₂ ternary class

Part lean-c042d4d32dae (task by @kelvinleung, findings n-23435836e7; C₂ from n-8e53c4c3a2:
`B ≡ 1370 mod 4096` and `B ≡ b0 mod 3^46`, `b0 = 4420194274843909107949`).

* `lower_finite`: no `3^h ∣ 2^d·b0+1` with `d < h ≤ 46`.
* `upper_finite`: for `6·b0−1`, the only phases `d < h ≤ 47` are `(1,0)` and `(h,4)`, `5 ≤ h ≤ 31`.
* `wallet`, `lower_wallet`, `upper_wallet`: a bank witness at target `Z` gives
  `K·2^h(2^d Z+1) ≤ 3^h(B+K)`; for `B ≥ K` this yields `K·2^(h+d) ≤ 2·3^h` at `Z = B`
  and `K·2^(h+d) ≤ 3^h` at `Z = 6B−1` (`K = 196609`). `fee_small`: `3^h < K·2^(h+4)` for `h ≤ 31`.
* `lift_unique`: among digit lifts, at most one keeps a phase `d < 2·3^(q−1)` at precision `q+1`
  (by `TriplingSpectrumAudit.common_phase_period`); `lift` picks a digit `t < 3` avoiding the new
  lower phase (precision `Q+1`) and the new upper phase (precision `Q+2`) simultaneously.
* `simultaneous_bank_rejection`: for every `L ≥ 18` there are `Q ≥ 47` with
  `3^Q ≤ 3^47 + 27(L+2)` and `L+2 < 2·3^(Q−2)`, and `r < 3^Q` with `r ≡ b0 mod 3^46`, such that every
  `B ∈ [2^L, 2^(L+1))` with `B ≡ r mod 3^Q` has `bank B B = false` and `bank B (6B−1) = false`
  (the original `TriplingExactWordDecision.bank`, exact `K`, `d < h ≤ (B+1).log2`).
* `c2_band_rejection`: the same class intersected with `B ≡ 1370 mod 4096` lies in C₂.
-/

namespace CollatzConjecture.C2SimultaneousBankPhase
open Function

/-- The C₂ ternary centre modulo `3^46`. -/
def b0 : ℕ := 4420194274843909107949

theorem b0_pos : 0 < b0 := by decide

theorem b0_lt : b0 < 3^46 := by decide +kernel

/-- Finite lower check: no lower phase `d < h` through `h = 46`. -/
theorem lower_finite : ∀ h < 47, ∀ d < h, ¬ 3^h ∣ 2^d*b0+1 := by decide +kernel

/-- Finite upper check: the only upper phases `d < h` through `h = 47`. -/
theorem upper_table : ∀ h < 48, ∀ d < h, ¬ 3^h ∣ 2^d*(6*b0-1)+1 ∨
    (h = 1 ∧ d = 0) ∨ (d = 4 ∧ 5 ≤ h ∧ h ≤ 31) := by decide +kernel

theorem upper_finite : ∀ h < 48, ∀ d < h, 3^h ∣ 2^d*(6*b0-1)+1 →
    (h = 1 ∧ d = 0) ∨ (d = 4 ∧ 5 ≤ h ∧ h ≤ 31) := by
  intro h hh d hd hdiv
  rcases upper_table h hh d hd with n | r
  · exact absurd hdiv n
  · exact r

/-- `K·2^35 > 3^31`, in the form used for all `h ≤ 31` at `d = 4`. -/
theorem fee_small : ∀ h < 32, 3^h < 196609*2^(h+4) := by decide +kernel

/-- The exact wallet inequality of a bank witness at target `Z`. -/
theorem wallet {B Z d h u y : ℕ} (dy : y+1 = 2^h*u) (ter : 3^h*u = 2^d*Z+1)
    (pay : 196609*y ≤ B) : 196609*2^h*(2^d*Z+1) ≤ 3^h*(B+196609) := by
  rw [← ter]
  calc 196609*2^h*(3^h*u) = 3^h*(196609*(2^h*u)) := by ring
    _ = 3^h*(196609*y+196609) := by rw [← dy]; ring
    _ ≤ 3^h*(B+196609) := Nat.mul_le_mul_left _ (by omega)

/-- Lower wallet implication at `Z = B`, `B ≥ K`. -/
theorem lower_wallet {B d h u y : ℕ} (hB : 196609 ≤ B) (dy : y+1 = 2^h*u)
    (ter : 3^h*u = 2^d*B+1) (pay : 196609*y ≤ B) : 196609*2^(h+d) ≤ 2*3^h := by
  have w := wallet dy ter pay
  have pos : 0 < B := by omega
  apply Nat.le_of_mul_le_mul_right _ pos
  calc 196609*2^(h+d)*B = 196609*2^h*(2^d*B) := by rw [pow_add]; ring
    _ ≤ 196609*2^h*(2^d*B+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ ≤ 3^h*(B+196609) := w
    _ ≤ 3^h*(2*B) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*3^h*B := by ring

/-- Upper wallet implication at `Z = 6B−1`, `B ≥ K`. -/
theorem upper_wallet {B d h u y : ℕ} (hB : 196609 ≤ B) (dy : y+1 = 2^h*u)
    (ter : 3^h*u = 2^d*(6*B-1)+1) (pay : 196609*y ≤ B) : 196609*2^(h+d) ≤ 3^h := by
  have w := wallet dy ter pay
  have pos : 0 < 2*B := by omega
  apply Nat.le_of_mul_le_mul_right _ pos
  calc 196609*2^(h+d)*(2*B) = 196609*2^h*(2^d*(2*B)) := by rw [pow_add]; ring
    _ ≤ 196609*2^h*(2^d*(6*B-1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ ≤ 196609*2^h*(2^d*(6*B-1)+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ ≤ 3^h*(B+196609) := w
    _ ≤ 3^h*(2*B) := Nat.mul_le_mul_left _ (by omega)

theorem period_large {h : ℕ} (hh : 4 ≤ h) : h < 2*3^(h-2) := by
  have a := Nat.lt_pow_self (n := h-2) (by decide : 1 < 3)
  have b : 3 ≤ 3^(h-2) := by
    calc 3 = 3^1 := by norm_num
      _ ≤ 3^(h-2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem shift_modEq (x k : ℕ) {m p : ℕ} (hp : p ≤ m) : x + k*3^m ≡ x [MOD 3^p] := by
  have e : (3:ℕ)^m = 3^(m-p)*3^p := by rw [← pow_add, Nat.sub_add_cancel hp]
  unfold Nat.ModEq
  rw [e, ← mul_assoc, Nat.add_mul_mod_self_right]

theorem dvd_transfer {n d x y : ℕ} (h : x ≡ y [MOD n]) (hx : n ∣ 2^d*x+1) : n ∣ 2^d*y+1 :=
  Nat.modEq_zero_iff_dvd.mp
    (((h.mul_left (2^d)).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hx))

theorem upper_congr {B r m : ℕ} (h : B ≡ r [MOD 3^m]) (hr : 0 < r) (hB : 0 < B) :
    6*B-1 ≡ 6*r-1 [MOD 3^(m+1)] := by
  have h6 : 6*B ≡ 6*r [MOD 6*3^m] := h.mul_left' 6
  have h3 : 6*B ≡ 6*r [MOD 3^(m+1)] := h6.of_dvd ⟨2, by rw [pow_succ]; ring⟩
  have e1 : 6*B = (6*B-1)+1 := by omega
  have e2 : 6*r = (6*r-1)+1 := by omega
  rw [e1, e2] at h3
  exact Nat.ModEq.add_right_cancel' 1 h3

theorem upper_shift {r t Q : ℕ} (hr : 0 < r) :
    6*(r+t*3^Q)-1 = (6*r-1) + (2*t)*3^(Q+1) := by
  have e : (2*t)*3^(Q+1) = 6*(t*3^Q) := by rw [pow_succ]; ring
  rw [e]
  generalize t*3^Q = X
  omega

/-- Two digit lifts differing by a unit digit cannot both keep a phase below the
period `2·3^(q−1)` at precision `q+1`. -/
theorem lift_unique {c q a b s e : ℕ} (hq : 0 < q) (he : ¬ 3 ∣ e)
    (ha : a < 2*3^(q-1)) (hb : b < 2*3^(q-1))
    (pa : 3^(q+1) ∣ 2^a*(c+s*3^q)+1) (pb : 3^(q+1) ∣ 2^b*(c+(s+e)*3^q)+1) : False := by
  have qa : 3^q ∣ 2^a*c+1 := by
    have h1 : 3^q ∣ 2^a*(c+s*3^q)+1 := (Nat.pow_dvd_pow 3 (Nat.le_succ q)).trans pa
    have e1 : 2^a*(c+s*3^q)+1 = (2^a*c+1) + 3^q*(2^a*s) := by ring
    rw [e1] at h1
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp h1
  have qb : 3^q ∣ 2^b*c+1 := by
    have h1 : 3^q ∣ 2^b*(c+(s+e)*3^q)+1 := (Nat.pow_dvd_pow 3 (Nat.le_succ q)).trans pb
    have e1 : 2^b*(c+(s+e)*3^q)+1 = (2^b*c+1) + 3^q*(2^b*(s+e)) := by ring
    rw [e1] at h1
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp h1
  have hab : a = b := by
    rcases le_total a b with h | h
    · by_contra ne
      have per := TriplingSpectrumAudit.common_phase_period h hq qa qb
      have := Nat.le_of_dvd (by omega) per
      omega
    · by_contra ne
      have per := TriplingSpectrumAudit.common_phase_period h hq qb qa
      have := Nat.le_of_dvd (by omega) per
      omega
  subst hab
  have e2 : 2^a*(c+(s+e)*3^q)+1 = (2^a*(c+s*3^q)+1) + 3^q*(2^a*e) := by ring
  rw [e2] at pb
  have h3 : 3^(q+1) ∣ 3^q*(2^a*e) := (Nat.dvd_add_right pa).mp pb
  rw [pow_succ] at h3
  have h4 : 3 ∣ 2^a*e := Nat.dvd_of_mul_dvd_mul_left (by positivity) h3
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h4 with h5 | h5
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h5
    omega
  · exact he h5

/-- Lower phases excluded at precisions `47..Q` below the period. -/
def LowOK (Q r : ℕ) : Prop :=
  ∀ p d, 46 < p → p ≤ Q → d < 2*3^(p-2) → ¬ 3^p ∣ 2^d*r+1

/-- Upper phases excluded at precisions `48..Q+1` below the period. -/
def UpOK (Q r : ℕ) : Prop :=
  ∀ p d, 47 < p → p ≤ Q+1 → d < 2*3^(p-2) → ¬ 3^p ∣ 2^d*(6*r-1)+1

/-- One ternary digit avoiding the new lower and upper phases simultaneously. -/
theorem lift {Q r : ℕ} (hQ : 46 ≤ Q) (hr : 0 < r) (low : LowOK Q r) (up : UpOK Q r) :
    ∃ t < 3, LowOK (Q+1) (r+t*3^Q) ∧ UpOK (Q+1) (r+t*3^Q) := by
  let BL : ℕ → Prop := fun t => ∃ d < 2*3^(Q-1), 3^(Q+1) ∣ 2^d*(r+t*3^Q)+1
  let BU : ℕ → Prop := fun t => ∃ d < 2*3^Q, 3^(Q+1+1) ∣ 2^d*(6*(r+t*3^Q)-1)+1
  have uL : ∀ t t', t < t' → t' < 3 → BL t → BL t' → False := by
    rintro t t' htt ht' ⟨a, ha, pa⟩ ⟨b, hb, pb⟩
    obtain ⟨e, rfl⟩ : ∃ e, t' = t + e := ⟨t'-t, by omega⟩
    exact lift_unique (c:=r) (q:=Q) (s:=t) (e:=e) (by omega) (by omega) ha hb pa pb
  have uU : ∀ t t', t < t' → t' < 3 → BU t → BU t' → False := by
    rintro t t' htt ht' ⟨a, ha, pa⟩ ⟨b, hb, pb⟩
    rw [upper_shift hr] at pa
    rw [upper_shift hr] at pb
    have e : 2*t' = 2*t + 2*(t'-t) := by omega
    rw [e] at pb
    have ha' : a < 2*3^(Q+1-1) := by simpa using ha
    have hb' : b < 2*3^(Q+1-1) := by simpa using hb
    exact lift_unique (c:=6*r-1) (q:=Q+1) (s:=2*t) (e:=2*(t'-t)) (by omega) (by omega)
      ha' hb' pa pb
  have good : ∃ t < 3, ¬ BL t ∧ ¬ BU t := by
    by_contra hno
    have c : ∀ t < 3, ¬ BL t → BU t := fun t ht hl => by
      by_contra hu
      exact hno ⟨t, ht, hl, hu⟩
    by_cases l0 : BL 0
    · by_cases l1 : BL 1
      · exact uL 0 1 (by norm_num) (by norm_num) l0 l1
      · by_cases l2 : BL 2
        · exact uL 0 2 (by norm_num) (by norm_num) l0 l2
        · exact uU 1 2 (by norm_num) (by norm_num) (c 1 (by norm_num) l1) (c 2 (by norm_num) l2)
    · by_cases l1 : BL 1
      · by_cases l2 : BL 2
        · exact uL 1 2 (by norm_num) (by norm_num) l1 l2
        · exact uU 0 2 (by norm_num) (by norm_num) (c 0 (by norm_num) l0) (c 2 (by norm_num) l2)
      · exact uU 0 1 (by norm_num) (by norm_num) (c 0 (by norm_num) l0) (c 1 (by norm_num) l1)
  obtain ⟨t, ht, gl, gu⟩ := good
  refine ⟨t, ht, ?_, ?_⟩
  · intro p d hp hpQ hd hdiv
    rcases Nat.lt_or_ge p (Q+1) with h | h
    · exact low p d hp (by omega) hd (dvd_transfer (shift_modEq r t (by omega)) hdiv)
    · have pe : p = Q+1 := by omega
      subst pe
      have e : Q+1-2 = Q-1 := by omega
      rw [e] at hd
      exact gl ⟨d, hd, hdiv⟩
  · intro p d hp hpQ hd hdiv
    rcases Nat.lt_or_ge p (Q+2) with h | h
    · rw [upper_shift hr] at hdiv
      exact up p d hp (by omega) hd (dvd_transfer (shift_modEq (6*r-1) (2*t) (by omega)) hdiv)
    · have pe : p = Q+1+1 := by omega
      subst pe
      have e : Q+1+1-2 = Q := by omega
      rw [e] at hd
      exact gu ⟨d, hd, hdiv⟩

/-- Iterated digit choice from the C₂ centre. -/
theorem chain (n : ℕ) :
    ∃ r, 0 < r ∧ r < 3^(46+n) ∧ r ≡ b0 [MOD 3^46] ∧ LowOK (46+n) r ∧ UpOK (46+n) r := by
  induction n with
  | zero =>
    refine ⟨b0, b0_pos, b0_lt, Nat.ModEq.refl _, ?_, ?_⟩
    · intro p d hp hpQ; exfalso; omega
    · intro p d hp hpQ; exfalso; omega
  | succ n ih =>
    obtain ⟨r, rp, rl, rb, lo, up⟩ := ih
    obtain ⟨t, ht, lo', up'⟩ := lift (by omega) rp lo up
    refine ⟨r + t*3^(46+n), by omega, ?_, (shift_modEq r t (by omega)).trans rb, lo', up'⟩
    have m := Nat.mul_le_mul_right (3^(46+n)) (show t ≤ 2 by omega)
    rw [show 46+(n+1) = (46+n)+1 by omega, pow_succ]
    omega

/-- Simultaneous bank phase rejection at every large band cutoff: an odd modulus
`3^Q = O(L)` inside the C₂ ternary class on which both original banks fail. -/
theorem simultaneous_bank_rejection (L : ℕ) (hL : 18 ≤ L) :
    ∃ Q r : ℕ, 47 ≤ Q ∧ 3^Q ≤ 3^47 + 27*(L+2) ∧ L+2 < 2*3^(Q-2) ∧ r < 3^Q ∧
      r ≡ b0 [MOD 3^46] ∧
      ∀ B, 2^L ≤ B → B < 2^(L+1) → B ≡ r [MOD 3^Q] →
        TriplingExactWordDecision.bank B B = false ∧
        TriplingExactWordDecision.bank B (6*B-1) = false := by
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = max 47 (Nat.log 3 (L+2) + 3) := ⟨_, rfl⟩
  have hQ47 : 47 ≤ Q := by rw [hQdef]; exact le_max_left _ _
  have hQlog : Nat.log 3 (L+2) + 3 ≤ Q := by rw [hQdef]; exact le_max_right _ _
  have hlt : L+2 < 3^(Nat.log 3 (L+2)+1) := Nat.lt_pow_succ_log_self (by decide) _
  have period : L+2 < 2*3^(Q-2) := by
    have := Nat.pow_le_pow_right (show 0 < 3 by decide)
      (show Nat.log 3 (L+2)+1 ≤ Q-2 by omega)
    omega
  have size : 3^Q ≤ 3^47 + 27*(L+2) := by
    rcases le_total 47 (Nat.log 3 (L+2)+3) with h | h
    · have e : Q = Nat.log 3 (L+2) + 3 := hQdef.trans (max_eq_right h)
      have a := Nat.pow_log_le_self 3 (show L+2 ≠ 0 by omega)
      rw [e, pow_add, show (3:ℕ)^3 = 27 by norm_num]
      omega
    · have e : Q = 47 := hQdef.trans (max_eq_left h)
      rw [e]
      omega
  obtain ⟨r, rp, rl, rb, low, up⟩ := chain (Q-46)
  rw [show 46 + (Q-46) = Q by omega] at rl low up
  refine ⟨Q, r, hQ47, size, period, rl, rb, ?_⟩
  intro B lo hi hB
  have K18 : 196609 ≤ B := by
    have a : 2^18 ≤ 2^L := Nat.pow_le_pow_right (by decide) hL
    have b : (196609:ℕ) ≤ 2^18 := by norm_num
    omega
  have Bpos : 0 < B := by omega
  have logB : (B+1).log2 ≤ L+1 := by
    have e : 2^(L+2) = 2^(L+1)*2 := pow_succ 2 (L+1)
    have : (B+1).log2 < L+2 := (Nat.log2_lt (by omega)).mpr (by omega)
    omega
  have hB46 : B ≡ b0 [MOD 3^46] := (hB.of_dvd (pow_dvd_pow 3 (by omega))).trans rb
  constructor
  · cases hb : TriplingExactWordDecision.bank B B with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨d, h, u, y, u0, yp, dy, ter, pay⟩ :=
        (TriplingExactWordDecision.bank_iff (le_refl B)).mp hb
      obtain ⟨dh, hlog⟩ := TriplingExactWordDecision.bounds (le_refl B) u0 yp dy ter pay
      have dvd : 3^h ∣ 2^d*B+1 := ⟨u, ter.symm⟩
      rcases Nat.lt_or_ge h 47 with h1 | h1
      · exact lower_finite h h1 d dh
          (dvd_transfer (hB46.of_dvd (pow_dvd_pow 3 (by omega))) dvd)
      rcases Nat.lt_or_ge Q h with h2 | h2
      · have dQ : 3^Q ∣ 2^d*B+1 := (pow_dvd_pow 3 h2.le).trans dvd
        exact low Q d (by omega) le_rfl (by omega) (dvd_transfer hB dQ)
      · have := period_large (h := h) (by omega)
        exact low h d (by omega) h2 (by omega)
          (dvd_transfer (hB.of_dvd (pow_dvd_pow 3 h2)) dvd)
  · have BZ : B ≤ 6*B-1 := by omega
    cases hb : TriplingExactWordDecision.bank B (6*B-1) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨d, h, u, y, u0, yp, dy, ter, pay⟩ :=
        (TriplingExactWordDecision.bank_iff BZ).mp hb
      obtain ⟨dh, hlog⟩ := TriplingExactWordDecision.bounds BZ u0 yp dy ter pay
      have dvd : 3^h ∣ 2^d*(6*B-1)+1 := ⟨u, ter.symm⟩
      have Zr : 6*B-1 ≡ 6*r-1 [MOD 3^(Q+1)] := upper_congr hB rp Bpos
      rcases Nat.lt_or_ge h 48 with h1 | h1
      · have Zb : 6*B-1 ≡ 6*b0-1 [MOD 3^h] :=
          (upper_congr hB46 b0_pos Bpos).of_dvd (pow_dvd_pow 3 (by omega))
        have fee := upper_wallet K18 dy ter pay
        rcases upper_finite h h1 d dh (dvd_transfer Zb dvd) with ⟨rfl, rfl⟩ | ⟨rfl, _, h31⟩
        · norm_num at fee
        · exact absurd fee (not_le.mpr (fee_small h (by omega)))
      rcases Nat.lt_or_ge (Q+1) h with h2 | h2
      · have dQ : 3^(Q+1) ∣ 2^d*(6*B-1)+1 := (pow_dvd_pow 3 h2.le).trans dvd
        have m : 3^(Q-2) ≤ 3^(Q+1-2) := Nat.pow_le_pow_right (by decide) (by omega)
        exact up (Q+1) d (by omega) le_rfl (by omega) (dvd_transfer Zr dQ)
      · have := period_large (h := h) (by omega)
        exact up h d (by omega) h2 (by omega)
          (dvd_transfer (Zr.of_dvd (pow_dvd_pow 3 h2)) dvd)

/-- The rejecting class is a subclass of C₂ once the binary C₂ condition is added. -/
theorem c2_band_rejection (L : ℕ) (hL : 18 ≤ L) :
    ∃ Q r : ℕ, 47 ≤ Q ∧ 3^Q ≤ 3^47 + 27*(L+2) ∧ r < 3^Q ∧
      ∀ B, 2^L ≤ B → B < 2^(L+1) → B % 4096 = 1370 → B ≡ r [MOD 3^Q] →
        (B % 4096 = 1370 ∧ B ≡ b0 [MOD 3^46]) ∧
        TriplingExactWordDecision.bank B B = false ∧
        TriplingExactWordDecision.bank B (6*B-1) = false := by
  obtain ⟨Q, r, hQ, size, _, rl, rb, all⟩ := simultaneous_bank_rejection L hL
  refine ⟨Q, r, hQ, size, rl, fun B lo hi h4 hB => ⟨⟨h4, ?_⟩, all B lo hi hB⟩⟩
  exact (hB.of_dvd (pow_dvd_pow 3 (by omega))).trans rb

#print axioms lower_finite
#print axioms upper_finite
#print axioms lower_wallet
#print axioms upper_wallet
#print axioms lift
#print axioms simultaneous_bank_rejection
#print axioms c2_band_rejection

end CollatzConjecture.C2SimultaneousBankPhase
