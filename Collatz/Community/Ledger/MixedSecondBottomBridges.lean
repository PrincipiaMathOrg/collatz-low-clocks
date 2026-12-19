import Collatz.Community.Ledger.MixedSecondElevenAnchors

/-! # One-bottom-purchase bridges for the 2026 second callback

For a row `(s, P, rho, c, ...)` and every `t` with `2^(m t + P) % 3^(s+2) = rho`, put
`y = 2^(m t - c) / 3^(s+2)` and `n = N0 + 9 * 2^(P+c) * y`. Then
`n % 9 = 1`, `W n = 1000 f n < W (B t)`, and ordinary orbit contacts
`T^[i1] n = T^[j1] x`, `T^[i2] (9n-1) = T^[j2] x'` with `{x, x'} = {d t, 9 d t - 1}`.
So one purchase `Q n` at the parent wallet gives `Q (d t)`, without the Low0 wallet.
Findings n-55efbfce6a, n-46f3f9e64b. -/

namespace CollatzConjecture.MixedSecondBottomBridges
open Function Finset TriplingNineStackedThree
open MixedNamedEvenHelper (a B)
open MixedSecondTrajectory (m d)
open EvenCoverActualParent (W)
open IndependentParentFrontier (Menu Refines Q)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

structure BridgeRow where
  s : ℕ
  P : ℕ
  rho : ℕ
  c : ℕ
  u : ℕ
  z0 : ℕ
  N0 : ℕ
  D0 : ℕ
  i1 : ℕ
  j1 : ℕ
  i2 : ℕ
  j2 : ℕ
  swap : Bool
  A1 : ℕ
  B1 : ℕ
  A2 : ℕ
  B2 : ℕ
  f : ℕ

def BridgeRow.Phase (row : BridgeRow) (t : ℕ) : Prop :=
  (2 : ℕ) ^ (m t + row.P) % 3 ^ (row.s + 2) = row.rho

instance (row : BridgeRow) (t : ℕ) : Decidable (row.Phase t) := by
  unfold BridgeRow.Phase
  infer_instance

/-- The bought bottom parent at index `t`. -/
def BridgeRow.helper (row : BridgeRow) (t : ℕ) : ℕ :=
  row.N0 + 9 * 2 ^ (row.P + row.c) * (2 ^ (m t - row.c) / 3 ^ (row.s + 2))

def BridgeRow.dL (row : BridgeRow) : ℕ := if row.swap then 9 * row.D0 - 1 else row.D0
def BridgeRow.dU (row : BridgeRow) : ℕ := if row.swap then row.D0 else 9 * row.D0 - 1
def BridgeRow.kL (row : BridgeRow) : ℕ := if row.swap then 2187 else 243
def BridgeRow.kU (row : BridgeRow) : ℕ := if row.swap then 243 else 2187

/-- Residue data of a cheap bottom parent (rows 303, 224, 314), all read modulo `9 * 2^26`. -/
def RowOK (f N0 : ℕ) : Prop :=
  (f = 81 ∧ N0 % 144 = 91 ∧ (N0 % 1152) / 144 % 8 ≠ 5 ∧ (3 * N0 - 1) % 2 ^ 23 ≠ 0) ∨
  (f = 122 ∧ N0 % 144 = 91 ∧ (N0 % 1152) / 144 % 8 = 5 ∧ (3 * N0 - 1) % 2 ^ 23 ≠ 0) ∨
  (f = 81 ∧ N0 % 288 = 244 ∧ (N0 - 20) % 2 ^ 21 ≠ 0 ∧ (N0 % 1152) / 288 % 4 ≠ 1) ∨
  (f = 243 ∧ N0 % 288 = 82 ∧ (9 * N0 - 2) % 2 ^ 26 ≠ 0 ∧ (N0 % 1152) / 288 % 4 ≠ 3)

instance (f N0 : ℕ) : Decidable (RowOK f N0) := by
  unfold RowOK
  infer_instance

structure BridgeCert (row : BridgeRow) : Prop where
  hc : row.c ≤ 769
  hprec : 26 ≤ row.P + row.c
  hbig : 3 ^ (row.s + 2) ≤ 2 ^ (769 - row.c)
  hinv : (row.u * 2 ^ (row.P + row.c)) % 3 ^ (row.s + 2) = 1
  hz0 : (row.u * row.rho) % 3 ^ (row.s + 2) = row.z0
  hz0lt : row.z0 < 3 ^ (row.s + 2)
  hD0 : 243 * 2 ^ row.c * row.z0 = row.D0 + 1430
  hD0pos : 1 ≤ row.D0
  hN0pos : 1 ≤ row.N0
  hN09 : row.N0 % 9 = 1
  hA1 : 2 ^ row.i1 * row.A1 = 9 * 2 ^ (row.P + row.c)
  hB1 : 2 ^ row.j1 * row.B1 = row.kL * 2 ^ row.c * 3 ^ (row.s + 2)
  hA2 : 2 ^ row.i2 * row.A2 = 81 * 2 ^ (row.P + row.c)
  hB2 : 2 ^ row.j2 * row.B2 = row.kU * 2 ^ row.c * 3 ^ (row.s + 2)
  hstepL : shortcutStep^[row.i1] row.N0 = shortcutStep^[row.j1] row.dL
  hslopeL : shortcutSlope row.i1 row.N0 * row.A1 = shortcutSlope row.j1 row.dL * row.B1
  hstepU : shortcutStep^[row.i2] (9 * row.N0 - 1) = shortcutStep^[row.j2] row.dU
  hslopeU : shortcutSlope row.i2 (9 * row.N0 - 1) * row.A2 =
    shortcutSlope row.j2 row.dU * row.B2
  hrow : RowOK row.f row.N0
  hbudget : 1000 * row.f * (9 * 2 ^ (row.P + row.c)) ≤ 81000 * (2 * 2 ^ row.c * 3 ^ (row.s + 2))
  hbase : 1000 * row.f * (row.N0 + 9 * 2 ^ (row.P + row.c)) + 81000 * 12 <
    81000 * (2 * 2 ^ row.c * (row.z0 + 3 ^ (row.s + 2)))

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

private theorem ofContact {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {i j x y : ℕ} (hit : shortcutStep^[i] x = shortcutStep^[j] y) : P x ↔ P y := by
  have hl := label inv i x
  rw [hit] at hl
  exact hl.trans (label inv j y).symm

/-- Two affine rays with equal base images and equal slopes meet. -/
theorem contact {x0 x1 i j A K y : ℕ}
    (hs : shortcutStep^[i] x0 = shortcutStep^[j] x1)
    (hl : shortcutSlope i x0 * A = shortcutSlope j x1 * K) :
    shortcutStep^[i] (x0 + 2 ^ i * (A * y)) = shortcutStep^[j] (x1 + 2 ^ j * (K * y)) := by
  rw [shortcutIterate_add_pow, shortcutIterate_add_pow, hs, ← mul_assoc, ← mul_assoc, hl]

/-- Price of a cheap bottom parent, read from its residue modulo `9 * 2^26`. -/
theorem rowPrice {f N0 n : ℕ} (ok : RowOK f N0) (hn : n % 603979776 = N0 % 603979776) :
    W n = 1000 * f * n := by
  have e1 : n % 1152 = N0 % 1152 := by omega
  rcases ok with ⟨hf, h91, h8, hlow⟩ | ⟨hf, h91, h8, hlow⟩ | ⟨hf, h244, hlow, h4⟩ |
    ⟨hf, h82, hlow, h3⟩
  · subst hf
    have i : n = 91 + 144 * (n / 144) := by omega
    have lo : ¬ 2 ^ 23 ∣ 3 * n - 1 := by
      rintro ⟨v, hv⟩; norm_num at hv hlow; omega
    have e0 : ThreeExtendedSkipRank.W n = residueRank n := by
      unfold ThreeExtendedSkipRank.W
      split_ifs with c1 c2
      · exfalso
        rcases c1 with h | ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact h (Or.inr (Or.inl (by omega)))
        · omega
        · exact lo h
        · omega
      · exfalso; obtain ⟨h, _, _⟩ := c2; omega
      · rfl
    have e2 : residueRank n = 81 * n := by
      rw [i, residueRank_303, ite_eq_right (by omega)]
    show ThreeLow224RankWindow.W 1 n = 1000 * 81 * n
    unfold ThreeLow224RankWindow.W
    split_ifs with c1 c2
    · exfalso; obtain ⟨h, _⟩ := c1; omega
    · rw [e0, e2]; ring
    · rw [e0, e2]; ring
  · subst hf
    have i : n = 91 + 144 * (n / 144) := by omega
    have lo : ¬ 2 ^ 23 ∣ 3 * n - 1 := by
      rintro ⟨v, hv⟩; norm_num at hv hlow; omega
    have e0 : ThreeExtendedSkipRank.W n = residueRank n := by
      unfold ThreeExtendedSkipRank.W
      split_ifs with c1 c2
      · exfalso
        rcases c1 with h | ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact h (Or.inr (Or.inl (by omega)))
        · omega
        · exact lo h
        · omega
      · exfalso; obtain ⟨h, _, _⟩ := c2; omega
      · rfl
    have e2 : residueRank n = 122 * n := by
      rw [i, residueRank_303, ite_eq_left (by omega)]
    show ThreeLow224RankWindow.W 1 n = 1000 * 122 * n
    unfold ThreeLow224RankWindow.W
    split_ifs with c1 c2
    · exfalso; obtain ⟨h, _⟩ := c1; omega
    · rw [e0, e2]; ring
    · rw [e0, e2]; ring
  · subst hf
    have i : n = 244 + 288 * (n / 288) := by omega
    have lo : ¬ 2 ^ 19 ∣ 56 + 72 * (n / 288) := by
      rintro ⟨v, hv⟩; norm_num at hv hlow; omega
    have e0 : ThreeExtendedSkipRank.W n = residueRank n := by
      unfold ThreeExtendedSkipRank.W
      split_ifs with c1 c2
      · exfalso
        rcases c1 with h | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h (Or.inl (by omega))
        · exact lo h
        · omega
        · omega
      · exfalso; obtain ⟨h, _, _⟩ := c2; omega
      · rfl
    have e2 : residueRank n = 81 * n := by
      rw [i, residueRank_224, ite_eq_right (by omega)]
    show ThreeLow224RankWindow.W 1 n = 1000 * 81 * n
    unfold ThreeLow224RankWindow.W
    split_ifs with c1 c2
    · exfalso
      obtain ⟨_, h⟩ := c1
      exact lo ((by decide : (2 : ℕ) ^ 19 ∣ 2 ^ 39).trans h)
    · rw [e0, e2]; ring
    · rw [e0, e2]; ring
  · subst hf
    have i : n = 82 + 288 * (n / 288) := by omega
    have lo : ¬ 2 ^ 22 ∣ 46 + 162 * (n / 288) := by
      rintro ⟨v, hv⟩; norm_num at hv hlow; omega
    have e0 : ThreeExtendedSkipRank.W n = residueRank n := by
      unfold ThreeExtendedSkipRank.W
      split_ifs with c1 c2
      · exfalso
        rcases c1 with h | ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · exact h (Or.inr (Or.inr (by omega)))
        · omega
        · omega
        · exact lo h
      · exfalso; obtain ⟨_, h4, h8⟩ := c2; omega
      · rfl
    have e2 : residueRank n = 243 * n := by
      rw [i, residueRank_314, ite_eq_right (by omega)]
    show ThreeLow224RankWindow.W 1 n = 1000 * 243 * n
    unfold ThreeLow224RankWindow.W
    split_ifs with c1 c2
    · exfalso; obtain ⟨h, _⟩ := c1; omega
    · rw [e0, e2]; ring
    · rw [e0, e2]; ring

theorem BridgeCert.zform {row : BridgeRow} (cert : BridgeCert row) {t : ℕ} (hp : row.Phase t) :
    1 ≤ 2 ^ (m t - row.c) / 3 ^ (row.s + 2) ∧
    (2 : ℕ) ^ (m t) = 2 ^ row.c * (row.z0 + 3 ^ (row.s + 2) * (2 ^ (m t - row.c) / 3 ^ (row.s + 2))) := by
  have hc := cert.hc
  have hm : (2 : ℕ) ^ (m t) = 2 ^ row.c * 2 ^ (m t - row.c) := by
    rw [← pow_add]; congr 1; unfold m; omega
  have hmP : (2 : ℕ) ^ (m t + row.P) = 2 ^ (row.P + row.c) * 2 ^ (m t - row.c) := by
    rw [← pow_add]; congr 1; unfold m; omega
  generalize hZ : (2 : ℕ) ^ (m t - row.c) = Z at hm hmP ⊢
  generalize hM : (3 : ℕ) ^ (row.s + 2) = M
  have hinv := cert.hinv
  have hz0 := cert.hz0
  have hz0lt := cert.hz0lt
  rw [hM] at hinv hz0 hz0lt
  have hpz : (2 ^ (row.P + row.c) * Z) % M = row.rho := by
    have := hp; unfold BridgeRow.Phase at this; rw [hmP, hM] at this; exact this
  have hmod : Z % M = row.z0 := by
    calc Z % M = ((row.u * 2 ^ (row.P + row.c)) % M * (Z % M)) % M := by
          rw [hinv, one_mul, Nat.mod_mod]
      _ = (row.u * (2 ^ (row.P + row.c) * Z)) % M := by rw [← Nat.mul_mod, mul_assoc]
      _ = (row.u * ((2 ^ (row.P + row.c) * Z) % M)) % M := by rw [Nat.mul_mod_mod]
      _ = row.z0 := by rw [hpz, hz0]
  have big : M ≤ Z := by
    rw [← hM, ← hZ]
    exact cert.hbig.trans (Nat.pow_le_pow_right (by decide) (by unfold m; omega))
  have split := Nat.mod_add_div Z M
  rw [hmod] at split
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Z / M) with h0 | h0
    · rw [h0, Nat.mul_zero, Nat.add_zero] at split; omega
    · exact h0
  · rw [hm, split]

theorem BridgeCert.ofBudget {row : BridgeRow} (cert : BridgeCert row)
    {R : ℕ → ℕ} (dominated : ∀ n, R n ≤ W n) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {t C : ℕ}
    (hp : row.Phase t) (purse : W (B t) ≤ R C)
    (below : TriplingAgreementBelowWith R P C) :
    P (d t) ↔ P (9 * d t - 1) := by
  obtain ⟨hy, hZ⟩ := cert.zform hp
  generalize hy' : 2 ^ (m t - row.c) / 3 ^ (row.s + 2) = y at hy hZ
  have hdt : d t = row.D0 + 243 * 2 ^ row.c * 3 ^ (row.s + 2) * y := by
    unfold d
    rw [hZ, show 243 * (2 ^ row.c * (row.z0 + 3 ^ (row.s + 2) * y)) =
      243 * 2 ^ row.c * row.z0 + 243 * 2 ^ row.c * 3 ^ (row.s + 2) * y by ring, cert.hD0]
    omega
  have hD0 := cert.hD0pos
  have hN0 := cert.hN0pos
  have h9d : 9 * d t - 1 = (9 * row.D0 - 1) + 2187 * 2 ^ row.c * 3 ^ (row.s + 2) * y := by
    rw [hdt, show 9 * (row.D0 + 243 * 2 ^ row.c * 3 ^ (row.s + 2) * y) =
      9 * row.D0 + 2187 * 2 ^ row.c * 3 ^ (row.s + 2) * y by ring]
    omega
  -- the bought parent
  generalize hn : row.N0 + 9 * 2 ^ (row.P + row.c) * y = n
  have hn9 : 9 * n - 1 = (9 * row.N0 - 1) + 81 * 2 ^ (row.P + row.c) * y := by
    rw [← hn, show 9 * (row.N0 + 9 * 2 ^ (row.P + row.c) * y) =
      9 * row.N0 + 81 * 2 ^ (row.P + row.c) * y by ring]
    omega
  have nL : n = row.N0 + 2 ^ row.i1 * (row.A1 * y) := by
    rw [← hn, ← mul_assoc, cert.hA1]
  have nU : 9 * n - 1 = (9 * row.N0 - 1) + 2 ^ row.i2 * (row.A2 * y) := by
    rw [hn9, ← mul_assoc, cert.hA2]
  -- residues and price of the bought parent
  have hres : n % 603979776 = row.N0 % 603979776 := by
    have e : 9 * 2 ^ (row.P + row.c) * y = 603979776 * (2 ^ (row.P + row.c - 26) * y) := by
      rw [show (603979776 : ℕ) = 9 * 2 ^ 26 by norm_num, show 9 * 2 ^ 26 * (2 ^ (row.P + row.c - 26) * y)
        = 9 * (2 ^ 26 * 2 ^ (row.P + row.c - 26)) * y by ring, ← pow_add,
        show 26 + (row.P + row.c - 26) = row.P + row.c by have := cert.hprec; omega]
    rw [← hn, e, Nat.add_mul_mod_self_left]
  have hn9' : n % 9 = 1 := by have := cert.hN09; omega
  have hnpos : 0 < n := by omega
  have price := rowPrice cert.hrow hres
  have hBt : B t = 2 * 2 ^ (m t) - 12 := by
    unfold B
    have same : a t = m t + 1 := by unfold a m; omega
    rw [same, pow_succ, Nat.mul_comm ((2 : ℕ) ^ (m t)) 2]
  have cost : R n < R C := by
    apply (dominated n).trans_lt
    apply lt_of_lt_of_le _ purse
    rw [price, MixedPhysicalMember.price t, hBt, hZ]
    obtain ⟨y', rfl⟩ : ∃ y', y = 1 + y' := ⟨y - 1, by omega⟩
    have hb := cert.hbudget
    have hb' := Nat.mul_le_mul_right y' hb
    have base := cert.hbase
    rw [← hn]
    generalize 2 ^ (row.P + row.c) = X at hb hb' base ⊢
    generalize 2 ^ row.c = E at hb hb' base ⊢
    generalize 3 ^ (row.s + 2) = M at hb hb' base ⊢
    have l : 1000 * row.f * (row.N0 + 9 * X * (1 + y')) =
        1000 * row.f * (row.N0 + 9 * X) + 1000 * row.f * (9 * X) * y' := by ring
    have r : 2 * (E * (row.z0 + M * (1 + y'))) =
        2 * E * (row.z0 + M) + 2 * E * M * y' := by ring
    have r2 : 81000 * (2 * E * M) * y' = 81000 * (2 * E * M * y') := by ring
    rw [l, r]
    rw [r2] at hb'
    omega
  have q : P n ↔ P (9 * n - 1) := below n hnpos hn9' cost
  -- the two contacts
  have lo : shortcutStep^[row.i1] n = shortcutStep^[row.j1]
      (row.dL + 2 ^ row.j1 * (row.B1 * y)) := by
    rw [nL]; exact contact cert.hstepL cert.hslopeL
  have hi : shortcutStep^[row.i2] (9 * n - 1) = shortcutStep^[row.j2]
      (row.dU + 2 ^ row.j2 * (row.B2 * y)) := by
    rw [nU]; exact contact cert.hstepU cert.hslopeU
  have eL : row.dL + 2 ^ row.j1 * (row.B1 * y) = if row.swap then 9 * d t - 1 else d t := by
    rw [← mul_assoc, cert.hB1]
    unfold BridgeRow.dL BridgeRow.kL
    by_cases hs : row.swap = true
    · rw [if_pos hs, if_pos hs, if_pos hs, h9d]
    · rw [if_neg hs, if_neg hs, if_neg hs, hdt]
  have eU : row.dU + 2 ^ row.j2 * (row.B2 * y) = if row.swap then d t else 9 * d t - 1 := by
    rw [← mul_assoc, cert.hB2]
    unfold BridgeRow.dU BridgeRow.kU
    by_cases hs : row.swap = true
    · rw [if_pos hs, if_pos hs, if_pos hs, hdt]
    · rw [if_neg hs, if_neg hs, if_neg hs, h9d]
  rw [eL] at lo
  rw [eU] at hi
  have l1 := ofContact inv lo
  have l2 := ofContact inv hi
  by_cases hs : row.swap = true
  · rw [if_pos hs] at l1 l2
    exact l2.symm.trans (q.symm.trans l1)
  · rw [if_neg hs] at l1 l2
    exact l1.symm.trans (q.trans l2)

/-! ## Tables of certified rows and the guarded-menu filter -/

/-- Some row of the table is in phase at `t`. -/
def AnyRow (T : List BridgeRow) (t : ℕ) : Prop := ∃ row ∈ T, row.Phase t

instance (T : List BridgeRow) (t : ℕ) : Decidable (AnyRow T t) := by
  unfold AnyRow
  infer_instance

theorem anyOfBudget {T : List BridgeRow} (certs : ∀ row ∈ T, BridgeCert row)
    {R : ℕ → ℕ} (dominated : ∀ n, R n ≤ W n) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {t C : ℕ}
    (hp : AnyRow T t) (purse : W (B t) ≤ R C)
    (below : TriplingAgreementBelowWith R P C) :
    P (d t) ↔ P (9 * d t - 1) := by
  obtain ⟨row, mem, h⟩ := hp
  exact (certs row mem).ofBudget dominated inv h purse below

def Buy (T : List BridgeRow) (R : ℕ → ℕ) (b n : ℕ) : Prop :=
  n = d (MixedSecondGuardedCriterion.index n) ∧
    AnyRow T (MixedSecondGuardedCriterion.index n) ∧
    W (B (MixedSecondGuardedCriterion.index n)) ≤ R b

instance (T : List BridgeRow) (R : ℕ → ℕ) (b n : ℕ) : Decidable (Buy T R b n) := by
  unfold Buy
  infer_instance

theorem paid {T : List BridgeRow} (certs : ∀ row ∈ T, BridgeCert row)
    {R : ℕ → ℕ} (domination : ∀ n, R n ≤ W n)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b n : ℕ} (below : TriplingAgreementBelowWith R P b) (buy : Buy T R b n) : Q P n := by
  obtain ⟨form, phase, purse⟩ := buy
  have pay := anyOfBudget certs domination inv phase purse below
  exact form.symm ▸ pay

def filter (T : List BridgeRow) (R : ℕ → ℕ) (F : Menu) (b : ℕ) : Finset ℕ :=
  (F b).filter fun n => ¬ Buy T R b n

theorem refines {T : List BridgeRow} (certs : ∀ row ∈ T, BridgeCert row) (F : Menu) :
    Refines F (filter T W F) := by
  apply IndependentParentFrontier.filter_paid F (Buy T W)
  intro P inv b below n buy
  exact paid certs (fun _ => le_rfl) inv below buy

/-! ## The 41 rows at `s = 14, 15` (71 classes of `t` modulo `3^15`) -/

/-- s = 14, t = 339601 mod 3^14, row 314, factor 243. -/
def r14_339601 : BridgeRow :=
  ⟨14, 21, 34099639, 23, 4539454, 15417319, 56706272642386, 31427152456972906, 30, 9, 44, 23, false, 147456, 171382426877952, 81, 94143178827, 243⟩

theorem c14_339601 : BridgeCert r14_339601 := by
  constructor <;> decide +kernel

/-- s = 14, t = 354037 mod 3^14, row 303, factor 81. -/
def r14_354037 : BridgeRow :=
  ⟨14, 22, 7955285, 23, 2269727, 33659977, 247608787610683, 68613565619108458, 31, 9, 45, 23, false, 147456, 171382426877952, 81, 94143178827, 81⟩

theorem c14_354037 : BridgeCert r14_354037 := by
  constructor <;> decide +kernel

/-- s = 14, t = 721669 mod 3^14, row 314, factor 243. -/
def r14_721669 : BridgeRow :=
  ⟨14, 21, 34265527, 23, 4539454, 40072018, 147388451781970, 81684073537337962, 30, 9, 44, 23, false, 147456, 171382426877952, 81, 94143178827, 243⟩

theorem c14_721669 : BridgeCert r14_721669 := by
  constructor <;> decide +kernel

/-- s = 14, t = 1136740 mod 3^14, row 303, factor 81. -/
def r14_1136740 : BridgeRow :=
  ⟨14, 23, 33058837, 23, 22658224, 5393002, 79343767038331, 10993266472254058, 32, 9, 46, 23, false, 147456, 171382426877952, 81, 94143178827, 81⟩

theorem c14_1136740 : BridgeCert r14_1136740 := by
  constructor <;> decide +kernel

/-- s = 14, t = 1211855 mod 3^14, row 303, factor 81. -/
def r14_1211855 : BridgeRow :=
  ⟨14, 23, 22230901, 23, 22658224, 22163089, 326071262437147, 45177944162695786, 32, 9, 46, 23, false, 147456, 171382426877952, 81, 94143178827, 81⟩

theorem c14_1211855 : BridgeCert r14_1211855 := by
  constructor <;> decide +kernel

/-- s = 14, t = 1858627 mod 3^14, row 314, factor 243. -/
def r14_1858627 : BridgeRow :=
  ⟨14, 21, 33989047, 23, 4539454, 42027574, 154581160949074, 85670340964907626, 30, 9, 44, 23, false, 147456, 171382426877952, 81, 94143178827, 243⟩

theorem c14_1858627 : BridgeCert r14_1858627 := by
  constructor <;> decide +kernel

/-- s = 14, t = 2178818 mod 3^14, row 303, factor 81. -/
def r14_2178818 : BridgeRow :=
  ⟨14, 23, 17862517, 25, 5664556, 16081228, 946371025356571, 131121942550805098, 48, 25, 32, 9, true, 9, 94143178827, 5308416, 685529707511808, 81⟩

theorem c14_2178818 : BridgeCert r14_2178818 := by
  constructor <;> decide +kernel

/-- s = 14, t = 2185948 mod 3^14, row 303, factor 81. -/
def r14_2185948 : BridgeRow :=
  ⟨14, 23, 22536181, 23, 22658224, 33281761, 489653126664859, 67842598118619754, 46, 23, 32, 9, true, 9, 94143178827, 1327104, 171382426877952, 81⟩

theorem c14_2185948 : BridgeCert r14_2185948 := by
  constructor <;> decide +kernel

/-- s = 14, t = 2585506 mod 3^14, row 303, factor 81. -/
def r14_2585506 : BridgeRow :=
  ⟨14, 21, 28302550, 23, 4539454, 19376680, 71269155096571, 39498039605328490, 30, 9, 44, 23, false, 147456, 171382426877952, 81, 94143178827, 81⟩

theorem c14_2585506 : BridgeCert r14_2585506 := by
  constructor <;> decide +kernel

/-- s = 14, t = 2742727 mod 3^14, row 303, factor 81. -/
def r14_2742727 : BridgeRow :=
  ⟨14, 23, 38517589, 23, 22658224, 4080802, 60038213080123, 8318436337777258, 32, 9, 46, 23, false, 147456, 171382426877952, 81, 94143178827, 81⟩

theorem c14_2742727 : BridgeCert r14_2742727 := by
  constructor <;> decide +kernel

/-- s = 14, t = 3560113 mod 3^14, row 303, factor 81. -/
def r14_3560113 : BridgeRow :=
  ⟨14, 23, 22956085, 23, 22658224, 39803395, 585601729837147, 81136503886969450, 46, 23, 32, 9, true, 9, 94143178827, 1327104, 171382426877952, 81⟩

theorem c14_3560113 : BridgeCert r14_3560113 := by
  constructor <;> decide +kernel

/-- s = 14, t = 3569800 mod 3^14, row 303, factor 81. -/
def r14_3569800 : BridgeRow :=
  ⟨14, 22, 42847574, 23, 2269727, 24294352, 178713581548411, 49522378316708458, 31, 9, 45, 23, false, 147456, 171382426877952, 81, 94143178827, 81⟩

theorem c14_3569800 : BridgeCert r14_3569800 := by
  constructor <;> decide +kernel

/-- s = 14, t = 3597574 mod 3^14, row 303, factor 81. -/
def r14_3597574 : BridgeRow :=
  ⟨14, 22, 132629, 23, 2269727, 5902330, 43418591028091, 12031496835562090, 31, 9, 45, 23, false, 147456, 171382426877952, 81, 94143178827, 81⟩

theorem c14_3597574 : BridgeCert r14_3597574 := by
  constructor <;> decide +kernel

/-- s = 14, t = 4264609 mod 3^14, row 224, factor 81. -/
def r14_4264609 : BridgeRow :=
  ⟨14, 23, 30242467, 23, 22658224, 28911757, 425360070713332, 58934643243612778, 32, 9, 46, 23, false, 147456, 171382426877952, 81, 94143178827, 81⟩

theorem c14_4264609 : BridgeCert r14_4264609 := by
  constructor <;> decide +kernel

/-- s = 14, t = 4655623 mod 3^14, row 303, factor 81. -/
def r14_4655623 : BridgeRow :=
  ⟨14, 22, 536981, 23, 2269727, 18462514, 135813542231035, 37634574611642986, 31, 9, 45, 23, false, 147456, 171382426877952, 81, 94143178827, 81⟩

theorem c14_4655623 : BridgeCert r14_4655623 := by
  constructor <;> decide +kernel

/-- s = 15, t = 255622 mod 3^15, row 303, factor 81. -/
def r15_255622 : BridgeRow :=
  ⟨15, 24, 68844863, 23, 11329112, 109301746, 1072057488761467, 222804148721023594, 33, 9, 47, 23, false, 147456, 514147280633856, 81, 282429536481, 81⟩

theorem c15_255622 : BridgeCert r15_255622 := by
  constructor <;> decide +kernel

/-- s = 15, t = 444128 mod 3^15, row 314, factor 243. -/
def r15_444128 : BridgeRow :=
  ⟨15, 23, 116428069, 23, 22658224, 100493329, 492831221218642, 204848791893834346, 32, 9, 46, 23, false, 147456, 514147280633856, 81, 282429536481, 243⟩

theorem c15_444128 : BridgeCert r15_444128 := by
  constructor <;> decide +kernel

/-- s = 15, t = 544630 mod 3^15, row 314, factor 243. -/
def r15_544630 : BridgeRow :=
  ⟨15, 23, 117331237, 23, 22658224, 87417166, 428704164783442, 178193926144916074, 32, 9, 46, 23, false, 147456, 514147280633856, 81, 282429536481, 243⟩

theorem c15_544630 : BridgeCert r15_544630 := by
  constructor <;> decide +kernel

/-- s = 15, t = 550867 mod 3^15, row 303, factor 81. -/
def r15_550867 : BridgeRow :=
  ⟨15, 23, 108027010, 23, 22658224, 11516602, 56478784058875, 23475807099812458, 32, 9, 46, 23, false, 147456, 514147280633856, 81, 282429536481, 81⟩

theorem c15_550867 : BridgeCert r15_550867 := by
  constructor <;> decide +kernel

/-- s = 15, t = 1268137 mod 3^15, row 314, factor 243. -/
def r15_1268137 : BridgeRow :=
  ⟨15, 23, 3095938, 23, 22658224, 36713164, 180045716755186, 74837278920276586, 32, 9, 46, 23, false, 147456, 514147280633856, 81, 282429536481, 243⟩

theorem c15_1268137 : BridgeCert r15_1268137 := by
  constructor <;> decide +kernel

/-- s = 15, t = 1294663 mod 3^15, row 303, factor 81. -/
def r15_1294663 : BridgeRow :=
  ⟨15, 24, 40388591, 23, 11329112, 28222852, 276816436590187, 57530357423012458, 33, 9, 47, 23, false, 147456, 514147280633856, 81, 282429536481, 81⟩

theorem c15_1294663 : BridgeCert r15_1294663 := by
  constructor <;> decide +kernel

/-- s = 15, t = 1877062 mod 3^15, row 303, factor 81. -/
def r15_1877062 : BridgeRow :=
  ⟨15, 24, 36227135, 23, 11329112, 13842679, 135772283879803, 28217356295600746, 33, 9, 47, 23, false, 147456, 514147280633856, 81, 282429536481, 81⟩

theorem c15_1877062 : BridgeCert r15_1877062 := by
  constructor <;> decide +kernel

/-- s = 15, t = 2107945 mod 3^15, row 303, factor 81. -/
def r15_2107945 : BridgeRow :=
  ⟨15, 24, 15816863, 23, 11329112, 125581909, 1231737194723419, 255990149777717866, 47, 23, 33, 9, true, 9, 282429536481, 1327104, 514147280633856, 81⟩

theorem c15_2107945 : BridgeCert r15_2107945 := by
  constructor <;> decide +kernel

/-- s = 15, t = 2464492 mod 3^15, row 303, factor 81. -/
def r15_2464492 : BridgeRow :=
  ⟨15, 24, 70104575, 23, 11329112, 119084197, 1168006091933755, 242745007373548138, 33, 9, 47, 23, false, 147456, 514147280633856, 81, 282429536481, 81⟩

theorem c15_2464492 : BridgeCert r15_2464492 := by
  constructor <;> decide +kernel

/-- s = 15, t = 2762653 mod 3^15, row 303, factor 81. -/
def r15_2762653 : BridgeRow :=
  ⟨15, 23, 110021554, 23, 22658224, 107064445, 525056754547819, 218243563341740650, 32, 9, 46, 23, false, 147456, 514147280633856, 81, 282429536481, 81⟩

theorem c15_2762653 : BridgeCert r15_2762653 := by
  constructor <;> decide +kernel

/-- s = 15, t = 4638370 mod 3^15, row 303, factor 81. -/
def r15_4638370 : BridgeRow :=
  ⟨15, 24, 38611775, 23, 11329112, 3663085, 35928407824507, 7466948744968810, 33, 9, 47, 23, false, 147456, 514147280633856, 81, 282429536481, 81⟩

theorem c15_4638370 : BridgeCert r15_4638370 := by
  constructor <;> decide +kernel

/-- s = 15, t = 7135681 mod 3^15, row 303, factor 81. -/
def r15_7135681 : BridgeRow :=
  ⟨15, 24, 42005999, 23, 11329112, 126876478, 1244434634992747, 258629040322116202, 33, 9, 47, 23, false, 147456, 514147280633856, 81, 282429536481, 81⟩

theorem c15_7135681 : BridgeCert r15_7135681 := by
  constructor <;> decide +kernel

/-- s = 15, t = 7171645 mod 3^15, row 303, factor 81. -/
def r15_7171645 : BridgeRow :=
  ⟨15, 23, 107187202, 23, 22658224, 127613497, 625831746209659, 260131403247647338, 32, 9, 46, 23, false, 147456, 514147280633856, 81, 282429536481, 81⟩

theorem c15_7171645 : BridgeCert r15_7171645 := by
  constructor <;> decide +kernel

/-- s = 15, t = 7221151 mod 3^15, row 303, factor 81. -/
def r15_7221151 : BridgeRow :=
  ⟨15, 24, 14557151, 23, 11329112, 115799458, 1135788591551131, 236049291125193322, 47, 23, 33, 9, true, 9, 282429536481, 1327104, 514147280633856, 81⟩

theorem c15_7221151 : BridgeCert r15_7221151 := by
  constructor <;> decide +kernel

/-- s = 15, t = 7624111 mod 3^15, row 303, factor 81. -/
def r15_7624111 : BridgeRow :=
  ⟨15, 24, 40011455, 23, 11329112, 14532475, 142537966904827, 29623458358884970, 33, 9, 47, 23, false, 147456, 514147280633856, 81, 282429536481, 81⟩

theorem c15_7624111 : BridgeCert r15_7624111 := by
  constructor <;> decide +kernel

/-- s = 15, t = 8282128 mod 3^15, row 303, factor 81. -/
def r15_8282128 : BridgeRow :=
  ⟨15, 24, 37554239, 23, 11329112, 38497378, 377591428252027, 78474277375965802, 33, 9, 47, 23, false, 147456, 514147280633856, 81, 282429536481, 81⟩

theorem c15_8282128 : BridgeCert r15_8282128 := by
  constructor <;> decide +kernel

/-- s = 15, t = 8749484 mod 3^15, row 314, factor 243. -/
def r15_8749484 : BridgeRow :=
  ⟨15, 23, 115377445, 23, 22658224, 7648321, 37508274591058, 15590580314700394, 32, 9, 46, 23, false, 147456, 514147280633856, 81, 282429536481, 243⟩

theorem c15_8749484 : BridgeCert r15_8749484 := by
  constructor <;> decide +kernel

/-- s = 15, t = 9340177 mod 3^15, row 303, factor 81. -/
def r15_9340177 : BridgeRow :=
  ⟨15, 24, 39171647, 23, 11329112, 8010841, 78572231456635, 16329552590535274, 33, 9, 47, 23, false, 147456, 514147280633856, 81, 282429536481, 81⟩

theorem c15_9340177 : BridgeCert r15_9340177 := by
  constructor <;> decide +kernel

/-- s = 15, t = 9794714 mod 3^15, row 314, factor 243. -/
def r15_9794714 : BridgeRow :=
  ⟨15, 23, 115930405, 23, 22658224, 49717264, 243819367679314, 101345249162426986, 32, 9, 46, 23, false, 147456, 514147280633856, 81, 282429536481, 243⟩

theorem c15_9794714 : BridgeCert r15_9794714 := by
  constructor <;> decide +kernel

/-- s = 15, t = 10543486 mod 3^15, row 314, factor 243. -/
def r15_10543486 : BridgeRow :=
  ⟨15, 23, 127673317, 23, 22658224, 32808991, 160899188656402, 66878888743008874, 32, 9, 46, 23, false, 147456, 514147280633856, 81, 282429536481, 243⟩

theorem c15_10543486 : BridgeCert r15_10543486 := by
  constructor <;> decide +kernel

/-- s = 15, t = 10832827 mod 3^15, row 303, factor 81. -/
def r15_10832827 : BridgeRow :=
  ⟨15, 24, 39061487, 23, 11329112, 3568153, 34997292217963, 7273436342647402, 33, 9, 47, 23, false, 147456, 514147280633856, 81, 282429536481, 81⟩

theorem c15_10832827 : BridgeCert r15_10832827 := by
  constructor <;> decide +kernel

/-- s = 15, t = 10909372 mod 3^15, row 314, factor 243. -/
def r15_10909372 : BridgeRow :=
  ⟨15, 23, 3538306, 23, 22658224, 96196351, 471758330745586, 196089695535364714, 32, 9, 46, 23, false, 147456, 514147280633856, 81, 282429536481, 243⟩

theorem c15_10909372 : BridgeCert r15_10909372 := by
  constructor <;> decide +kernel

/-- s = 15, t = 11079886 mod 3^15, row 314, factor 243. -/
def r15_11079886 : BridgeRow :=
  ⟨15, 23, 115008805, 23, 22658224, 65695801, 322180010931538, 133916406205905514, 32, 9, 46, 23, false, 147456, 514147280633856, 81, 282429536481, 243⟩

theorem c15_11079886 : BridgeCert r15_11079886 := by
  constructor <;> decide +kernel

/-- s = 15, t = 11291440 mod 3^15, row 314, factor 243. -/
def r15_11291440 : BridgeRow :=
  ⟨15, 23, 4201858, 23, 22658224, 120851050, 592667902931698, 246346616615729770, 32, 9, 46, 23, false, 147456, 514147280633856, 81, 282429536481, 243⟩

theorem c15_11291440 : BridgeCert r15_11291440 := by
  constructor <;> decide +kernel

/-- s = 15, t = 12400033 mod 3^15, row 303, factor 81. -/
def r15_12400033 : BridgeRow :=
  ⟨15, 24, 71679215, 23, 11329112, 99027220, 971282497099627, 201860228768070250, 33, 9, 47, 23, false, 147456, 514147280633856, 81, 282429536481, 81⟩

theorem c15_12400033 : BridgeCert r15_12400033 := by
  constructor <;> decide +kernel

/-- s = 15, t = 13105148 mod 3^15, row 314, factor 243. -/
def r15_13105148 : BridgeRow :=
  ⟨15, 23, 115598629, 23, 22658224, 101959996, 500023930385746, 207838492464511594, 32, 9, 46, 23, false, 147456, 514147280633856, 81, 282429536481, 243⟩

theorem c15_13105148 : BridgeCert r15_13105148 := by
  constructor <;> decide +kernel

def table15 : List BridgeRow :=
  [r14_339601,
   r14_354037,
   r14_721669,
   r14_1136740,
   r14_1211855,
   r14_1858627,
   r14_2178818,
   r14_2185948,
   r14_2585506,
   r14_2742727,
   r14_3560113,
   r14_3569800,
   r14_3597574,
   r14_4264609,
   r14_4655623,
   r15_255622,
   r15_444128,
   r15_544630,
   r15_550867,
   r15_1268137,
   r15_1294663,
   r15_1877062,
   r15_2107945,
   r15_2464492,
   r15_2762653,
   r15_4638370,
   r15_7135681,
   r15_7171645,
   r15_7221151,
   r15_7624111,
   r15_8282128,
   r15_8749484,
   r15_9340177,
   r15_9794714,
   r15_10543486,
   r15_10832827,
   r15_10909372,
   r15_11079886,
   r15_11291440,
   r15_12400033,
   r15_13105148]

theorem table15_certs : ∀ row ∈ table15, BridgeCert row := by
  intro row h
  simp only [table15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [c14_339601, c14_354037, c14_721669, c14_1136740, c14_1211855, c14_1858627, c14_2178818, c14_2185948, c14_2585506, c14_2742727, c14_3560113, c14_3569800, c14_3597574, c14_4264609, c14_4655623, c15_255622, c15_444128, c15_544630, c15_550867, c15_1268137, c15_1294663, c15_1877062, c15_2107945, c15_2464492, c15_2762653, c15_4638370, c15_7135681, c15_7171645, c15_7221151, c15_7624111, c15_8282128, c15_8749484, c15_9340177, c15_9794714, c15_10543486, c15_10832827, c15_10909372, c15_11079886, c15_11291440, c15_12400033, c15_13105148]

/-! ## The guarded menu without the paid second callbacks -/

def frontier :=
  TernaryDonorGuard.combined (filter table15 W (MixedSecondElevenAnchors.filter W SingleBottomPrice.frontier)) (fun _ => false)

theorem combined_criterion {F : Menu} (current : Refines ScaledResidualRecursion.frontier F)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (previous : ℕ → Bool)
    (old : ∀ b, Bottom b → TriplingAgreementBelowWith W P b → previous b = true → Q P b) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
      (∀ b, Bottom b → TriplingAgreementBelowWith W P b →
        ∀ n ∈ TernaryDonorGuard.combined (filter table15 W F) previous b, Q P n) :=
  TernaryDonorGuard.combined_criterion
    (IndependentParentFrontier.trans current (refines table15_certs F)) inv previous old

theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
      (∀ b, Bottom b → TriplingAgreementBelowWith W P b → ∀ n ∈ frontier b, Q P n) :=
  combined_criterion (IndependentParentFrontier.trans IndependentTypedFrontier.receipts
    (MixedSecondElevenAnchors.refines SingleBottomPrice.frontier)) inv (fun _ => false) (by simp)

/-- Every survivor of the new menu survived the previous menu. -/
theorem subset_previous (b : ℕ) : frontier b ⊆ MixedSecondElevenAnchors.frontier b := by
  intro n mem
  by_cases root : TernaryDonorGuard.root b = true
  · simp [frontier, TernaryDonorGuard.combined, BoundedRepresentativePurchase.guarded, root] at mem
  have both : n ∈ filter table15 W (MixedSecondElevenAnchors.filter W SingleBottomPrice.frontier) b ∧
      n < 196609 * ReverseTypedFrontier.size b := by
    simpa [frontier, TernaryDonorGuard.combined, BoundedRepresentativePurchase.guarded,
      BoundedRepresentativePurchase.cut, root] using mem
  obtain ⟨inBase, _⟩ := mem_filter.mp both.1
  simpa [MixedSecondElevenAnchors.frontier, TernaryDonorGuard.combined,
    BoundedRepresentativePurchase.guarded, BoundedRepresentativePurchase.cut, root] using
    (show n ∈ MixedSecondElevenAnchors.filter W SingleBottomPrice.frontier b ∧
      n < 196609 * ReverseTypedFrontier.size b from ⟨inBase, both.2⟩)

/-- The second callback `d t` is removed from the menu at every paid bridge index. -/
theorem removed {b n : ℕ} (buy : Buy table15 W b n) : n ∉ frontier b := by
  intro mem
  by_cases root : TernaryDonorGuard.root b = true
  · simp [frontier, TernaryDonorGuard.combined, BoundedRepresentativePurchase.guarded, root] at mem
  have both : n ∈ filter table15 W (MixedSecondElevenAnchors.filter W SingleBottomPrice.frontier) b ∧
      n < 196609 * ReverseTypedFrontier.size b := by
    simpa [frontier, TernaryDonorGuard.combined, BoundedRepresentativePurchase.guarded,
      BoundedRepresentativePurchase.cut, root] using mem
  exact (mem_filter.mp both.1).2 buy

/-- At the original rank, every bridge index buys `Q (d t)` from the parent wallet alone. -/
theorem atOriginalRank {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {t : ℕ}
    (hp : AnyRow table15 t) (below : TriplingAgreementBelowWith W P (B t)) :
    P (d t) ↔ P (9 * d t - 1) :=
  anyOfBudget table15_certs (fun _ => le_rfl) inv hp le_rfl below

#print axioms BridgeCert.ofBudget
#print axioms rowPrice
#print axioms anyOfBudget
#print axioms refines
#print axioms table15_certs
#print axioms combined_criterion
#print axioms criterion
#print axioms subset_previous
#print axioms removed
#print axioms atOriginalRank

end CollatzConjecture.MixedSecondBottomBridges
