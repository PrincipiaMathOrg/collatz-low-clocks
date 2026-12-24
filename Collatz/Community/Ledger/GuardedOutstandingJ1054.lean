set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1054.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1054, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1054 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1054.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1054

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 1054: u = 0 + 1054*2 = 2108, B = 1214290, arrivals 125/106. -/
theorem cell0_arrivals :
    iter 125 1214290 = 1 ∧ iter 106 10928609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1214290 ↔ P 10928609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1214290 ≠ iter k 10928609 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1054: u = 1 + 1054*4 = 4217, B = 2429074, arrivals 153/153. -/
theorem cell1_arrivals :
    iter 153 2429074 = 1 ∧ iter 153 21861665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2429074 ↔ P 21861665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 102593. -/
theorem cell1_meet : iter 22 2429074 = iter 22 21861665 := by
  decide +kernel
/-- Cell 2 at j = 1054: u = 7 + 1054*8 = 8439, B = 4860946, arrivals 89/127. -/
theorem cell2_arrivals :
    iter 89 4860946 = 1 ∧ iter 127 43748513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4860946 ↔ P 43748513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 4860946 = iter 126 43748513 := by
  decide +kernel
/-- Cell 3 at j = 1054: u = 11 + 1054*16 = 16875, B = 9720082, arrivals 79/79. -/
theorem cell3_arrivals :
    iter 79 9720082 = 1 ∧ iter 79 87480737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9720082 ↔ P 87480737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 3854. -/
theorem cell3_meet : iter 43 9720082 = iter 43 87480737 := by
  decide +kernel
/-- Cell 4 at j = 1054: u = 19 + 1054*32 = 33747, B = 19438354, arrivals 175/156. -/
theorem cell4_arrivals :
    iter 175 19438354 = 1 ∧ iter 156 174945185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19438354 ↔ P 174945185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19438354 ≠ iter k 174945185 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1054: u = 3 + 1054*64 = 67459, B = 38856466, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 38856466 = 1 ∧ iter 119 349708193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38856466 ↔ P 349708193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 50, value 87725. -/
theorem cell5_meet : iter 50 38856466 = iter 50 349708193 := by
  decide +kernel
/-- Cell 6 at j = 1054: u = 99 + 1054*128 = 135011, B = 77766418, arrivals 223/223. -/
theorem cell6_arrivals :
    iter 223 77766418 = 1 ∧ iter 223 699897761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77766418 ↔ P 699897761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 5542553. -/
theorem cell6_meet : iter 26 77766418 = iter 26 699897761 := by
  decide +kernel
/-- Cell 7 at j = 1054: u = 35 + 1054*256 = 269859, B = 155438866, arrivals 140/113. -/
theorem cell7_arrivals :
    iter 140 155438866 = 1 ∧ iter 113 1398949793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155438866 ↔ P 1398949793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 155438866 ≠ iter k 1398949793 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1054: u = 419 + 1054*512 = 540067, B = 311078674, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 311078674 = 1 ∧ iter 95 2799708065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311078674 ↔ P 2799708065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 35035868. -/
theorem cell8_meet : iter 19 311078674 = iter 19 2799708065 := by
  decide +kernel
/-- Cell 9 at j = 1054: u = 675 + 1054*1024 = 1079971, B = 622063378, arrivals 85/172. -/
theorem cell9_arrivals :
    iter 85 622063378 = 1 ∧ iter 172 5598570401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622063378 ↔ P 5598570401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 622063378 ≠ iter k 5598570401 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1054: u = 163 + 1054*2048 = 2158755, B = 1243442962, arrivals 143/135. -/
theorem cell10_arrivals :
    iter 143 1243442962 = 1 ∧ iter 135 11190986657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1243442962 ↔ P 11190986657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 1243442962 = iter 142 11190986657 := by
  decide +kernel
/-- Cell 11 at j = 1054: u = 1187 + 1054*4096 = 4318371, B = 2487381778, arrivals 228/228. -/
theorem cell11_arrivals :
    iter 228 2487381778 = 1 ∧ iter 228 22386436001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2487381778 ↔ P 22386436001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 99720092. -/
theorem cell11_meet : iter 30 2487381778 = iter 30 22386436001 := by
  decide +kernel
/-- Cell 12 at j = 1054: u = 7331 + 1054*8192 = 8641699, B = 4977618706, arrivals 99/99. -/
theorem cell12_arrivals :
    iter 99 4977618706 = 1 ∧ iter 99 44798568353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4977618706 ↔ P 44798568353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 61, value 16463. -/
theorem cell12_meet : iter 61 4977618706 = iter 61 44798568353 := by
  decide +kernel
/-- Cell 13 at j = 1054: u = 3235 + 1054*16384 = 17271971, B = 9948655378, arrivals 157/184. -/
theorem cell13_arrivals :
    iter 157 9948655378 = 1 ∧ iter 184 89537898401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9948655378 ↔ P 89537898401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9948655378 ≠ iter k 89537898401 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1054: u = 11427 + 1054*32768 = 34548899, B = 19900165906, arrivals 93/185. -/
theorem cell14_arrivals :
    iter 93 19900165906 = 1 ∧ iter 185 179101493153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19900165906 ↔ P 179101493153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 19900165906 = iter 184 179101493153 := by
  decide +kernel
/-- Cell 16 at j = 1054: u = 27811 + 1054*131072 = 138177699, B = 79590354706, arrivals 233/206. -/
theorem cell16_arrivals :
    iter 233 79590354706 = 1 ∧ iter 206 716313192353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79590354706 ↔ P 716313192353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 79590354706 ≠ iter k 716313192353 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1054: u = 224419 + 1054*262144 = 276524195, B = 159277936402, arrivals 150/145. -/
theorem cell17_arrivals :
    iter 150 159277936402 = 1 ∧ iter 145 1433501427617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159277936402 ↔ P 1433501427617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 159277936402 ≠ iter k 1433501427617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1054: u = 93347 + 1054*524288 = 552692899, B = 318351109906, arrivals 143/151. -/
theorem cell18_arrivals :
    iter 143 318351109906 = 1 ∧ iter 151 2865159989153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318351109906 ↔ P 2865159989153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 150, value 2. -/
theorem cell18_meet : iter 150 318351109906 = iter 150 2865159989153 := by
  decide +kernel
/-- Cell 28 at j = 1054: u = 409824419 + 1054*452984832 = 477855837347, B = 275244962311954, arrivals 110/332. -/
theorem cell28_arrivals :
    iter 110 275244962311954 = 1 ∧ iter 332 2477204660807585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275244962311954 ↔ P 2477204660807585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 331, value 2. -/
theorem cell28_meet : iter 331 275244962311954 = iter 331 2477204660807585 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1054: [0, 4, 7, 9, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1214290 ≠ iter k 10928609 ∧
    iter k 19438354 ≠ iter k 174945185 ∧
    iter k 155438866 ≠ iter k 1398949793 ∧
    iter k 622063378 ≠ iter k 5598570401 ∧
    iter k 9948655378 ≠ iter k 89537898401 ∧
    iter k 79590354706 ≠ iter k 716313192353 ∧
    iter k 159277936402 ≠ iter k 1433501427617 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1054
