set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 288.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 288, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 288 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 288.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ288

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










/-- Cell 0 at j = 288: u = 0 + 288*2 = 576, B = 331858, arrivals 82/185. -/
theorem cell0_arrivals :
    iter 82 331858 = 1 ∧ iter 185 2986721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331858 ↔ P 2986721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 331858 ≠ iter k 2986721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 288: u = 1 + 288*4 = 1153, B = 664210, arrivals 64/94. -/
theorem cell1_arrivals :
    iter 64 664210 = 1 ∧ iter 94 5977889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664210 ↔ P 5977889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 93, value 2. -/
theorem cell1_meet : iter 93 664210 = iter 93 5977889 := by
  decide +kernel
/-- Cell 2 at j = 288: u = 7 + 288*8 = 2311, B = 1331218, arrivals 79/84. -/
theorem cell2_arrivals :
    iter 79 1331218 = 1 ∧ iter 84 11980961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1331218 ↔ P 11980961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1331218 ≠ iter k 11980961 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 288: u = 11 + 288*16 = 4619, B = 2660626, arrivals 80/96. -/
theorem cell3_arrivals :
    iter 80 2660626 = 1 ∧ iter 96 23945633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2660626 ↔ P 23945633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 95, value 2. -/
theorem cell3_meet : iter 95 2660626 = iter 95 23945633 := by
  decide +kernel
/-- Cell 4 at j = 288: u = 19 + 288*32 = 9235, B = 5319442, arrivals 143/81. -/
theorem cell4_arrivals :
    iter 143 5319442 = 1 ∧ iter 81 47874977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5319442 ↔ P 47874977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 5319442 = iter 142 47874977 := by
  decide +kernel
/-- Cell 5 at j = 288: u = 3 + 288*64 = 18435, B = 10618642, arrivals 114/68. -/
theorem cell5_arrivals :
    iter 114 10618642 = 1 ∧ iter 68 95567777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10618642 ↔ P 95567777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 113, value 2. -/
theorem cell5_meet : iter 113 10618642 = iter 113 95567777 := by
  decide +kernel
/-- Cell 6 at j = 288: u = 99 + 288*128 = 36963, B = 21290770, arrivals 99/99. -/
theorem cell6_arrivals :
    iter 99 21290770 = 1 ∧ iter 99 191616929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21290770 ↔ P 191616929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 505811. -/
theorem cell6_meet : iter 26 21290770 = iter 26 191616929 := by
  decide +kernel
/-- Cell 7 at j = 288: u = 35 + 288*256 = 73763, B = 42487570, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 42487570 = 1 ∧ iter 108 382388129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42487570 ↔ P 382388129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4253555. -/
theorem cell7_meet : iter 16 42487570 = iter 16 382388129 := by
  decide +kernel
/-- Cell 8 at j = 288: u = 419 + 288*512 = 147875, B = 85176082, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 85176082 = 1 ∧ iter 155 766584737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85176082 ↔ P 766584737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 6395420. -/
theorem cell8_meet : iter 18 85176082 = iter 18 766584737 := by
  decide +kernel
/-- Cell 9 at j = 288: u = 675 + 288*1024 = 295587, B = 170258194, arrivals 64/186. -/
theorem cell9_arrivals :
    iter 64 170258194 = 1 ∧ iter 186 1532323745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170258194 ↔ P 1532323745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 185, value 2. -/
theorem cell9_meet : iter 185 170258194 = iter 185 1532323745 := by
  decide +kernel
/-- Cell 10 at j = 288: u = 163 + 288*2048 = 589987, B = 339832594, arrivals 57/241. -/
theorem cell10_arrivals :
    iter 57 339832594 = 1 ∧ iter 241 3058493345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339832594 ↔ P 3058493345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 240, value 2. -/
theorem cell10_meet : iter 240 339832594 = iter 240 3058493345 := by
  decide +kernel
/-- Cell 11 at j = 288: u = 1187 + 288*4096 = 1180835, B = 680161042, arrivals 177/177. -/
theorem cell11_arrivals :
    iter 177 680161042 = 1 ∧ iter 177 6121449377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680161042 ↔ P 6121449377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 81, value 3422. -/
theorem cell11_meet : iter 81 680161042 = iter 81 6121449377 := by
  decide +kernel
/-- Cell 12 at j = 288: u = 7331 + 288*8192 = 2366627, B = 1363177234, arrivals 75/189. -/
theorem cell12_arrivals :
    iter 75 1363177234 = 1 ∧ iter 189 12268595105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1363177234 ↔ P 12268595105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 1363177234 = iter 188 12268595105 := by
  decide +kernel
/-- Cell 13 at j = 288: u = 3235 + 288*16384 = 4721827, B = 2719772434, arrivals 95/263. -/
theorem cell13_arrivals :
    iter 95 2719772434 = 1 ∧ iter 263 24477951905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2719772434 ↔ P 24477951905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 262, value 2. -/
theorem cell13_meet : iter 262 2719772434 = iter 262 24477951905 := by
  decide +kernel
/-- Cell 14 at j = 288: u = 11427 + 288*32768 = 9448611, B = 5442400018, arrivals 153/180. -/
theorem cell14_arrivals :
    iter 153 5442400018 = 1 ∧ iter 180 48981600161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5442400018 ↔ P 48981600161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5442400018 ≠ iter k 48981600161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 288: u = 27811 + 288*131072 = 37776547, B = 21759291154, arrivals 247/125. -/
theorem cell16_arrivals :
    iter 247 21759291154 = 1 ∧ iter 125 195833620385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21759291154 ↔ P 195833620385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 246, value 2. -/
theorem cell16_meet : iter 246 21759291154 = iter 246 195833620385 := by
  decide +kernel
/-- Cell 17 at j = 288: u = 224419 + 288*262144 = 75721891, B = 43615809298, arrivals 94/267. -/
theorem cell17_arrivals :
    iter 94 43615809298 = 1 ∧ iter 267 392542283681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43615809298 ↔ P 392542283681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 43615809298 ≠ iter k 392542283681 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 288: u = 93347 + 288*524288 = 151088291, B = 87026855698, arrivals 241/203. -/
theorem cell18_arrivals :
    iter 241 87026855698 = 1 ∧ iter 203 783241701281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87026855698 ↔ P 783241701281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 240, value 2. -/
theorem cell18_meet : iter 240 87026855698 = iter 240 783241701281 := by
  decide +kernel
/-- Cell 28 at j = 288: u = 409824419 + 288*452984832 = 130869456035, B = 75380806676242, arrivals 338/181. -/
theorem cell28_arrivals :
    iter 338 75380806676242 = 1 ∧ iter 181 678427260086177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75380806676242 ↔ P 678427260086177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 75380806676242 ≠ iter k 678427260086177 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 288: [0, 2, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 331858 ≠ iter k 2986721 ∧
    iter k 1331218 ≠ iter k 11980961 ∧
    iter k 5442400018 ≠ iter k 48981600161 ∧
    iter k 43615809298 ≠ iter k 392542283681 ∧
    iter k 75380806676242 ≠ iter k 678427260086177 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ288
