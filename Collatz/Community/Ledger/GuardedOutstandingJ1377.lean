set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1377.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1377, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1377 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1377.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1377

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










/-- Cell 0 at j = 1377: u = 0 + 1377*2 = 2754, B = 1586386, arrivals 116/89. -/
theorem cell0_arrivals :
    iter 116 1586386 = 1 ∧ iter 89 14277473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1586386 ↔ P 14277473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1586386 ≠ iter k 14277473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1377: u = 1 + 1377*4 = 5509, B = 3173266, arrivals 52/193. -/
theorem cell1_arrivals :
    iter 52 3173266 = 1 ∧ iter 193 28559393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3173266 ↔ P 28559393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3173266 ≠ iter k 28559393 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1377: u = 7 + 1377*8 = 11023, B = 6349330, arrivals 99/102. -/
theorem cell2_arrivals :
    iter 99 6349330 = 1 ∧ iter 102 57143969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6349330 ↔ P 57143969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6349330 ≠ iter k 57143969 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1377: u = 11 + 1377*16 = 22043, B = 12696850, arrivals 138/203. -/
theorem cell3_arrivals :
    iter 138 12696850 = 1 ∧ iter 203 114271649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12696850 ↔ P 114271649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12696850 ≠ iter k 114271649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1377: u = 19 + 1377*32 = 44083, B = 25391890, arrivals 131/131. -/
theorem cell4_arrivals :
    iter 131 25391890 = 1 ∧ iter 131 228527009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25391890 ↔ P 228527009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 804323. -/
theorem cell4_meet : iter 24 25391890 = iter 24 228527009 := by
  decide +kernel
/-- Cell 5 at j = 1377: u = 3 + 1377*64 = 88131, B = 50763538, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 50763538 = 1 ∧ iter 140 456871841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50763538 ↔ P 456871841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 3216008. -/
theorem cell5_meet : iter 23 50763538 = iter 23 456871841 := by
  decide +kernel
/-- Cell 6 at j = 1377: u = 99 + 1377*128 = 176355, B = 101580562, arrivals 76/122. -/
theorem cell6_arrivals :
    iter 76 101580562 = 1 ∧ iter 122 914225057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101580562 ↔ P 914225057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 121, value 2. -/
theorem cell6_meet : iter 121 101580562 = iter 121 914225057 := by
  decide +kernel
/-- Cell 7 at j = 1377: u = 35 + 1377*256 = 352547, B = 203067154, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 203067154 = 1 ∧ iter 96 1827604385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203067154 ↔ P 1827604385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 30494468. -/
theorem cell7_meet : iter 17 203067154 = iter 17 1827604385 := by
  decide +kernel
/-- Cell 8 at j = 1377: u = 419 + 1377*512 = 705443, B = 406335250, arrivals 181/108. -/
theorem cell8_arrivals :
    iter 181 406335250 = 1 ∧ iter 108 3657017249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406335250 ↔ P 3657017249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 406335250 ≠ iter k 3657017249 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1377: u = 675 + 1377*1024 = 1410723, B = 812576530, arrivals 125/125. -/
theorem cell9_arrivals :
    iter 125 812576530 = 1 ∧ iter 125 7313188769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 812576530 ↔ P 7313188769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 51478922. -/
theorem cell9_meet : iter 23 812576530 = iter 23 7313188769 := by
  decide +kernel
/-- Cell 10 at j = 1377: u = 163 + 1377*2048 = 2820259, B = 1624469266, arrivals 64/99. -/
theorem cell10_arrivals :
    iter 64 1624469266 = 1 ∧ iter 99 14620223393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1624469266 ↔ P 14620223393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1624469266 ≠ iter k 14620223393 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1377: u = 1187 + 1377*4096 = 5641379, B = 3249434386, arrivals 146/184. -/
theorem cell11_arrivals :
    iter 146 3249434386 = 1 ∧ iter 184 29244909473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3249434386 ↔ P 29244909473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 183, value 2. -/
theorem cell11_meet : iter 183 3249434386 = iter 183 29244909473 := by
  decide +kernel
/-- Cell 12 at j = 1377: u = 7331 + 1377*8192 = 11287715, B = 6501723922, arrivals 109/242. -/
theorem cell12_arrivals :
    iter 109 6501723922 = 1 ∧ iter 242 58515515297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6501723922 ↔ P 58515515297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6501723922 ≠ iter k 58515515297 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1377: u = 3235 + 1377*16384 = 22564003, B = 12996865810, arrivals 113/113. -/
theorem cell13_arrivals :
    iter 113 12996865810 = 1 ∧ iter 113 116971792289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12996865810 ↔ P 116971792289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 26081885. -/
theorem cell13_meet : iter 47 12996865810 = iter 47 116971792289 := by
  decide +kernel
/-- Cell 14 at j = 1377: u = 11427 + 1377*32768 = 45132963, B = 25996586770, arrivals 149/168. -/
theorem cell14_arrivals :
    iter 149 25996586770 = 1 ∧ iter 168 233969280929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25996586770 ↔ P 233969280929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 25996586770 ≠ iter k 233969280929 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1377: u = 27811 + 1377*131072 = 180513955, B = 103976038162, arrivals 208/116. -/
theorem cell16_arrivals :
    iter 208 103976038162 = 1 ∧ iter 116 935784343457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103976038162 ↔ P 935784343457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 207, value 2. -/
theorem cell16_meet : iter 207 103976038162 = iter 207 935784343457 := by
  decide +kernel
/-- Cell 17 at j = 1377: u = 224419 + 1377*262144 = 361196707, B = 208049303314, arrivals 117/190. -/
theorem cell17_arrivals :
    iter 117 208049303314 = 1 ∧ iter 190 1872443729825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208049303314 ↔ P 1872443729825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 208049303314 ≠ iter k 1872443729825 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1377: u = 93347 + 1377*524288 = 722037923, B = 415893843730, arrivals 199/321. -/
theorem cell18_arrivals :
    iter 199 415893843730 = 1 ∧ iter 321 3743044593569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415893843730 ↔ P 3743044593569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 320, value 2. -/
theorem cell18_meet : iter 320 415893843730 = iter 320 3743044593569 := by
  decide +kernel
/-- Cell 28 at j = 1377: u = 409824419 + 1377*452984832 = 624169938083, B = 359521884335890, arrivals 253/253. -/
theorem cell28_arrivals :
    iter 253 359521884335890 = 1 ∧ iter 253 3235696959023009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359521884335890 ↔ P 3235696959023009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 69, value 3385766756. -/
theorem cell28_meet : iter 69 359521884335890 = iter 69 3235696959023009 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1377: [0, 1, 2, 3, 8, 10, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1586386 ≠ iter k 14277473 ∧
    iter k 3173266 ≠ iter k 28559393 ∧
    iter k 6349330 ≠ iter k 57143969 ∧
    iter k 12696850 ≠ iter k 114271649 ∧
    iter k 406335250 ≠ iter k 3657017249 ∧
    iter k 1624469266 ≠ iter k 14620223393 ∧
    iter k 6501723922 ≠ iter k 58515515297 ∧
    iter k 25996586770 ≠ iter k 233969280929 ∧
    iter k 208049303314 ≠ iter k 1872443729825 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1377
