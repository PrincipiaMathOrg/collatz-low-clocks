set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2394.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2394, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2394 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2394.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2394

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










/-- Cell 0 at j = 2394: u = 0 + 2394*2 = 4788, B = 2757970, arrivals 112/139. -/
theorem cell0_arrivals :
    iter 112 2757970 = 1 ∧ iter 139 24821729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2757970 ↔ P 24821729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2757970 ≠ iter k 24821729 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2394: u = 1 + 2394*4 = 9577, B = 5516434, arrivals 151/132. -/
theorem cell1_arrivals :
    iter 151 5516434 = 1 ∧ iter 132 49647905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5516434 ↔ P 49647905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5516434 ≠ iter k 49647905 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2394: u = 7 + 2394*8 = 19159, B = 11035666, arrivals 68/133. -/
theorem cell2_arrivals :
    iter 68 11035666 = 1 ∧ iter 133 99320993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11035666 ↔ P 99320993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11035666 ≠ iter k 99320993 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2394: u = 11 + 2394*16 = 38315, B = 22069522, arrivals 134/96. -/
theorem cell3_arrivals :
    iter 134 22069522 = 1 ∧ iter 96 198625697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22069522 ↔ P 198625697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 2. -/
theorem cell3_meet : iter 133 22069522 = iter 133 198625697 := by
  decide +kernel
/-- Cell 4 at j = 2394: u = 19 + 2394*32 = 76627, B = 44137234, arrivals 97/97. -/
theorem cell4_arrivals :
    iter 97 44137234 = 1 ∧ iter 97 397235105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44137234 ↔ P 397235105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 209. -/
theorem cell4_meet : iter 70 44137234 = iter 70 397235105 := by
  decide +kernel
/-- Cell 5 at j = 2394: u = 3 + 2394*64 = 153219, B = 88254226, arrivals 136/174. -/
theorem cell5_arrivals :
    iter 136 88254226 = 1 ∧ iter 174 794288033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88254226 ↔ P 794288033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 173, value 2. -/
theorem cell5_meet : iter 173 88254226 = iter 173 794288033 := by
  decide +kernel
/-- Cell 6 at j = 2394: u = 99 + 2394*128 = 306531, B = 176561938, arrivals 156/156. -/
theorem cell6_arrivals :
    iter 156 176561938 = 1 ∧ iter 156 1589057441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176561938 ↔ P 1589057441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 9437915. -/
theorem cell6_meet : iter 28 176561938 = iter 28 1589057441 := by
  decide +kernel
/-- Cell 7 at j = 2394: u = 35 + 2394*256 = 612899, B = 353029906, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 353029906 = 1 ∧ iter 146 3177269153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353029906 ↔ P 3177269153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 30, value 4717703. -/
theorem cell7_meet : iter 30 353029906 = iter 30 3177269153 := by
  decide +kernel
/-- Cell 8 at j = 2394: u = 419 + 2394*512 = 1226147, B = 706260754, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 706260754 = 1 ∧ iter 185 6356346785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706260754 ↔ P 6356346785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 402691763. -/
theorem cell8_meet : iter 23 706260754 = iter 23 6356346785 := by
  decide +kernel
/-- Cell 9 at j = 2394: u = 675 + 2394*1024 = 2452131, B = 1412427538, arrivals 140/121. -/
theorem cell9_arrivals :
    iter 140 1412427538 = 1 ∧ iter 121 12711847841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1412427538 ↔ P 12711847841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1412427538 ≠ iter k 12711847841 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2394: u = 163 + 2394*2048 = 4903075, B = 2824171282, arrivals 122/149. -/
theorem cell10_arrivals :
    iter 122 2824171282 = 1 ∧ iter 149 25417541537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2824171282 ↔ P 25417541537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2824171282 ≠ iter k 25417541537 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2394: u = 1187 + 2394*4096 = 9807011, B = 5648838418, arrivals 161/161. -/
theorem cell11_arrivals :
    iter 161 5648838418 = 1 ∧ iter 161 50839545761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5648838418 ↔ P 50839545761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 23884886. -/
theorem cell11_meet : iter 38 5648838418 = iter 38 50839545761 := by
  decide +kernel
/-- Cell 12 at j = 2394: u = 7331 + 2394*8192 = 19618979, B = 11300531986, arrivals 227/124. -/
theorem cell12_arrivals :
    iter 227 11300531986 = 1 ∧ iter 124 101704787873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11300531986 ↔ P 101704787873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11300531986 ≠ iter k 101704787873 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2394: u = 3235 + 2394*16384 = 39226531, B = 22594481938, arrivals 163/209. -/
theorem cell13_arrivals :
    iter 163 22594481938 = 1 ∧ iter 209 203350337441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22594481938 ↔ P 203350337441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 208, value 2. -/
theorem cell13_meet : iter 208 22594481938 = iter 208 203350337441 := by
  decide +kernel
/-- Cell 14 at j = 2394: u = 11427 + 2394*32768 = 78458019, B = 45191819026, arrivals 153/156. -/
theorem cell14_arrivals :
    iter 153 45191819026 = 1 ∧ iter 156 406726371233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45191819026 ↔ P 406726371233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 45191819026 ≠ iter k 406726371233 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2394: u = 27811 + 2394*131072 = 313814179, B = 180756967186, arrivals 166/155. -/
theorem cell16_arrivals :
    iter 166 180756967186 = 1 ∧ iter 155 1626812704673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180756967186 ↔ P 1626812704673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 180756967186 ≠ iter k 1626812704673 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2394: u = 224419 + 2394*262144 = 627797155, B = 361611161362, arrivals 194/186. -/
theorem cell17_arrivals :
    iter 194 361611161362 = 1 ∧ iter 186 3254500452257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361611161362 ↔ P 3254500452257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 361611161362 = iter 193 3254500452257 := by
  decide +kernel
/-- Cell 18 at j = 2394: u = 93347 + 2394*524288 = 1255238819, B = 723017559826, arrivals 168/214. -/
theorem cell18_arrivals :
    iter 168 723017559826 = 1 ∧ iter 214 6507158038433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 723017559826 ↔ P 6507158038433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 213, value 2. -/
theorem cell18_meet : iter 213 723017559826 = iter 213 6507158038433 := by
  decide +kernel
/-- Cell 28 at j = 2394: u = 409824419 + 2394*452984832 = 1084855512227, B = 624876775042834, arrivals 303/154. -/
theorem cell28_arrivals :
    iter 303 624876775042834 = 1 ∧ iter 154 5623890975385505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624876775042834 ↔ P 5623890975385505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 624876775042834 ≠ iter k 5623890975385505 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2394: [0, 1, 2, 9, 10, 12, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2757970 ≠ iter k 24821729 ∧
    iter k 5516434 ≠ iter k 49647905 ∧
    iter k 11035666 ≠ iter k 99320993 ∧
    iter k 1412427538 ≠ iter k 12711847841 ∧
    iter k 2824171282 ≠ iter k 25417541537 ∧
    iter k 11300531986 ≠ iter k 101704787873 ∧
    iter k 45191819026 ≠ iter k 406726371233 ∧
    iter k 180756967186 ≠ iter k 1626812704673 ∧
    iter k 624876775042834 ≠ iter k 5623890975385505 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2394
