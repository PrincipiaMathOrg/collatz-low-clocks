set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3291.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3291, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3291 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3291.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3291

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










/-- Cell 0 at j = 3291: u = 0 + 3291*2 = 6582, B = 3791314, arrivals 133/106. -/
theorem cell0_arrivals :
    iter 133 3791314 = 1 ∧ iter 106 34121825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3791314 ↔ P 34121825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3791314 ≠ iter k 34121825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3291: u = 1 + 3291*4 = 13165, B = 7583122, arrivals 156/88. -/
theorem cell1_arrivals :
    iter 156 7583122 = 1 ∧ iter 88 68248097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7583122 ↔ P 68248097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 155, value 2. -/
theorem cell1_meet : iter 155 7583122 = iter 155 68248097 := by
  decide +kernel
/-- Cell 2 at j = 3291: u = 7 + 3291*8 = 26335, B = 15169042, arrivals 181/105. -/
theorem cell2_arrivals :
    iter 181 15169042 = 1 ∧ iter 105 136521377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15169042 ↔ P 136521377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 180, value 2. -/
theorem cell2_meet : iter 180 15169042 = iter 180 136521377 := by
  decide +kernel
/-- Cell 3 at j = 3291: u = 11 + 3291*16 = 52667, B = 30336274, arrivals 158/74. -/
theorem cell3_arrivals :
    iter 158 30336274 = 1 ∧ iter 74 273026465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30336274 ↔ P 273026465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 30336274 = iter 157 273026465 := by
  decide +kernel
/-- Cell 4 at j = 3291: u = 19 + 3291*32 = 105331, B = 60670738, arrivals 137/126. -/
theorem cell4_arrivals :
    iter 137 60670738 = 1 ∧ iter 126 546036641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60670738 ↔ P 546036641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60670738 ≠ iter k 546036641 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3291: u = 3 + 3291*64 = 210627, B = 121321234, arrivals 108/157. -/
theorem cell5_arrivals :
    iter 108 121321234 = 1 ∧ iter 157 1091891105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121321234 ↔ P 1091891105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 121321234 ≠ iter k 1091891105 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3291: u = 99 + 3291*128 = 421347, B = 242695954, arrivals 185/139. -/
theorem cell6_arrivals :
    iter 185 242695954 = 1 ∧ iter 139 2184263585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242695954 ↔ P 2184263585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 184, value 2. -/
theorem cell6_meet : iter 184 242695954 = iter 184 2184263585 := by
  decide +kernel
/-- Cell 7 at j = 3291: u = 35 + 3291*256 = 842531, B = 485297938, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 485297938 = 1 ∧ iter 113 4367681441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485297938 ↔ P 4367681441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 553408868. -/
theorem cell7_meet : iter 22 485297938 = iter 22 4367681441 := by
  decide +kernel
/-- Cell 8 at j = 3291: u = 419 + 3291*512 = 1685411, B = 970796818, arrivals 79/179. -/
theorem cell8_arrivals :
    iter 79 970796818 = 1 ∧ iter 179 8737171361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970796818 ↔ P 8737171361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 178, value 2. -/
theorem cell8_meet : iter 178 970796818 = iter 178 8737171361 := by
  decide +kernel
/-- Cell 9 at j = 3291: u = 675 + 3291*1024 = 3370659, B = 1941499666, arrivals 80/169. -/
theorem cell9_arrivals :
    iter 80 1941499666 = 1 ∧ iter 169 17473496993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1941499666 ↔ P 17473496993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1941499666 ≠ iter k 17473496993 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3291: u = 163 + 3291*2048 = 6740131, B = 3882315538, arrivals 113/116. -/
theorem cell10_arrivals :
    iter 113 3882315538 = 1 ∧ iter 116 34940839841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3882315538 ↔ P 34940839841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3882315538 ≠ iter k 34940839841 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3291: u = 1187 + 3291*4096 = 13481123, B = 7765126930, arrivals 117/117. -/
theorem cell11_arrivals :
    iter 117 7765126930 = 1 ∧ iter 117 69886142369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7765126930 ↔ P 69886142369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 86, value 10982. -/
theorem cell11_meet : iter 86 7765126930 = iter 86 69886142369 := by
  decide +kernel
/-- Cell 12 at j = 3291: u = 7331 + 3291*8192 = 26967203, B = 15533109010, arrivals 153/153. -/
theorem cell12_arrivals :
    iter 153 15533109010 = 1 ∧ iter 153 139797981089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15533109010 ↔ P 139797981089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 69, value 35546465. -/
theorem cell12_meet : iter 69 15533109010 = iter 69 139797981089 := by
  decide +kernel
/-- Cell 13 at j = 3291: u = 3235 + 3291*16384 = 53922979, B = 31059635986, arrivals 135/154. -/
theorem cell13_arrivals :
    iter 135 31059635986 = 1 ∧ iter 154 279536723873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31059635986 ↔ P 279536723873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31059635986 ≠ iter k 279536723873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3291: u = 11427 + 3291*32768 = 107850915, B = 62122127122, arrivals 166/155. -/
theorem cell14_arrivals :
    iter 166 62122127122 = 1 ∧ iter 155 559099144097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62122127122 ↔ P 559099144097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62122127122 ≠ iter k 559099144097 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3291: u = 27811 + 3291*131072 = 431385763, B = 248478199570, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 248478199570 = 1 ∧ iter 195 2236303796129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248478199570 ↔ P 2236303796129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 491930183. -/
theorem cell16_meet : iter 28 248478199570 = iter 28 2236303796129 := by
  decide +kernel
/-- Cell 17 at j = 3291: u = 224419 + 3291*262144 = 862940323, B = 497053626130, arrivals 280/288. -/
theorem cell17_arrivals :
    iter 280 497053626130 = 1 ∧ iter 288 4473482635169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497053626130 ↔ P 4473482635169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 287, value 2. -/
theorem cell17_meet : iter 287 497053626130 = iter 287 4473482635169 := by
  decide +kernel
/-- Cell 18 at j = 3291: u = 93347 + 3291*524288 = 1725525155, B = 993902489362, arrivals 89/189. -/
theorem cell18_arrivals :
    iter 89 993902489362 = 1 ∧ iter 189 8945122404257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993902489362 ↔ P 8945122404257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 993902489362 = iter 188 8945122404257 := by
  decide +kernel
/-- Cell 28 at j = 3291: u = 409824419 + 3291*452984832 = 1491182906531, B = 858921354161938, arrivals 164/351. -/
theorem cell28_arrivals :
    iter 164 858921354161938 = 1 ∧ iter 351 7730292187457441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858921354161938 ↔ P 7730292187457441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 858921354161938 ≠ iter k 7730292187457441 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3291: [0, 4, 5, 9, 10, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3791314 ≠ iter k 34121825 ∧
    iter k 60670738 ≠ iter k 546036641 ∧
    iter k 121321234 ≠ iter k 1091891105 ∧
    iter k 1941499666 ≠ iter k 17473496993 ∧
    iter k 3882315538 ≠ iter k 34940839841 ∧
    iter k 31059635986 ≠ iter k 279536723873 ∧
    iter k 62122127122 ≠ iter k 559099144097 ∧
    iter k 858921354161938 ≠ iter k 7730292187457441 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3291
