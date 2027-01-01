set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 814.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 814, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 814 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 814.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ814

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










/-- Cell 0 at j = 814: u = 0 + 814*2 = 1628, B = 937810, arrivals 223/139. -/
theorem cell0_arrivals :
    iter 223 937810 = 1 ∧ iter 139 8440289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937810 ↔ P 8440289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 222, value 2. -/
theorem cell0_meet : iter 222 937810 = iter 222 8440289 := by
  decide +kernel
/-- Cell 1 at j = 814: u = 1 + 814*4 = 3257, B = 1876114, arrivals 89/113. -/
theorem cell1_arrivals :
    iter 89 1876114 = 1 ∧ iter 113 16885025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1876114 ↔ P 16885025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 1876114 = iter 112 16885025 := by
  decide +kernel
/-- Cell 2 at j = 814: u = 7 + 814*8 = 6519, B = 3755026, arrivals 198/90. -/
theorem cell2_arrivals :
    iter 198 3755026 = 1 ∧ iter 90 33795233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3755026 ↔ P 33795233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 197, value 2. -/
theorem cell2_meet : iter 197 3755026 = iter 197 33795233 := by
  decide +kernel
/-- Cell 3 at j = 814: u = 11 + 814*16 = 13035, B = 7508242, arrivals 180/161. -/
theorem cell3_arrivals :
    iter 180 7508242 = 1 ∧ iter 161 67574177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7508242 ↔ P 67574177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7508242 ≠ iter k 67574177 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 814: u = 19 + 814*32 = 26067, B = 15014674, arrivals 181/181. -/
theorem cell4_arrivals :
    iter 181 15014674 = 1 ∧ iter 181 135132065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15014674 ↔ P 135132065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 51, value 1372889. -/
theorem cell4_meet : iter 51 15014674 = iter 51 135132065 := by
  decide +kernel
/-- Cell 5 at j = 814: u = 3 + 814*64 = 52099, B = 30009106, arrivals 117/125. -/
theorem cell5_arrivals :
    iter 117 30009106 = 1 ∧ iter 125 270081953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30009106 ↔ P 270081953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 30009106 = iter 124 270081953 := by
  decide +kernel
/-- Cell 6 at j = 814: u = 99 + 814*128 = 104291, B = 60071698, arrivals 110/183. -/
theorem cell6_arrivals :
    iter 110 60071698 = 1 ∧ iter 183 540645281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60071698 ↔ P 540645281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 60071698 ≠ iter k 540645281 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 814: u = 35 + 814*256 = 208419, B = 120049426, arrivals 184/127. -/
theorem cell7_arrivals :
    iter 184 120049426 = 1 ∧ iter 127 1080444833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120049426 ↔ P 1080444833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 120049426 ≠ iter k 1080444833 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 814: u = 419 + 814*512 = 417187, B = 240299794, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 240299794 = 1 ∧ iter 128 2162698145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240299794 ↔ P 2162698145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 27064253. -/
theorem cell8_meet : iter 19 240299794 = iter 19 2162698145 := by
  decide +kernel
/-- Cell 9 at j = 814: u = 675 + 814*1024 = 834211, B = 480505618, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 480505618 = 1 ∧ iter 129 4324550561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480505618 ↔ P 4324550561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 68, value 27155. -/
theorem cell9_meet : iter 68 480505618 = iter 68 4324550561 := by
  decide +kernel
/-- Cell 10 at j = 814: u = 163 + 814*2048 = 1667235, B = 960327442, arrivals 114/130. -/
theorem cell10_arrivals :
    iter 114 960327442 = 1 ∧ iter 130 8642946977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960327442 ↔ P 8642946977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 129, value 2. -/
theorem cell10_meet : iter 129 960327442 = iter 129 8642946977 := by
  decide +kernel
/-- Cell 11 at j = 814: u = 1187 + 814*4096 = 3335331, B = 1921150738, arrivals 99/99. -/
theorem cell11_arrivals :
    iter 99 1921150738 = 1 ∧ iter 99 17290356641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1921150738 ↔ P 17290356641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 78, value 8588. -/
theorem cell11_meet : iter 78 1921150738 = iter 78 17290356641 := by
  decide +kernel
/-- Cell 12 at j = 814: u = 7331 + 814*8192 = 6675619, B = 3845156626, arrivals 116/116. -/
theorem cell12_arrivals :
    iter 116 3845156626 = 1 ∧ iter 116 34606409633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3845156626 ↔ P 34606409633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 55, value 271280. -/
theorem cell12_meet : iter 55 3845156626 = iter 55 34606409633 := by
  decide +kernel
/-- Cell 13 at j = 814: u = 3235 + 814*16384 = 13339811, B = 7683731218, arrivals 152/198. -/
theorem cell13_arrivals :
    iter 152 7683731218 = 1 ∧ iter 198 69153580961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7683731218 ↔ P 69153580961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 197, value 2. -/
theorem cell13_meet : iter 197 7683731218 = iter 197 69153580961 := by
  decide +kernel
/-- Cell 14 at j = 814: u = 11427 + 814*32768 = 26684579, B = 15370317586, arrivals 118/218. -/
theorem cell14_arrivals :
    iter 118 15370317586 = 1 ∧ iter 218 138332858273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15370317586 ↔ P 138332858273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 217, value 2. -/
theorem cell14_meet : iter 217 15370317586 = iter 217 138332858273 := by
  decide +kernel
/-- Cell 16 at j = 814: u = 27811 + 814*131072 = 106720419, B = 61470961426, arrivals 166/231. -/
theorem cell16_arrivals :
    iter 166 61470961426 = 1 ∧ iter 231 553238652833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61470961426 ↔ P 553238652833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 61470961426 ≠ iter k 553238652833 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 814: u = 224419 + 814*262144 = 213609635, B = 123039149842, arrivals 121/232. -/
theorem cell17_arrivals :
    iter 121 123039149842 = 1 ∧ iter 232 1107352348577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123039149842 ↔ P 1107352348577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 123039149842 ≠ iter k 1107352348577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 814: u = 93347 + 814*524288 = 426863779, B = 245873536786, arrivals 160/195. -/
theorem cell18_arrivals :
    iter 160 245873536786 = 1 ∧ iter 195 2212861831073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245873536786 ↔ P 2212861831073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 245873536786 ≠ iter k 2212861831073 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 814: u = 409824419 + 814*452984832 = 369139477667, B = 212624339136274, arrivals 284/284. -/
theorem cell28_arrivals :
    iter 284 212624339136274 = 1 ∧ iter 284 1913619052226465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212624339136274 ↔ P 1913619052226465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 199, value 3683. -/
theorem cell28_meet : iter 199 212624339136274 = iter 199 1913619052226465 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 814: [3, 6, 7, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7508242 ≠ iter k 67574177 ∧
    iter k 60071698 ≠ iter k 540645281 ∧
    iter k 120049426 ≠ iter k 1080444833 ∧
    iter k 61470961426 ≠ iter k 553238652833 ∧
    iter k 123039149842 ≠ iter k 1107352348577 ∧
    iter k 245873536786 ≠ iter k 2212861831073 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ814
