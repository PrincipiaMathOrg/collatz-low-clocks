set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 780.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 780, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 780 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 780.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ780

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










/-- Cell 0 at j = 780: u = 0 + 780*2 = 1560, B = 898642, arrivals 66/150. -/
theorem cell0_arrivals :
    iter 66 898642 = 1 ∧ iter 150 8087777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 898642 ↔ P 8087777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 898642 = iter 149 8087777 := by
  decide +kernel
/-- Cell 1 at j = 780: u = 1 + 780*4 = 3121, B = 1797778, arrivals 143/151. -/
theorem cell1_arrivals :
    iter 143 1797778 = 1 ∧ iter 151 16180001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1797778 ↔ P 16180001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 150, value 2. -/
theorem cell1_meet : iter 150 1797778 = iter 150 16180001 := by
  decide +kernel
/-- Cell 2 at j = 780: u = 7 + 780*8 = 6247, B = 3598354, arrivals 79/163. -/
theorem cell2_arrivals :
    iter 79 3598354 = 1 ∧ iter 163 32385185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3598354 ↔ P 32385185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 3598354 = iter 162 32385185 := by
  decide +kernel
/-- Cell 3 at j = 780: u = 11 + 780*16 = 12491, B = 7194898, arrivals 80/88. -/
theorem cell3_arrivals :
    iter 80 7194898 = 1 ∧ iter 88 64754081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7194898 ↔ P 64754081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 87, value 2. -/
theorem cell3_meet : iter 87 7194898 = iter 87 64754081 := by
  decide +kernel
/-- Cell 4 at j = 780: u = 19 + 780*32 = 24979, B = 14387986, arrivals 135/81. -/
theorem cell4_arrivals :
    iter 135 14387986 = 1 ∧ iter 81 129491873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14387986 ↔ P 129491873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 134, value 2. -/
theorem cell4_meet : iter 134 14387986 = iter 134 129491873 := by
  decide +kernel
/-- Cell 5 at j = 780: u = 3 + 780*64 = 49923, B = 28755730, arrivals 66/71. -/
theorem cell5_arrivals :
    iter 66 28755730 = 1 ∧ iter 71 258801569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28755730 ↔ P 258801569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 28755730 ≠ iter k 258801569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 780: u = 99 + 780*128 = 99939, B = 57564946, arrivals 129/129. -/
theorem cell6_arrivals :
    iter 129 57564946 = 1 ∧ iter 129 518084513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57564946 ↔ P 518084513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 3241685. -/
theorem cell6_meet : iter 20 57564946 = iter 20 518084513 := by
  decide +kernel
/-- Cell 7 at j = 780: u = 35 + 780*256 = 199715, B = 115035922, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 115035922 = 1 ∧ iter 103 1035323297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115035922 ↔ P 1035323297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11516582. -/
theorem cell7_meet : iter 16 115035922 = iter 16 1035323297 := by
  decide +kernel
/-- Cell 8 at j = 780: u = 419 + 780*512 = 399779, B = 230272786, arrivals 85/85. -/
theorem cell8_arrivals :
    iter 85 230272786 = 1 ∧ iter 85 2072455073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230272786 ↔ P 2072455073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 60, value 13709. -/
theorem cell8_meet : iter 60 230272786 = iter 60 2072455073 := by
  decide +kernel
/-- Cell 9 at j = 780: u = 675 + 780*1024 = 799395, B = 460451602, arrivals 70/86. -/
theorem cell9_arrivals :
    iter 70 460451602 = 1 ∧ iter 86 4144064417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460451602 ↔ P 4144064417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 85, value 2. -/
theorem cell9_meet : iter 85 460451602 = iter 85 4144064417 := by
  decide +kernel
/-- Cell 10 at j = 780: u = 163 + 780*2048 = 1597603, B = 920219410, arrivals 76/171. -/
theorem cell10_arrivals :
    iter 76 920219410 = 1 ∧ iter 171 8281974689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 920219410 ↔ P 8281974689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 920219410 ≠ iter k 8281974689 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 780: u = 1187 + 780*4096 = 3196067, B = 1840934674, arrivals 153/188. -/
theorem cell11_arrivals :
    iter 153 1840934674 = 1 ∧ iter 188 16568412065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1840934674 ↔ P 16568412065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1840934674 ≠ iter k 16568412065 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 780: u = 7331 + 780*8192 = 6397091, B = 3684724498, arrivals 116/143. -/
theorem cell12_arrivals :
    iter 116 3684724498 = 1 ∧ iter 143 33162520481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3684724498 ↔ P 33162520481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3684724498 ≠ iter k 33162520481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 780: u = 3235 + 780*16384 = 12782755, B = 7362866962, arrivals 247/247. -/
theorem cell13_arrivals :
    iter 247 7362866962 = 1 ∧ iter 247 66265802657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7362866962 ↔ P 66265802657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 85, value 15181607. -/
theorem cell13_meet : iter 85 7362866962 = iter 85 66265802657 := by
  decide +kernel
/-- Cell 14 at j = 780: u = 11427 + 780*32768 = 25570467, B = 14728589074, arrivals 156/156. -/
theorem cell14_arrivals :
    iter 156 14728589074 = 1 ∧ iter 156 132557301665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14728589074 ↔ P 132557301665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 39409436. -/
theorem cell14_meet : iter 45 14728589074 = iter 45 132557301665 := by
  decide +kernel
/-- Cell 16 at j = 780: u = 27811 + 780*131072 = 102263971, B = 58904047378, arrivals 158/250. -/
theorem cell16_arrivals :
    iter 158 58904047378 = 1 ∧ iter 250 530136426401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58904047378 ↔ P 530136426401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 249, value 2. -/
theorem cell16_meet : iter 249 58904047378 = iter 249 530136426401 := by
  decide +kernel
/-- Cell 17 at j = 780: u = 224419 + 780*262144 = 204696739, B = 117905321746, arrivals 110/167. -/
theorem cell17_arrivals :
    iter 110 117905321746 = 1 ∧ iter 167 1061147895713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117905321746 ↔ P 1061147895713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 117905321746 ≠ iter k 1061147895713 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 780: u = 93347 + 780*524288 = 409037987, B = 235605880594, arrivals 187/160. -/
theorem cell18_arrivals :
    iter 187 235605880594 = 1 ∧ iter 160 2120452925345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235605880594 ↔ P 2120452925345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 235605880594 ≠ iter k 2120452925345 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 780: u = 409824419 + 780*452984832 = 353737993379, B = 203753084186386, arrivals 284/184. -/
theorem cell28_arrivals :
    iter 284 203753084186386 = 1 ∧ iter 184 1833777757677473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203753084186386 ↔ P 1833777757677473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 283, value 2. -/
theorem cell28_meet : iter 283 203753084186386 = iter 283 1833777757677473 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 780: [5, 10, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 28755730 ≠ iter k 258801569 ∧
    iter k 920219410 ≠ iter k 8281974689 ∧
    iter k 1840934674 ≠ iter k 16568412065 ∧
    iter k 3684724498 ≠ iter k 33162520481 ∧
    iter k 117905321746 ≠ iter k 1061147895713 ∧
    iter k 235605880594 ≠ iter k 2120452925345 :=
  ⟨cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ780
