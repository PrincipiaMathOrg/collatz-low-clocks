set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1040.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1040, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1040 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1040.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1040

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










/-- Cell 0 at j = 1040: u = 0 + 1040*2 = 2080, B = 1198162, arrivals 98/98. -/
theorem cell0_arrivals :
    iter 98 1198162 = 1 ∧ iter 98 10783457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1198162 ↔ P 10783457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 53, value 27389. -/
theorem cell0_meet : iter 53 1198162 = iter 53 10783457 := by
  decide +kernel
/-- Cell 1 at j = 1040: u = 1 + 1040*4 = 4161, B = 2396818, arrivals 153/64. -/
theorem cell1_arrivals :
    iter 153 2396818 = 1 ∧ iter 64 21571361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2396818 ↔ P 21571361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2396818 ≠ iter k 21571361 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1040: u = 7 + 1040*8 = 8327, B = 4796434, arrivals 89/81. -/
theorem cell2_arrivals :
    iter 89 4796434 = 1 ∧ iter 81 43167905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4796434 ↔ P 43167905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 88, value 2. -/
theorem cell2_meet : iter 88 4796434 = iter 88 43167905 := by
  decide +kernel
/-- Cell 3 at j = 1040: u = 11 + 1040*16 = 16651, B = 9591058, arrivals 174/109. -/
theorem cell3_arrivals :
    iter 174 9591058 = 1 ∧ iter 109 86319521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9591058 ↔ P 86319521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9591058 ≠ iter k 86319521 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1040: u = 19 + 1040*32 = 33299, B = 19180306, arrivals 83/110. -/
theorem cell4_arrivals :
    iter 83 19180306 = 1 ∧ iter 110 172622753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19180306 ↔ P 172622753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19180306 ≠ iter k 172622753 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1040: u = 3 + 1040*64 = 66563, B = 38340370, arrivals 92/84. -/
theorem cell5_arrivals :
    iter 92 38340370 = 1 ∧ iter 84 345063329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38340370 ↔ P 345063329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 91, value 2. -/
theorem cell5_meet : iter 91 38340370 = iter 91 345063329 := by
  decide +kernel
/-- Cell 6 at j = 1040: u = 99 + 1040*128 = 133219, B = 76734226, arrivals 169/169. -/
theorem cell6_arrivals :
    iter 169 76734226 = 1 ∧ iter 169 690608033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76734226 ↔ P 690608033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 112, value 1883. -/
theorem cell6_meet : iter 112 76734226 = iter 112 690608033 := by
  decide +kernel
/-- Cell 7 at j = 1040: u = 35 + 1040*256 = 266275, B = 153374482, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 153374482 = 1 ∧ iter 151 1380370337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153374482 ↔ P 1380370337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15354767. -/
theorem cell7_meet : iter 16 153374482 = iter 16 1380370337 := by
  decide +kernel
/-- Cell 8 at j = 1040: u = 419 + 1040*512 = 532899, B = 306949906, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 306949906 = 1 ∧ iter 87 2762549153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306949906 ↔ P 2762549153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 23047238. -/
theorem cell8_meet : iter 18 306949906 = iter 18 2762549153 := by
  decide +kernel
/-- Cell 9 at j = 1040: u = 675 + 1040*1024 = 1065635, B = 613805842, arrivals 161/156. -/
theorem cell9_arrivals :
    iter 161 613805842 = 1 ∧ iter 156 5524252577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613805842 ↔ P 5524252577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 613805842 ≠ iter k 5524252577 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1040: u = 163 + 1040*2048 = 2130083, B = 1226927890, arrivals 78/173. -/
theorem cell10_arrivals :
    iter 78 1226927890 = 1 ∧ iter 173 11042351009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1226927890 ↔ P 11042351009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1226927890 ≠ iter k 11042351009 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1040: u = 1187 + 1040*4096 = 4261027, B = 2454351634, arrivals 74/201. -/
theorem cell11_arrivals :
    iter 74 2454351634 = 1 ∧ iter 201 22089164705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2454351634 ↔ P 22089164705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2454351634 ≠ iter k 22089164705 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1040: u = 7331 + 1040*8192 = 8527011, B = 4911558418, arrivals 99/175. -/
theorem cell12_arrivals :
    iter 99 4911558418 = 1 ∧ iter 175 44204025761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4911558418 ↔ P 44204025761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 4911558418 = iter 174 44204025761 := by
  decide +kernel
/-- Cell 13 at j = 1040: u = 3235 + 1040*16384 = 17042595, B = 9816534802, arrivals 192/184. -/
theorem cell13_arrivals :
    iter 192 9816534802 = 1 ∧ iter 184 88348813217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9816534802 ↔ P 88348813217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 9816534802 = iter 191 88348813217 := by
  decide +kernel
/-- Cell 14 at j = 1040: u = 11427 + 1040*32768 = 34090147, B = 19635924754, arrivals 177/250. -/
theorem cell14_arrivals :
    iter 177 19635924754 = 1 ∧ iter 250 176723322785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19635924754 ↔ P 176723322785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19635924754 ≠ iter k 176723322785 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1040: u = 27811 + 1040*131072 = 136342691, B = 78533390098, arrivals 206/195. -/
theorem cell16_arrivals :
    iter 206 78533390098 = 1 ∧ iter 195 706800510881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78533390098 ↔ P 706800510881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 78533390098 ≠ iter k 706800510881 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1040: u = 224419 + 1040*262144 = 272854179, B = 157164007186, arrivals 169/169. -/
theorem cell17_arrivals :
    iter 169 157164007186 = 1 ∧ iter 169 1414476064673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157164007186 ↔ P 1414476064673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 20. -/
theorem cell17_meet : iter 163 157164007186 = iter 163 1414476064673 := by
  decide +kernel
/-- Cell 18 at j = 1040: u = 93347 + 1040*524288 = 545352867, B = 314123251474, arrivals 116/208. -/
theorem cell18_arrivals :
    iter 116 314123251474 = 1 ∧ iter 208 2827109263265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314123251474 ↔ P 2827109263265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 314123251474 = iter 207 2827109263265 := by
  decide +kernel
/-- Cell 28 at j = 1040: u = 409824419 + 1040*452984832 = 471514049699, B = 271592092626706, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 271592092626706 = 1 ∧ iter 175 2444328833640353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271592092626706 ↔ P 2444328833640353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 22709428067. -/
theorem cell28_meet : iter 50 271592092626706 = iter 50 2444328833640353 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1040: [1, 3, 4, 9, 10, 11, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2396818 ≠ iter k 21571361 ∧
    iter k 9591058 ≠ iter k 86319521 ∧
    iter k 19180306 ≠ iter k 172622753 ∧
    iter k 613805842 ≠ iter k 5524252577 ∧
    iter k 1226927890 ≠ iter k 11042351009 ∧
    iter k 2454351634 ≠ iter k 22089164705 ∧
    iter k 19635924754 ≠ iter k 176723322785 ∧
    iter k 78533390098 ≠ iter k 706800510881 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1040
