set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2053.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2053, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2053 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2053.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2053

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










/-- Cell 0 at j = 2053: u = 0 + 2053*2 = 4106, B = 2365138, arrivals 145/115. -/
theorem cell0_arrivals :
    iter 145 2365138 = 1 ∧ iter 115 21286241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2365138 ↔ P 21286241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 2365138 = iter 144 21286241 := by
  decide +kernel
/-- Cell 1 at j = 2053: u = 1 + 2053*4 = 8213, B = 4730770, arrivals 70/146. -/
theorem cell1_arrivals :
    iter 70 4730770 = 1 ∧ iter 146 42576929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4730770 ↔ P 42576929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 4730770 = iter 145 42576929 := by
  decide +kernel
/-- Cell 2 at j = 2053: u = 7 + 2053*8 = 16431, B = 9464338, arrivals 147/174. -/
theorem cell2_arrivals :
    iter 147 9464338 = 1 ∧ iter 174 85179041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9464338 ↔ P 85179041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9464338 ≠ iter k 85179041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2053: u = 11 + 2053*16 = 32859, B = 18926866, arrivals 102/91. -/
theorem cell3_arrivals :
    iter 102 18926866 = 1 ∧ iter 91 170341793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18926866 ↔ P 170341793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18926866 ≠ iter k 170341793 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2053: u = 19 + 2053*32 = 65715, B = 37851922, arrivals 103/111. -/
theorem cell4_arrivals :
    iter 103 37851922 = 1 ∧ iter 111 340667297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37851922 ↔ P 340667297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 110, value 2. -/
theorem cell4_meet : iter 110 37851922 = iter 110 340667297 := by
  decide +kernel
/-- Cell 5 at j = 2053: u = 3 + 2053*64 = 131395, B = 75683602, arrivals 88/88. -/
theorem cell5_arrivals :
    iter 88 75683602 = 1 ∧ iter 88 681152417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75683602 ↔ P 681152417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 34561262. -/
theorem cell5_meet : iter 36 75683602 = iter 36 681152417 := by
  decide +kernel
/-- Cell 6 at j = 2053: u = 99 + 2053*128 = 262883, B = 151420690, arrivals 105/178. -/
theorem cell6_arrivals :
    iter 105 151420690 = 1 ∧ iter 178 1362786209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151420690 ↔ P 1362786209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 151420690 ≠ iter k 1362786209 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2053: u = 35 + 2053*256 = 525603, B = 302747410, arrivals 106/152. -/
theorem cell7_arrivals :
    iter 106 302747410 = 1 ∧ iter 152 2724726689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302747410 ↔ P 2724726689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 151, value 2. -/
theorem cell7_meet : iter 151 302747410 = iter 151 2724726689 := by
  decide +kernel
/-- Cell 8 at j = 2053: u = 419 + 2053*512 = 1051555, B = 605695762, arrivals 115/161. -/
theorem cell8_arrivals :
    iter 115 605695762 = 1 ∧ iter 161 5451261857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605695762 ↔ P 5451261857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 160, value 2. -/
theorem cell8_meet : iter 160 605695762 = iter 160 5451261857 := by
  decide +kernel
/-- Cell 9 at j = 2053: u = 675 + 2053*1024 = 2102947, B = 1211297554, arrivals 78/108. -/
theorem cell9_arrivals :
    iter 78 1211297554 = 1 ∧ iter 108 10901677985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1211297554 ↔ P 10901677985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 107, value 2. -/
theorem cell9_meet : iter 107 1211297554 = iter 107 10901677985 := by
  decide +kernel
/-- Cell 10 at j = 2053: u = 163 + 2053*2048 = 4204707, B = 2421911314, arrivals 155/293. -/
theorem cell10_arrivals :
    iter 155 2421911314 = 1 ∧ iter 293 21797201825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2421911314 ↔ P 21797201825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 292, value 2. -/
theorem cell10_meet : iter 292 2421911314 = iter 292 21797201825 := by
  decide +kernel
/-- Cell 11 at j = 2053: u = 1187 + 2053*4096 = 8410275, B = 4844318482, arrivals 156/156. -/
theorem cell11_arrivals :
    iter 156 4844318482 = 1 ∧ iter 156 43598866337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4844318482 ↔ P 43598866337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 47, value 360056. -/
theorem cell11_meet : iter 47 4844318482 = iter 47 43598866337 := by
  decide +kernel
/-- Cell 12 at j = 2053: u = 7331 + 2053*8192 = 16825507, B = 9691492114, arrivals 127/184. -/
theorem cell12_arrivals :
    iter 127 9691492114 = 1 ∧ iter 184 87223429025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9691492114 ↔ P 87223429025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9691492114 ≠ iter k 87223429025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2053: u = 3235 + 2053*16384 = 33639587, B = 19376402194, arrivals 112/139. -/
theorem cell13_arrivals :
    iter 112 19376402194 = 1 ∧ iter 139 174387619745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19376402194 ↔ P 174387619745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19376402194 ≠ iter k 174387619745 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2053: u = 11427 + 2053*32768 = 67284131, B = 38755659538, arrivals 129/140. -/
theorem cell14_arrivals :
    iter 129 38755659538 = 1 ∧ iter 140 348800935841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38755659538 ↔ P 348800935841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38755659538 ≠ iter k 348800935841 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2053: u = 27811 + 2053*131072 = 269118627, B = 155012329234, arrivals 161/99. -/
theorem cell16_arrivals :
    iter 161 155012329234 = 1 ∧ iter 99 1395110963105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155012329234 ↔ P 1395110963105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 160, value 2. -/
theorem cell16_meet : iter 160 155012329234 = iter 160 1395110963105 := by
  decide +kernel
/-- Cell 17 at j = 2053: u = 224419 + 2053*262144 = 538406051, B = 310121885458, arrivals 189/170. -/
theorem cell17_arrivals :
    iter 189 310121885458 = 1 ∧ iter 170 2791096969121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310121885458 ↔ P 2791096969121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 310121885458 ≠ iter k 2791096969121 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2053: u = 93347 + 2053*524288 = 1076456611, B = 620039008018, arrivals 185/274. -/
theorem cell18_arrivals :
    iter 185 620039008018 = 1 ∧ iter 274 5580351072161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620039008018 ↔ P 5580351072161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 620039008018 ≠ iter k 5580351072161 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2053: u = 409824419 + 2053*452984832 = 930387684515, B = 535903306280722, arrivals 195/195. -/
theorem cell28_arrivals :
    iter 195 535903306280722 = 1 ∧ iter 195 4823129756526497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535903306280722 ↔ P 4823129756526497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 189, value 20. -/
theorem cell28_meet : iter 189 535903306280722 = iter 189 4823129756526497 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2053: [2, 3, 6, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9464338 ≠ iter k 85179041 ∧
    iter k 18926866 ≠ iter k 170341793 ∧
    iter k 151420690 ≠ iter k 1362786209 ∧
    iter k 9691492114 ≠ iter k 87223429025 ∧
    iter k 19376402194 ≠ iter k 174387619745 ∧
    iter k 38755659538 ≠ iter k 348800935841 ∧
    iter k 310121885458 ≠ iter k 2791096969121 ∧
    iter k 620039008018 ≠ iter k 5580351072161 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2053
