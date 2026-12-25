set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 740.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 740, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 740 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 740.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ740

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










/-- Cell 0 at j = 740: u = 0 + 740*2 = 1480, B = 852562, arrivals 161/77. -/
theorem cell0_arrivals :
    iter 161 852562 = 1 ∧ iter 77 7673057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 852562 ↔ P 7673057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 160, value 2. -/
theorem cell0_meet : iter 160 852562 = iter 160 7673057 := by
  decide +kernel
/-- Cell 1 at j = 740: u = 1 + 740*4 = 2961, B = 1705618, arrivals 59/116. -/
theorem cell1_arrivals :
    iter 59 1705618 = 1 ∧ iter 116 15350561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1705618 ↔ P 15350561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1705618 ≠ iter k 15350561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 740: u = 7 + 740*8 = 5927, B = 3414034, arrivals 155/87. -/
theorem cell2_arrivals :
    iter 155 3414034 = 1 ∧ iter 87 30726305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3414034 ↔ P 30726305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 154, value 2. -/
theorem cell2_meet : iter 154 3414034 = iter 154 30726305 := by
  decide +kernel
/-- Cell 3 at j = 740: u = 11 + 740*16 = 11851, B = 6826258, arrivals 229/164. -/
theorem cell3_arrivals :
    iter 229 6826258 = 1 ∧ iter 164 61436321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6826258 ↔ P 61436321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6826258 ≠ iter k 61436321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 740: u = 19 + 740*32 = 23699, B = 13650706, arrivals 57/57. -/
theorem cell4_arrivals :
    iter 57 13650706 = 1 ∧ iter 57 122856353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13650706 ↔ P 122856353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 512480. -/
theorem cell4_meet : iter 19 13650706 = iter 19 122856353 := by
  decide +kernel
/-- Cell 5 at j = 740: u = 3 + 740*64 = 47363, B = 27281170, arrivals 120/90. -/
theorem cell5_arrivals :
    iter 120 27281170 = 1 ∧ iter 90 245530529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27281170 ↔ P 245530529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 119, value 2. -/
theorem cell5_meet : iter 119 27281170 = iter 119 245530529 := by
  decide +kernel
/-- Cell 6 at j = 740: u = 99 + 740*128 = 94819, B = 54615826, arrivals 91/91. -/
theorem cell6_arrivals :
    iter 91 54615826 = 1 ∧ iter 91 491542433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54615826 ↔ P 491542433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 16238. -/
theorem cell6_meet : iter 45 54615826 = iter 45 491542433 := by
  decide +kernel
/-- Cell 7 at j = 740: u = 35 + 740*256 = 189475, B = 109137682, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 109137682 = 1 ∧ iter 84 982239137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109137682 ↔ P 982239137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10926092. -/
theorem cell7_meet : iter 16 109137682 = iter 16 982239137 := by
  decide +kernel
/-- Cell 8 at j = 740: u = 419 + 740*512 = 379299, B = 218476306, arrivals 61/93. -/
theorem cell8_arrivals :
    iter 61 218476306 = 1 ∧ iter 93 1966286753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218476306 ↔ P 1966286753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 92, value 2. -/
theorem cell8_meet : iter 92 218476306 = iter 92 1966286753 := by
  decide +kernel
/-- Cell 9 at j = 740: u = 675 + 740*1024 = 758435, B = 436858642, arrivals 151/170. -/
theorem cell9_arrivals :
    iter 151 436858642 = 1 ∧ iter 170 3931727777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436858642 ↔ P 3931727777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 436858642 ≠ iter k 3931727777 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 740: u = 163 + 740*2048 = 1515683, B = 873033490, arrivals 147/190. -/
theorem cell10_arrivals :
    iter 147 873033490 = 1 ∧ iter 190 7857301409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 873033490 ↔ P 7857301409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 873033490 ≠ iter k 7857301409 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 740: u = 1187 + 740*4096 = 3032227, B = 1746562834, arrivals 134/191. -/
theorem cell11_arrivals :
    iter 134 1746562834 = 1 ∧ iter 191 15719065505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1746562834 ↔ P 15719065505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1746562834 ≠ iter k 15719065505 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 740: u = 7331 + 740*8192 = 6069411, B = 3495980818, arrivals 173/233. -/
theorem cell12_arrivals :
    iter 173 3495980818 = 1 ∧ iter 233 31463827361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3495980818 ↔ P 31463827361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 232, value 2. -/
theorem cell12_meet : iter 232 3495980818 = iter 232 31463827361 := by
  decide +kernel
/-- Cell 13 at j = 740: u = 3235 + 740*16384 = 12127395, B = 6985379602, arrivals 150/234. -/
theorem cell13_arrivals :
    iter 150 6985379602 = 1 ∧ iter 234 62868416417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6985379602 ↔ P 62868416417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 233, value 2. -/
theorem cell13_meet : iter 233 6985379602 = iter 233 62868416417 := by
  decide +kernel
/-- Cell 14 at j = 740: u = 11427 + 740*32768 = 24259747, B = 13973614354, arrivals 129/167. -/
theorem cell14_arrivals :
    iter 129 13973614354 = 1 ∧ iter 167 125762529185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13973614354 ↔ P 125762529185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 13973614354 = iter 166 125762529185 := by
  decide +kernel
/-- Cell 16 at j = 740: u = 27811 + 740*131072 = 97021091, B = 55884148498, arrivals 196/223. -/
theorem cell16_arrivals :
    iter 196 55884148498 = 1 ∧ iter 223 502957336481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55884148498 ↔ P 502957336481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 55884148498 ≠ iter k 502957336481 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 740: u = 224419 + 740*262144 = 194210979, B = 111865523986, arrivals 159/151. -/
theorem cell17_arrivals :
    iter 159 111865523986 = 1 ∧ iter 151 1006789715873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111865523986 ↔ P 1006789715873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 158, value 2. -/
theorem cell17_meet : iter 158 111865523986 = iter 158 1006789715873 := by
  decide +kernel
/-- Cell 18 at j = 740: u = 93347 + 740*524288 = 388066467, B = 223526285074, arrivals 155/160. -/
theorem cell18_arrivals :
    iter 155 223526285074 = 1 ∧ iter 160 2011736565665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223526285074 ↔ P 2011736565665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 223526285074 ≠ iter k 2011736565665 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 740: u = 409824419 + 740*452984832 = 335618600099, B = 193316313657106, arrivals 249/249. -/
theorem cell28_arrivals :
    iter 249 193316313657106 = 1 ∧ iter 249 1739846822913953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193316313657106 ↔ P 1739846822913953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 36369731801. -/
theorem cell28_meet : iter 52 193316313657106 = iter 52 1739846822913953 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 740: [1, 3, 9, 10, 11, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1705618 ≠ iter k 15350561 ∧
    iter k 6826258 ≠ iter k 61436321 ∧
    iter k 436858642 ≠ iter k 3931727777 ∧
    iter k 873033490 ≠ iter k 7857301409 ∧
    iter k 1746562834 ≠ iter k 15719065505 ∧
    iter k 55884148498 ≠ iter k 502957336481 ∧
    iter k 223526285074 ≠ iter k 2011736565665 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ740
