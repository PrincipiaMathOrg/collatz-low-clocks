set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3176.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3176, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3176 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3176.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3176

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










/-- Cell 0 at j = 3176: u = 0 + 3176*2 = 6352, B = 3658834, arrivals 68/152. -/
theorem cell0_arrivals :
    iter 68 3658834 = 1 ∧ iter 152 32929505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3658834 ↔ P 32929505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 3658834 = iter 151 32929505 := by
  decide +kernel
/-- Cell 1 at j = 3176: u = 1 + 3176*4 = 12705, B = 7318162, arrivals 134/134. -/
theorem cell1_arrivals :
    iter 134 7318162 = 1 ∧ iter 134 65863457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7318162 ↔ P 65863457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 412112. -/
theorem cell1_meet : iter 20 7318162 = iter 20 65863457 := by
  decide +kernel
/-- Cell 2 at j = 3176: u = 7 + 3176*8 = 25415, B = 14639122, arrivals 154/162. -/
theorem cell2_arrivals :
    iter 154 14639122 = 1 ∧ iter 162 131752097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14639122 ↔ P 131752097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 14639122 = iter 161 131752097 := by
  decide +kernel
/-- Cell 3 at j = 3176: u = 11 + 3176*16 = 50827, B = 29276434, arrivals 98/155. -/
theorem cell3_arrivals :
    iter 98 29276434 = 1 ∧ iter 155 263487905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29276434 ↔ P 263487905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29276434 ≠ iter k 263487905 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3176: u = 19 + 3176*32 = 101651, B = 58551058, arrivals 118/213. -/
theorem cell4_arrivals :
    iter 118 58551058 = 1 ∧ iter 213 526959521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58551058 ↔ P 526959521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58551058 ≠ iter k 526959521 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3176: u = 3 + 3176*64 = 203267, B = 117081874, arrivals 184/241. -/
theorem cell5_arrivals :
    iter 184 117081874 = 1 ∧ iter 241 1053736865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117081874 ↔ P 1053736865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 117081874 ≠ iter k 1053736865 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3176: u = 99 + 3176*128 = 406627, B = 234217234, arrivals 158/101. -/
theorem cell6_arrivals :
    iter 158 234217234 = 1 ∧ iter 101 2107955105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234217234 ↔ P 2107955105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 234217234 ≠ iter k 2107955105 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3176: u = 35 + 3176*256 = 813091, B = 468340498, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 468340498 = 1 ∧ iter 105 4215064481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468340498 ↔ P 4215064481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46886933. -/
theorem cell7_meet : iter 16 468340498 = iter 16 4215064481 := by
  decide +kernel
/-- Cell 8 at j = 3176: u = 419 + 3176*512 = 1626531, B = 936881938, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 936881938 = 1 ∧ iter 160 8431937441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 936881938 ↔ P 8431937441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 70345487. -/
theorem cell8_meet : iter 18 936881938 = iter 18 8431937441 := by
  decide +kernel
/-- Cell 9 at j = 3176: u = 675 + 3176*1024 = 3252899, B = 1873669906, arrivals 161/104. -/
theorem cell9_arrivals :
    iter 161 1873669906 = 1 ∧ iter 104 16863029153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1873669906 ↔ P 16863029153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1873669906 ≠ iter k 16863029153 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3176: u = 163 + 3176*2048 = 6504611, B = 3746656018, arrivals 181/254. -/
theorem cell10_arrivals :
    iter 181 3746656018 = 1 ∧ iter 254 33719904161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3746656018 ↔ P 33719904161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3746656018 ≠ iter k 33719904161 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3176: u = 1187 + 3176*4096 = 13010083, B = 7493807890, arrivals 220/152. -/
theorem cell11_arrivals :
    iter 220 7493807890 = 1 ∧ iter 152 67444271009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7493807890 ↔ P 67444271009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 219, value 2. -/
theorem cell11_meet : iter 219 7493807890 = iter 219 67444271009 := by
  decide +kernel
/-- Cell 12 at j = 3176: u = 7331 + 3176*8192 = 26025123, B = 14990470930, arrivals 145/164. -/
theorem cell12_arrivals :
    iter 145 14990470930 = 1 ∧ iter 164 134914238369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14990470930 ↔ P 134914238369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14990470930 ≠ iter k 134914238369 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3176: u = 3235 + 3176*16384 = 52038819, B = 29974359826, arrivals 184/241. -/
theorem cell13_arrivals :
    iter 184 29974359826 = 1 ∧ iter 241 269769238433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29974359826 ↔ P 269769238433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29974359826 ≠ iter k 269769238433 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3176: u = 11427 + 3176*32768 = 104082595, B = 59951574802, arrivals 296/296. -/
theorem cell14_arrivals :
    iter 296 59951574802 = 1 ∧ iter 296 539564173217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59951574802 ↔ P 539564173217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 133526756. -/
theorem cell14_meet : iter 31 59951574802 = iter 31 539564173217 := by
  decide +kernel
/-- Cell 16 at j = 3176: u = 27811 + 3176*131072 = 416312483, B = 239795990290, arrivals 111/176. -/
theorem cell16_arrivals :
    iter 111 239795990290 = 1 ∧ iter 176 2158163912609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239795990290 ↔ P 2158163912609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 239795990290 ≠ iter k 2158163912609 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3176: u = 224419 + 3176*262144 = 832793763, B = 479689207570, arrivals 131/177. -/
theorem cell17_arrivals :
    iter 131 479689207570 = 1 ∧ iter 177 4317202868129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479689207570 ↔ P 4317202868129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 176, value 2. -/
theorem cell17_meet : iter 176 479689207570 = iter 176 4317202868129 := by
  decide +kernel
/-- Cell 18 at j = 3176: u = 93347 + 3176*524288 = 1665232035, B = 959173652242, arrivals 113/113. -/
theorem cell18_arrivals :
    iter 113 959173652242 = 1 ∧ iter 113 8632562870177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959173652242 ↔ P 8632562870177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 37, value 300419057. -/
theorem cell18_meet : iter 37 959173652242 = iter 37 8632562870177 := by
  decide +kernel
/-- Cell 28 at j = 3176: u = 409824419 + 3176*452984832 = 1439089650851, B = 828915638890258, arrivals 202/118. -/
theorem cell28_arrivals :
    iter 202 828915638890258 = 1 ∧ iter 118 7460240750012321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828915638890258 ↔ P 7460240750012321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 201, value 2. -/
theorem cell28_meet : iter 201 828915638890258 = iter 201 7460240750012321 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3176: [3, 4, 5, 6, 9, 10, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 29276434 ≠ iter k 263487905 ∧
    iter k 58551058 ≠ iter k 526959521 ∧
    iter k 117081874 ≠ iter k 1053736865 ∧
    iter k 234217234 ≠ iter k 2107955105 ∧
    iter k 1873669906 ≠ iter k 16863029153 ∧
    iter k 3746656018 ≠ iter k 33719904161 ∧
    iter k 14990470930 ≠ iter k 134914238369 ∧
    iter k 29974359826 ≠ iter k 269769238433 ∧
    iter k 239795990290 ≠ iter k 2158163912609 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3176
