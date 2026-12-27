set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1187.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1187, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1187 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1187.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1187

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










/-- Cell 0 at j = 1187: u = 0 + 1187*2 = 2374, B = 1367506, arrivals 73/130. -/
theorem cell0_arrivals :
    iter 73 1367506 = 1 ∧ iter 130 12307553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1367506 ↔ P 12307553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1367506 ≠ iter k 12307553 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1187: u = 1 + 1187*4 = 4749, B = 2735506, arrivals 74/74. -/
theorem cell1_arrivals :
    iter 74 2735506 = 1 ∧ iter 74 24619553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2735506 ↔ P 24619553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 51, value 344. -/
theorem cell1_meet : iter 51 2735506 = iter 51 24619553 := by
  decide +kernel
/-- Cell 2 at j = 1187: u = 7 + 1187*8 = 9503, B = 5473810, arrivals 105/151. -/
theorem cell2_arrivals :
    iter 105 5473810 = 1 ∧ iter 151 49264289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5473810 ↔ P 49264289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 5473810 = iter 150 49264289 := by
  decide +kernel
/-- Cell 3 at j = 1187: u = 11 + 1187*16 = 19003, B = 10945810, arrivals 76/95. -/
theorem cell3_arrivals :
    iter 76 10945810 = 1 ∧ iter 95 98512289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10945810 ↔ P 98512289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10945810 ≠ iter k 98512289 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1187: u = 19 + 1187*32 = 38003, B = 21889810, arrivals 96/145. -/
theorem cell4_arrivals :
    iter 96 21889810 = 1 ∧ iter 145 197008289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21889810 ↔ P 197008289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21889810 ≠ iter k 197008289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1187: u = 3 + 1187*64 = 75971, B = 43759378, arrivals 116/146. -/
theorem cell5_arrivals :
    iter 116 43759378 = 1 ∧ iter 146 393834401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43759378 ↔ P 393834401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 43759378 = iter 145 393834401 := by
  decide +kernel
/-- Cell 6 at j = 1187: u = 99 + 1187*128 = 152035, B = 87572242, arrivals 98/128. -/
theorem cell6_arrivals :
    iter 98 87572242 = 1 ∧ iter 128 788150177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87572242 ↔ P 788150177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 87572242 = iter 127 788150177 := by
  decide +kernel
/-- Cell 7 at j = 1187: u = 35 + 1187*256 = 303907, B = 175050514, arrivals 194/129. -/
theorem cell7_arrivals :
    iter 194 175050514 = 1 ∧ iter 129 1575454625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175050514 ↔ P 1575454625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 175050514 ≠ iter k 1575454625 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1187: u = 419 + 1187*512 = 608163, B = 350301970, arrivals 81/149. -/
theorem cell8_arrivals :
    iter 81 350301970 = 1 ∧ iter 149 3152717729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350301970 ↔ P 3152717729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 148, value 2. -/
theorem cell8_meet : iter 148 350301970 = iter 148 3152717729 := by
  decide +kernel
/-- Cell 9 at j = 1187: u = 675 + 1187*1024 = 1216163, B = 700509970, arrivals 150/93. -/
theorem cell9_arrivals :
    iter 150 700509970 = 1 ∧ iter 93 6304589729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700509970 ↔ P 6304589729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 700509970 ≠ iter k 6304589729 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1187: u = 163 + 1187*2048 = 2431139, B = 1400336146, arrivals 151/151. -/
theorem cell10_arrivals :
    iter 151 1400336146 = 1 ∧ iter 151 12603025313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1400336146 ↔ P 12603025313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 47, value 2810171. -/
theorem cell10_meet : iter 47 1400336146 = iter 47 12603025313 := by
  decide +kernel
/-- Cell 11 at j = 1187: u = 1187 + 1187*4096 = 4863139, B = 2801168146, arrivals 152/190. -/
theorem cell11_arrivals :
    iter 152 2801168146 = 1 ∧ iter 190 25210513313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2801168146 ↔ P 25210513313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 2801168146 = iter 189 25210513313 := by
  decide +kernel
/-- Cell 12 at j = 1187: u = 7331 + 1187*8192 = 9731235, B = 5605191442, arrivals 226/153. -/
theorem cell12_arrivals :
    iter 226 5605191442 = 1 ∧ iter 153 50446722977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5605191442 ↔ P 50446722977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5605191442 ≠ iter k 50446722977 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1187: u = 3235 + 1187*16384 = 19451043, B = 11203800850, arrivals 162/192. -/
theorem cell13_arrivals :
    iter 162 11203800850 = 1 ∧ iter 192 100834207649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11203800850 ↔ P 100834207649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 11203800850 = iter 191 100834207649 := by
  decide +kernel
/-- Cell 14 at j = 1187: u = 11427 + 1187*32768 = 38907043, B = 22410456850, arrivals 125/155. -/
theorem cell14_arrivals :
    iter 125 22410456850 = 1 ∧ iter 155 201694111649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22410456850 ↔ P 201694111649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 154, value 2. -/
theorem cell14_meet : iter 154 22410456850 = iter 154 201694111649 := by
  decide +kernel
/-- Cell 16 at j = 1187: u = 27811 + 1187*131072 = 155610275, B = 89631518482, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 89631518482 = 1 ∧ iter 157 806683666337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89631518482 ↔ P 806683666337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 266174957. -/
theorem cell16_meet : iter 29 89631518482 = iter 29 806683666337 := by
  decide +kernel
/-- Cell 17 at j = 1187: u = 224419 + 1187*262144 = 311389347, B = 179360263954, arrivals 231/158. -/
theorem cell17_arrivals :
    iter 231 179360263954 = 1 ∧ iter 158 1614242375585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179360263954 ↔ P 1614242375585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 179360263954 ≠ iter k 1614242375585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1187: u = 93347 + 1187*524288 = 622423203, B = 358515765010, arrivals 167/270. -/
theorem cell18_arrivals :
    iter 167 358515765010 = 1 ∧ iter 270 3226641885089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358515765010 ↔ P 3226641885089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 358515765010 ≠ iter k 3226641885089 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1187: u = 409824419 + 1187*452984832 = 538102820003, B = 309947224321810, arrivals 237/137. -/
theorem cell28_arrivals :
    iter 237 309947224321810 = 1 ∧ iter 137 2789525018896289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309947224321810 ↔ P 2789525018896289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 236, value 2. -/
theorem cell28_meet : iter 236 309947224321810 = iter 236 2789525018896289 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1187: [0, 3, 4, 7, 9, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1367506 ≠ iter k 12307553 ∧
    iter k 10945810 ≠ iter k 98512289 ∧
    iter k 21889810 ≠ iter k 197008289 ∧
    iter k 175050514 ≠ iter k 1575454625 ∧
    iter k 700509970 ≠ iter k 6304589729 ∧
    iter k 5605191442 ≠ iter k 50446722977 ∧
    iter k 179360263954 ≠ iter k 1614242375585 ∧
    iter k 358515765010 ≠ iter k 3226641885089 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1187
