set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 442.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 442, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 442 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 442.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ442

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










/-- Cell 0 at j = 442: u = 0 + 442*2 = 884, B = 509266, arrivals 89/89. -/
theorem cell0_arrivals :
    iter 89 509266 = 1 ∧ iter 89 4583393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509266 ↔ P 4583393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 122501. -/
theorem cell0_meet : iter 29 509266 = iter 29 4583393 := by
  decide +kernel
/-- Cell 1 at j = 442: u = 1 + 442*4 = 1769, B = 1019026, arrivals 147/147. -/
theorem cell1_arrivals :
    iter 147 1019026 = 1 ∧ iter 147 9171233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1019026 ↔ P 9171233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 20. -/
theorem cell1_meet : iter 141 1019026 = iter 141 9171233 := by
  decide +kernel
/-- Cell 2 at j = 442: u = 7 + 442*8 = 3543, B = 2040850, arrivals 102/121. -/
theorem cell2_arrivals :
    iter 102 2040850 = 1 ∧ iter 121 18367649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2040850 ↔ P 18367649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2040850 ≠ iter k 18367649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 442: u = 11 + 442*16 = 7083, B = 4079890, arrivals 76/95. -/
theorem cell3_arrivals :
    iter 76 4079890 = 1 ∧ iter 95 36719009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4079890 ↔ P 36719009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4079890 ≠ iter k 36719009 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 442: u = 19 + 442*32 = 14163, B = 8157970, arrivals 74/77. -/
theorem cell4_arrivals :
    iter 74 8157970 = 1 ∧ iter 77 73421729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8157970 ↔ P 73421729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8157970 ≠ iter k 73421729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 442: u = 3 + 442*64 = 28291, B = 16295698, arrivals 143/78. -/
theorem cell5_arrivals :
    iter 143 16295698 = 1 ∧ iter 78 146661281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16295698 ↔ P 146661281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 16295698 ≠ iter k 146661281 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 442: u = 99 + 442*128 = 56675, B = 32644882, arrivals 152/98. -/
theorem cell6_arrivals :
    iter 152 32644882 = 1 ∧ iter 98 293803937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32644882 ↔ P 293803937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 32644882 = iter 151 293803937 := by
  decide +kernel
/-- Cell 7 at j = 442: u = 35 + 442*256 = 113187, B = 65195794, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 65195794 = 1 ∧ iter 96 586762145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65195794 ↔ P 586762145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 72, value 692. -/
theorem cell7_meet : iter 72 65195794 = iter 72 586762145 := by
  decide +kernel
/-- Cell 8 at j = 442: u = 419 + 442*512 = 226723, B = 130592530, arrivals 200/162. -/
theorem cell8_arrivals :
    iter 200 130592530 = 1 ∧ iter 162 1175332769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130592530 ↔ P 1175332769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 199, value 2. -/
theorem cell8_meet : iter 199 130592530 = iter 199 1175332769 := by
  decide +kernel
/-- Cell 9 at j = 442: u = 675 + 442*1024 = 453283, B = 261091090, arrivals 193/193. -/
theorem cell9_arrivals :
    iter 193 261091090 = 1 ∧ iter 193 2349819809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261091090 ↔ P 2349819809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 72, value 672176. -/
theorem cell9_meet : iter 72 261091090 = iter 72 2349819809 := by
  decide +kernel
/-- Cell 10 at j = 442: u = 163 + 442*2048 = 905379, B = 521498386, arrivals 99/148. -/
theorem cell10_arrivals :
    iter 99 521498386 = 1 ∧ iter 148 4693485473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521498386 ↔ P 4693485473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 521498386 ≠ iter k 4693485473 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 442: u = 1187 + 442*4096 = 1811619, B = 1043492626, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 1043492626 = 1 ∧ iter 130 9391433633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043492626 ↔ P 9391433633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 1470728. -/
theorem cell11_meet : iter 38 1043492626 = iter 38 9391433633 := by
  decide +kernel
/-- Cell 12 at j = 442: u = 7331 + 442*8192 = 3628195, B = 2089840402, arrivals 139/177. -/
theorem cell12_arrivals :
    iter 139 2089840402 = 1 ∧ iter 177 18808563617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2089840402 ↔ P 18808563617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 2089840402 = iter 176 18808563617 := by
  decide +kernel
/-- Cell 13 at j = 442: u = 3235 + 442*16384 = 7244963, B = 4173098770, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 4173098770 = 1 ∧ iter 151 37557888929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4173098770 ↔ P 37557888929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 2093627. -/
theorem cell13_meet : iter 49 4173098770 = iter 49 37557888929 := by
  decide +kernel
/-- Cell 14 at j = 442: u = 11427 + 442*32768 = 14494883, B = 8349052690, arrivals 106/160. -/
theorem cell14_arrivals :
    iter 106 8349052690 = 1 ∧ iter 160 75141474209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8349052690 ↔ P 75141474209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 159, value 2. -/
theorem cell14_meet : iter 159 8349052690 = iter 159 75141474209 := by
  decide +kernel
/-- Cell 16 at j = 442: u = 27811 + 442*131072 = 57961635, B = 33385901842, arrivals 108/208. -/
theorem cell16_arrivals :
    iter 108 33385901842 = 1 ∧ iter 208 300473116577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33385901842 ↔ P 300473116577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 207, value 2. -/
theorem cell16_meet : iter 207 33385901842 = iter 207 300473116577 := by
  decide +kernel
/-- Cell 17 at j = 442: u = 224419 + 442*262144 = 116092067, B = 66869030674, arrivals 163/144. -/
theorem cell17_arrivals :
    iter 163 66869030674 = 1 ∧ iter 144 601821276065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66869030674 ↔ P 601821276065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 66869030674 ≠ iter k 601821276065 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 442: u = 93347 + 442*524288 = 231828643, B = 133533298450, arrivals 145/145. -/
theorem cell18_arrivals :
    iter 145 133533298450 = 1 ∧ iter 145 1201799686049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133533298450 ↔ P 1201799686049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 39, value 31367585. -/
theorem cell18_meet : iter 39 133533298450 = iter 39 1201799686049 := by
  decide +kernel
/-- Cell 28 at j = 442: u = 409824419 + 442*452984832 = 200629120163, B = 115562373213970, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 115562373213970 = 1 ∧ iter 180 1040061358925729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115562373213970 ↔ P 1040061358925729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 102, value 16361372. -/
theorem cell28_meet : iter 102 115562373213970 = iter 102 1040061358925729 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 442: [2, 3, 4, 5, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2040850 ≠ iter k 18367649 ∧
    iter k 4079890 ≠ iter k 36719009 ∧
    iter k 8157970 ≠ iter k 73421729 ∧
    iter k 16295698 ≠ iter k 146661281 ∧
    iter k 521498386 ≠ iter k 4693485473 ∧
    iter k 66869030674 ≠ iter k 601821276065 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ442
