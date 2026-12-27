set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 675.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 675, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 675 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 675.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ675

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










/-- Cell 0 at j = 675: u = 0 + 675*2 = 1350, B = 777682, arrivals 126/126. -/
theorem cell0_arrivals :
    iter 126 777682 = 1 ∧ iter 126 6999137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777682 ↔ P 6999137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 36, value 4385. -/
theorem cell0_meet : iter 36 777682 = iter 36 6999137 := by
  decide +kernel
/-- Cell 1 at j = 675: u = 1 + 675*4 = 2701, B = 1555858, arrivals 89/127. -/
theorem cell1_arrivals :
    iter 89 1555858 = 1 ∧ iter 127 14002721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1555858 ↔ P 14002721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 126, value 2. -/
theorem cell1_meet : iter 126 1555858 = iter 126 14002721 := by
  decide +kernel
/-- Cell 2 at j = 675: u = 7 + 675*8 = 5407, B = 3114514, arrivals 147/128. -/
theorem cell2_arrivals :
    iter 147 3114514 = 1 ∧ iter 128 28030625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3114514 ↔ P 28030625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3114514 ≠ iter k 28030625 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 675: u = 11 + 675*16 = 10811, B = 6227218, arrivals 129/186. -/
theorem cell3_arrivals :
    iter 129 6227218 = 1 ∧ iter 186 56044961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6227218 ↔ P 56044961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6227218 ≠ iter k 56044961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 675: u = 19 + 675*32 = 21619, B = 12452626, arrivals 106/111. -/
theorem cell4_arrivals :
    iter 106 12452626 = 1 ∧ iter 111 112073633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12452626 ↔ P 112073633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12452626 ≠ iter k 112073633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 675: u = 3 + 675*64 = 43203, B = 24885010, arrivals 131/139. -/
theorem cell5_arrivals :
    iter 131 24885010 = 1 ∧ iter 139 223965089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24885010 ↔ P 223965089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 138, value 2. -/
theorem cell5_meet : iter 138 24885010 = iter 138 223965089 := by
  decide +kernel
/-- Cell 6 at j = 675: u = 99 + 675*128 = 86499, B = 49823506, arrivals 151/151. -/
theorem cell6_arrivals :
    iter 151 49823506 = 1 ∧ iter 151 448411553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49823506 ↔ P 448411553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 62, value 2225. -/
theorem cell6_meet : iter 62 49823506 = iter 62 448411553 := by
  decide +kernel
/-- Cell 7 at j = 675: u = 35 + 675*256 = 172835, B = 99553042, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 99553042 = 1 ∧ iter 133 895977377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99553042 ↔ P 895977377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 39, value 70157. -/
theorem cell7_meet : iter 39 99553042 = iter 39 895977377 := by
  decide +kernel
/-- Cell 8 at j = 675: u = 419 + 675*512 = 346019, B = 199307026, arrivals 134/153. -/
theorem cell8_arrivals :
    iter 134 199307026 = 1 ∧ iter 153 1793763233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199307026 ↔ P 1793763233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 199307026 ≠ iter k 1793763233 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 675: u = 675 + 675*1024 = 691875, B = 398520082, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 398520082 = 1 ∧ iter 135 3586680737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398520082 ↔ P 3586680737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 187229. -/
theorem cell9_meet : iter 38 398520082 = iter 38 3586680737 := by
  decide +kernel
/-- Cell 10 at j = 675: u = 163 + 675*2048 = 1382563, B = 796356370, arrivals 112/112. -/
theorem cell10_arrivals :
    iter 112 796356370 = 1 ∧ iter 112 7167207329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796356370 ↔ P 7167207329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 55, value 1516961. -/
theorem cell10_meet : iter 55 796356370 = iter 55 7167207329 := by
  decide +kernel
/-- Cell 11 at j = 675: u = 1187 + 675*4096 = 2765987, B = 1593208594, arrivals 129/113. -/
theorem cell11_arrivals :
    iter 129 1593208594 = 1 ∧ iter 113 14338877345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1593208594 ↔ P 14338877345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 128, value 2. -/
theorem cell11_meet : iter 128 1593208594 = iter 128 14338877345 := by
  decide +kernel
/-- Cell 12 at j = 675: u = 7331 + 675*8192 = 5536931, B = 3189272338, arrivals 114/114. -/
theorem cell12_arrivals :
    iter 114 3189272338 = 1 ∧ iter 114 28703451041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3189272338 ↔ P 28703451041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 61, value 94925. -/
theorem cell12_meet : iter 61 3189272338 = iter 61 28703451041 := by
  decide +kernel
/-- Cell 13 at j = 675: u = 3235 + 675*16384 = 11062435, B = 6371962642, arrivals 158/215. -/
theorem cell13_arrivals :
    iter 158 6371962642 = 1 ∧ iter 215 57347663777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6371962642 ↔ P 57347663777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6371962642 ≠ iter k 57347663777 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 675: u = 11427 + 675*32768 = 22129827, B = 12746780434, arrivals 205/205. -/
theorem cell14_arrivals :
    iter 205 12746780434 = 1 ∧ iter 205 114721023905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12746780434 ↔ P 114721023905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 104, value 2960165. -/
theorem cell14_meet : iter 104 12746780434 = iter 104 114721023905 := by
  decide +kernel
/-- Cell 16 at j = 675: u = 27811 + 675*131072 = 88501411, B = 50976812818, arrivals 123/123. -/
theorem cell16_arrivals :
    iter 123 50976812818 = 1 ∧ iter 123 458791315361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50976812818 ↔ P 458791315361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 151383701. -/
theorem cell16_meet : iter 29 50976812818 = iter 29 458791315361 := by
  decide +kernel
/-- Cell 17 at j = 675: u = 224419 + 675*262144 = 177171619, B = 102050852626, arrivals 181/254. -/
theorem cell17_arrivals :
    iter 181 102050852626 = 1 ∧ iter 254 918457673633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102050852626 ↔ P 918457673633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 102050852626 ≠ iter k 918457673633 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 675: u = 93347 + 675*524288 = 353987747, B = 203896942354, arrivals 125/120. -/
theorem cell18_arrivals :
    iter 125 203896942354 = 1 ∧ iter 120 1835072481185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203896942354 ↔ P 1835072481185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 203896942354 ≠ iter k 1835072481185 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 675: u = 409824419 + 675*452984832 = 306174586019, B = 176356561547026, arrivals 168/168. -/
theorem cell28_arrivals :
    iter 168 176356561547026 = 1 ∧ iter 168 1587209053923233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176356561547026 ↔ P 1587209053923233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 14746219634. -/
theorem cell28_meet : iter 50 176356561547026 = iter 50 1587209053923233 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 675: [2, 3, 4, 8, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3114514 ≠ iter k 28030625 ∧
    iter k 6227218 ≠ iter k 56044961 ∧
    iter k 12452626 ≠ iter k 112073633 ∧
    iter k 199307026 ≠ iter k 1793763233 ∧
    iter k 6371962642 ≠ iter k 57347663777 ∧
    iter k 102050852626 ≠ iter k 918457673633 ∧
    iter k 203896942354 ≠ iter k 1835072481185 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ675
