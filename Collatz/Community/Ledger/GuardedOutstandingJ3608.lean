set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3608.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3608, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3608 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3608.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3608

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










/-- Cell 0 at j = 3608: u = 0 + 3608*2 = 7216, B = 4156498, arrivals 195/106. -/
theorem cell0_arrivals :
    iter 195 4156498 = 1 ∧ iter 106 37408481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4156498 ↔ P 37408481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4156498 ≠ iter k 37408481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3608: u = 1 + 3608*4 = 14433, B = 8313490, arrivals 196/104. -/
theorem cell1_arrivals :
    iter 196 8313490 = 1 ∧ iter 104 74821409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8313490 ↔ P 74821409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 195, value 2. -/
theorem cell1_meet : iter 195 8313490 = iter 195 74821409 := by
  decide +kernel
/-- Cell 2 at j = 3608: u = 7 + 3608*8 = 28871, B = 16629778, arrivals 67/108. -/
theorem cell2_arrivals :
    iter 67 16629778 = 1 ∧ iter 108 149668001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16629778 ↔ P 149668001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16629778 ≠ iter k 149668001 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3608: u = 11 + 3608*16 = 57739, B = 33257746, arrivals 109/106. -/
theorem cell3_arrivals :
    iter 109 33257746 = 1 ∧ iter 106 299319713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33257746 ↔ P 299319713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33257746 ≠ iter k 299319713 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3608: u = 19 + 3608*32 = 115475, B = 66513682, arrivals 126/126. -/
theorem cell4_arrivals :
    iter 126 66513682 = 1 ∧ iter 126 598623137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66513682 ↔ P 598623137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 18962201. -/
theorem cell4_meet : iter 24 66513682 = iter 24 598623137 := by
  decide +kernel
/-- Cell 5 at j = 3608: u = 3 + 3608*64 = 230915, B = 133007122, arrivals 200/127. -/
theorem cell5_arrivals :
    iter 200 133007122 = 1 ∧ iter 127 1197064097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133007122 ↔ P 1197064097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 133007122 ≠ iter k 1197064097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3608: u = 99 + 3608*128 = 461923, B = 266067730, arrivals 112/128. -/
theorem cell6_arrivals :
    iter 112 266067730 = 1 ∧ iter 128 2394609569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266067730 ↔ P 2394609569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 266067730 = iter 127 2394609569 := by
  decide +kernel
/-- Cell 7 at j = 3608: u = 35 + 3608*256 = 923683, B = 532041490, arrivals 183/183. -/
theorem cell7_arrivals :
    iter 183 532041490 = 1 ∧ iter 183 4788373409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532041490 ↔ P 4788373409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53264225. -/
theorem cell7_meet : iter 16 532041490 = iter 16 4788373409 := by
  decide +kernel
/-- Cell 8 at j = 3608: u = 419 + 3608*512 = 1847715, B = 1064283922, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 1064283922 = 1 ∧ iter 114 9578555297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1064283922 ↔ P 9578555297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 79911425. -/
theorem cell8_meet : iter 18 1064283922 = iter 18 9578555297 := by
  decide +kernel
/-- Cell 9 at j = 3608: u = 675 + 3608*1024 = 3695267, B = 2128473874, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 2128473874 = 1 ∧ iter 115 19156264865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2128473874 ↔ P 19156264865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 89, value 10160. -/
theorem cell9_meet : iter 89 2128473874 = iter 89 19156264865 := by
  decide +kernel
/-- Cell 10 at j = 3608: u = 163 + 3608*2048 = 7389347, B = 4256263954, arrivals 116/151. -/
theorem cell10_arrivals :
    iter 116 4256263954 = 1 ∧ iter 151 38306375585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4256263954 ↔ P 38306375585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4256263954 ≠ iter k 38306375585 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3608: u = 1187 + 3608*4096 = 14779555, B = 8513023762, arrivals 206/206. -/
theorem cell11_arrivals :
    iter 206 8513023762 = 1 ∧ iter 206 76617213857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8513023762 ↔ P 76617213857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 4499435. -/
theorem cell11_meet : iter 41 8513023762 = iter 41 76617213857 := by
  decide +kernel
/-- Cell 12 at j = 3608: u = 7331 + 3608*8192 = 29564067, B = 17028902674, arrivals 118/207. -/
theorem cell12_arrivals :
    iter 118 17028902674 = 1 ∧ iter 207 153260124065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17028902674 ↔ P 153260124065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17028902674 ≠ iter k 153260124065 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3608: u = 3235 + 3608*16384 = 59116707, B = 34051223314, arrivals 208/154. -/
theorem cell13_arrivals :
    iter 208 34051223314 = 1 ∧ iter 154 306461009825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34051223314 ↔ P 306461009825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 34051223314 = iter 207 306461009825 := by
  decide +kernel
/-- Cell 14 at j = 3608: u = 11427 + 3608*32768 = 118238371, B = 68105301778, arrivals 209/136. -/
theorem cell14_arrivals :
    iter 209 68105301778 = 1 ∧ iter 136 612947716001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68105301778 ↔ P 612947716001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68105301778 ≠ iter k 612947716001 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3608: u = 27811 + 3608*131072 = 472935587, B = 272410898194, arrivals 206/165. -/
theorem cell16_arrivals :
    iter 206 272410898194 = 1 ∧ iter 165 2451698083745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272410898194 ↔ P 2451698083745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 272410898194 ≠ iter k 2451698083745 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3608: u = 224419 + 3608*262144 = 946039971, B = 544919023378, arrivals 212/212. -/
theorem cell17_arrivals :
    iter 212 544919023378 = 1 ∧ iter 212 4904271210401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544919023378 ↔ P 4904271210401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 20. -/
theorem cell17_meet : iter 206 544919023378 = iter 206 4904271210401 := by
  decide +kernel
/-- Cell 18 at j = 3608: u = 93347 + 3608*524288 = 1891724451, B = 1089633283858, arrivals 167/159. -/
theorem cell18_arrivals :
    iter 167 1089633283858 = 1 ∧ iter 159 9806699554721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089633283858 ↔ P 9806699554721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 1089633283858 = iter 166 9806699554721 := by
  decide +kernel
/-- Cell 28 at j = 3608: u = 409824419 + 3608*452984832 = 1634779098275, B = 941632760606482, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 941632760606482 = 1 ∧ iter 229 8474694845458337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941632760606482 ↔ P 8474694845458337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 4251717443954. -/
theorem cell28_meet : iter 49 941632760606482 = iter 49 8474694845458337 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3608: [0, 2, 3, 5, 10, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4156498 ≠ iter k 37408481 ∧
    iter k 16629778 ≠ iter k 149668001 ∧
    iter k 33257746 ≠ iter k 299319713 ∧
    iter k 133007122 ≠ iter k 1197064097 ∧
    iter k 4256263954 ≠ iter k 38306375585 ∧
    iter k 17028902674 ≠ iter k 153260124065 ∧
    iter k 68105301778 ≠ iter k 612947716001 ∧
    iter k 272410898194 ≠ iter k 2451698083745 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3608
