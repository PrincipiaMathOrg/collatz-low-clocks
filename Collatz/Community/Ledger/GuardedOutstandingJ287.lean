set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 287.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 287, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 287 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 287.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ287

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










/-- Cell 0 at j = 287: u = 0 + 287*2 = 574, B = 330706, arrivals 82/139. -/
theorem cell0_arrivals :
    iter 82 330706 = 1 ∧ iter 139 2976353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330706 ↔ P 2976353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 330706 ≠ iter k 2976353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 287: u = 1 + 287*4 = 1149, B = 661906, arrivals 102/83. -/
theorem cell1_arrivals :
    iter 102 661906 = 1 ∧ iter 83 5957153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 661906 ↔ P 5957153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 661906 ≠ iter k 5957153 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 287: u = 7 + 287*8 = 2303, B = 1326610, arrivals 111/111. -/
theorem cell2_arrivals :
    iter 111 1326610 = 1 ∧ iter 111 11939489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1326610 ↔ P 11939489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 74, value 7688. -/
theorem cell2_meet : iter 74 1326610 = iter 74 11939489 := by
  decide +kernel
/-- Cell 3 at j = 287: u = 11 + 287*16 = 4603, B = 2651410, arrivals 112/104. -/
theorem cell3_arrivals :
    iter 112 2651410 = 1 ∧ iter 104 23862689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2651410 ↔ P 23862689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 111, value 2. -/
theorem cell3_meet : iter 111 2651410 = iter 111 23862689 := by
  decide +kernel
/-- Cell 4 at j = 287: u = 19 + 287*32 = 9203, B = 5301010, arrivals 105/151. -/
theorem cell4_arrivals :
    iter 105 5301010 = 1 ∧ iter 151 47709089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5301010 ↔ P 47709089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 5301010 = iter 150 47709089 := by
  decide +kernel
/-- Cell 5 at j = 287: u = 3 + 287*64 = 18371, B = 10581778, arrivals 144/87. -/
theorem cell5_arrivals :
    iter 144 10581778 = 1 ∧ iter 87 95236001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10581778 ↔ P 95236001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 10581778 ≠ iter k 95236001 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 287: u = 99 + 287*128 = 36835, B = 21217042, arrivals 145/88. -/
theorem cell6_arrivals :
    iter 145 21217042 = 1 ∧ iter 88 190953377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21217042 ↔ P 190953377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 21217042 ≠ iter k 190953377 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 287: u = 35 + 287*256 = 73507, B = 42340114, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 42340114 = 1 ∧ iter 116 381061025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42340114 ↔ P 381061025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 9537284. -/
theorem cell7_meet : iter 18 42340114 = iter 18 381061025 := by
  decide +kernel
/-- Cell 8 at j = 287: u = 419 + 287*512 = 147363, B = 84881170, arrivals 101/174. -/
theorem cell8_arrivals :
    iter 101 84881170 = 1 ∧ iter 174 763930529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84881170 ↔ P 763930529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 84881170 ≠ iter k 763930529 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 287: u = 675 + 287*1024 = 294563, B = 169668370, arrivals 110/194. -/
theorem cell9_arrivals :
    iter 110 169668370 = 1 ∧ iter 194 1527015329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169668370 ↔ P 1527015329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 193, value 2. -/
theorem cell9_meet : iter 193 169668370 = iter 193 1527015329 := by
  decide +kernel
/-- Cell 10 at j = 287: u = 163 + 287*2048 = 587939, B = 338652946, arrivals 92/106. -/
theorem cell10_arrivals :
    iter 92 338652946 = 1 ∧ iter 106 3047876513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338652946 ↔ P 3047876513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 105, value 2. -/
theorem cell10_meet : iter 105 338652946 = iter 105 3047876513 := by
  decide +kernel
/-- Cell 11 at j = 287: u = 1187 + 287*4096 = 1176739, B = 677801746, arrivals 123/93. -/
theorem cell11_arrivals :
    iter 123 677801746 = 1 ∧ iter 93 6100215713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 677801746 ↔ P 6100215713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 122, value 2. -/
theorem cell11_meet : iter 122 677801746 = iter 122 6100215713 := by
  decide +kernel
/-- Cell 12 at j = 287: u = 7331 + 287*8192 = 2358435, B = 1358458642, arrivals 121/197. -/
theorem cell12_arrivals :
    iter 121 1358458642 = 1 ∧ iter 197 12226127777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1358458642 ↔ P 12226127777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 1358458642 = iter 196 12226127777 := by
  decide +kernel
/-- Cell 13 at j = 287: u = 3235 + 287*16384 = 4705443, B = 2710335250, arrivals 217/198. -/
theorem cell13_arrivals :
    iter 217 2710335250 = 1 ∧ iter 198 24393017249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2710335250 ↔ P 24393017249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2710335250 ≠ iter k 24393017249 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 287: u = 11427 + 287*32768 = 9415843, B = 5423525650, arrivals 172/191. -/
theorem cell14_arrivals :
    iter 172 5423525650 = 1 ∧ iter 191 48811730849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5423525650 ↔ P 48811730849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5423525650 ≠ iter k 48811730849 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 287: u = 27811 + 287*131072 = 37645475, B = 21683793682, arrivals 98/128. -/
theorem cell16_arrivals :
    iter 98 21683793682 = 1 ∧ iter 128 195154143137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21683793682 ↔ P 195154143137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 127, value 2. -/
theorem cell16_meet : iter 127 21683793682 = iter 127 195154143137 := by
  decide +kernel
/-- Cell 17 at j = 287: u = 224419 + 287*262144 = 75459747, B = 43464814354, arrivals 99/202. -/
theorem cell17_arrivals :
    iter 99 43464814354 = 1 ∧ iter 202 391183329185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43464814354 ↔ P 391183329185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 43464814354 ≠ iter k 391183329185 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 287: u = 93347 + 287*524288 = 150564003, B = 86724865810, arrivals 127/146. -/
theorem cell18_arrivals :
    iter 127 86724865810 = 1 ∧ iter 146 780523792289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86724865810 ↔ P 780523792289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 86724865810 ≠ iter k 780523792289 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 287: u = 409824419 + 287*452984832 = 130416471203, B = 75119887413010, arrivals 189/162. -/
theorem cell28_arrivals :
    iter 189 75119887413010 = 1 ∧ iter 162 676078986717089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75119887413010 ↔ P 676078986717089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 75119887413010 ≠ iter k 676078986717089 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 287: [0, 1, 5, 6, 8, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 330706 ≠ iter k 2976353 ∧
    iter k 661906 ≠ iter k 5957153 ∧
    iter k 10581778 ≠ iter k 95236001 ∧
    iter k 21217042 ≠ iter k 190953377 ∧
    iter k 84881170 ≠ iter k 763930529 ∧
    iter k 2710335250 ≠ iter k 24393017249 ∧
    iter k 5423525650 ≠ iter k 48811730849 ∧
    iter k 43464814354 ≠ iter k 391183329185 ∧
    iter k 86724865810 ≠ iter k 780523792289 ∧
    iter k 75119887413010 ≠ iter k 676078986717089 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ287
