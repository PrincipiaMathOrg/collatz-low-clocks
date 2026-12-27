set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2632.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2632, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2632 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2632.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2632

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










/-- Cell 0 at j = 2632: u = 0 + 2632*2 = 5264, B = 3032146, arrivals 120/142. -/
theorem cell0_arrivals :
    iter 120 3032146 = 1 ∧ iter 142 27289313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3032146 ↔ P 27289313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 3032146 = iter 141 27289313 := by
  decide +kernel
/-- Cell 1 at j = 2632: u = 1 + 2632*4 = 10529, B = 6064786, arrivals 64/83. -/
theorem cell1_arrivals :
    iter 64 6064786 = 1 ∧ iter 83 54583073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6064786 ↔ P 54583073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6064786 ≠ iter k 54583073 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2632: u = 7 + 2632*8 = 21063, B = 12132370, arrivals 76/95. -/
theorem cell2_arrivals :
    iter 76 12132370 = 1 ∧ iter 95 109191329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12132370 ↔ P 109191329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12132370 ≠ iter k 109191329 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2632: u = 11 + 2632*16 = 42123, B = 24262930, arrivals 96/161. -/
theorem cell3_arrivals :
    iter 96 24262930 = 1 ∧ iter 161 218366369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24262930 ↔ P 218366369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24262930 ≠ iter k 218366369 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2632: u = 19 + 2632*32 = 84243, B = 48524050, arrivals 170/170. -/
theorem cell4_arrivals :
    iter 170 48524050 = 1 ∧ iter 170 436716449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48524050 ↔ P 436716449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 50, value 109550. -/
theorem cell4_meet : iter 50 48524050 = iter 50 436716449 := by
  decide +kernel
/-- Cell 5 at j = 2632: u = 3 + 2632*64 = 168451, B = 97027858, arrivals 163/152. -/
theorem cell5_arrivals :
    iter 163 97027858 = 1 ∧ iter 152 873250721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97027858 ↔ P 873250721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 97027858 ≠ iter k 873250721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2632: u = 99 + 2632*128 = 336995, B = 194109202, arrivals 80/164. -/
theorem cell6_arrivals :
    iter 80 194109202 = 1 ∧ iter 164 1746982817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194109202 ↔ P 1746982817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 163, value 2. -/
theorem cell6_meet : iter 163 194109202 = iter 163 1746982817 := by
  decide +kernel
/-- Cell 7 at j = 2632: u = 35 + 2632*256 = 673827, B = 388124434, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 388124434 = 1 ∧ iter 135 3493119905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388124434 ↔ P 3493119905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38856269. -/
theorem cell7_meet : iter 16 388124434 = iter 16 3493119905 := by
  decide +kernel
/-- Cell 8 at j = 2632: u = 419 + 2632*512 = 1348003, B = 776449810, arrivals 193/193. -/
theorem cell8_arrivals :
    iter 193 776449810 = 1 ∧ iter 193 6988048289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 776449810 ↔ P 6988048289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 58299491. -/
theorem cell8_meet : iter 18 776449810 = iter 18 6988048289 := by
  decide +kernel
/-- Cell 9 at j = 2632: u = 675 + 2632*1024 = 2695843, B = 1552805650, arrivals 240/102. -/
theorem cell9_arrivals :
    iter 240 1552805650 = 1 ∧ iter 102 13975250849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1552805650 ↔ P 13975250849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 239, value 2. -/
theorem cell9_meet : iter 239 1552805650 = iter 239 13975250849 := by
  decide +kernel
/-- Cell 10 at j = 2632: u = 163 + 2632*2048 = 5390499, B = 3104927506, arrivals 195/152. -/
theorem cell10_arrivals :
    iter 195 3104927506 = 1 ∧ iter 152 27944347553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3104927506 ↔ P 27944347553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3104927506 ≠ iter k 27944347553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2632: u = 1187 + 2632*4096 = 10781859, B = 6210350866, arrivals 150/215. -/
theorem cell11_arrivals :
    iter 150 6210350866 = 1 ∧ iter 215 55893157793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6210350866 ↔ P 55893157793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6210350866 ≠ iter k 55893157793 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2632: u = 7331 + 2632*8192 = 21568675, B = 12423556882, arrivals 105/197. -/
theorem cell12_arrivals :
    iter 105 12423556882 = 1 ∧ iter 197 111812011937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12423556882 ↔ P 111812011937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 12423556882 = iter 196 111812011937 := by
  decide +kernel
/-- Cell 13 at j = 2632: u = 3235 + 2632*16384 = 43125923, B = 24840531730, arrivals 171/152. -/
theorem cell13_arrivals :
    iter 171 24840531730 = 1 ∧ iter 152 223564785569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24840531730 ↔ P 223564785569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24840531730 ≠ iter k 223564785569 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2632: u = 11427 + 2632*32768 = 86256803, B = 49683918610, arrivals 156/156. -/
theorem cell14_arrivals :
    iter 156 49683918610 = 1 ∧ iter 156 447155267489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49683918610 ↔ P 447155267489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 147544247. -/
theorem cell14_meet : iter 29 49683918610 = iter 29 447155267489 := by
  decide +kernel
/-- Cell 16 at j = 2632: u = 27811 + 2632*131072 = 345009315, B = 198725365522, arrivals 158/231. -/
theorem cell16_arrivals :
    iter 158 198725365522 = 1 ∧ iter 231 1788528289697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198725365522 ↔ P 1788528289697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 198725365522 ≠ iter k 1788528289697 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2632: u = 224419 + 2632*262144 = 690187427, B = 397547958034, arrivals 175/175. -/
theorem cell17_arrivals :
    iter 175 397547958034 = 1 ∧ iter 175 3577931622305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397547958034 ↔ P 3577931622305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 77, value 10661267. -/
theorem cell17_meet : iter 77 397547958034 = iter 77 3577931622305 := by
  decide +kernel
/-- Cell 18 at j = 2632: u = 93347 + 2632*524288 = 1380019363, B = 794891153170, arrivals 203/160. -/
theorem cell18_arrivals :
    iter 203 794891153170 = 1 ∧ iter 160 7154020378529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 794891153170 ↔ P 7154020378529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 794891153170 ≠ iter k 7154020378529 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2632: u = 409824419 + 2632*452984832 = 1192665902243, B = 686975559692050, arrivals 273/273. -/
theorem cell28_arrivals :
    iter 273 686975559692050 = 1 ∧ iter 273 6182780037228449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686975559692050 ↔ P 6182780037228449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 215164947818. -/
theorem cell28_meet : iter 37 686975559692050 = iter 37 6182780037228449 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2632: [1, 2, 3, 5, 10, 11, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6064786 ≠ iter k 54583073 ∧
    iter k 12132370 ≠ iter k 109191329 ∧
    iter k 24262930 ≠ iter k 218366369 ∧
    iter k 97027858 ≠ iter k 873250721 ∧
    iter k 3104927506 ≠ iter k 27944347553 ∧
    iter k 6210350866 ≠ iter k 55893157793 ∧
    iter k 24840531730 ≠ iter k 223564785569 ∧
    iter k 198725365522 ≠ iter k 1788528289697 ∧
    iter k 794891153170 ≠ iter k 7154020378529 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2632
