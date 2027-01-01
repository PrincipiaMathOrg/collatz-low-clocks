set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1041.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1041, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1041 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1041.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1041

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










/-- Cell 0 at j = 1041: u = 0 + 1041*2 = 2082, B = 1199314, arrivals 144/79. -/
theorem cell0_arrivals :
    iter 144 1199314 = 1 ∧ iter 79 10793825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1199314 ↔ P 10793825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1199314 ≠ iter k 10793825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1041: u = 1 + 1041*4 = 4165, B = 2399122, arrivals 64/96. -/
theorem cell1_arrivals :
    iter 64 2399122 = 1 ∧ iter 96 21592097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2399122 ↔ P 21592097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 95, value 2. -/
theorem cell1_meet : iter 95 2399122 = iter 95 21592097 := by
  decide +kernel
/-- Cell 2 at j = 1041: u = 7 + 1041*8 = 8335, B = 4801042, arrivals 108/81. -/
theorem cell2_arrivals :
    iter 108 4801042 = 1 ∧ iter 81 43209377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4801042 ↔ P 43209377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4801042 ≠ iter k 43209377 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1041: u = 11 + 1041*16 = 16667, B = 9600274, arrivals 128/109. -/
theorem cell3_arrivals :
    iter 128 9600274 = 1 ∧ iter 109 86402465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9600274 ↔ P 86402465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9600274 ≠ iter k 86402465 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1041: u = 19 + 1041*32 = 33331, B = 19198738, arrivals 110/110. -/
theorem cell4_arrivals :
    iter 110 19198738 = 1 ∧ iter 110 172788641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19198738 ↔ P 172788641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 2432585. -/
theorem cell4_meet : iter 22 19198738 = iter 22 172788641 := by
  decide +kernel
/-- Cell 5 at j = 1041: u = 3 + 1041*64 = 66627, B = 38377234, arrivals 138/100. -/
theorem cell5_arrivals :
    iter 138 38377234 = 1 ∧ iter 100 345395105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38377234 ↔ P 345395105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 38377234 = iter 137 345395105 := by
  decide +kernel
/-- Cell 6 at j = 1041: u = 99 + 1041*128 = 133347, B = 76807954, arrivals 85/85. -/
theorem cell6_arrivals :
    iter 85 76807954 = 1 ∧ iter 85 691271585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76807954 ↔ P 691271585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 67, value 965. -/
theorem cell6_meet : iter 67 76807954 = iter 67 691271585 := by
  decide +kernel
/-- Cell 7 at j = 1041: u = 35 + 1041*256 = 266531, B = 153521938, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 153521938 = 1 ∧ iter 151 1381697441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153521938 ↔ P 1381697441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 23054294. -/
theorem cell7_meet : iter 17 153521938 = iter 17 1381697441 := by
  decide +kernel
/-- Cell 8 at j = 1041: u = 419 + 1041*512 = 533411, B = 307244818, arrivals 155/122. -/
theorem cell8_arrivals :
    iter 155 307244818 = 1 ∧ iter 122 2765203361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307244818 ↔ P 2765203361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 307244818 ≠ iter k 2765203361 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1041: u = 675 + 1041*1024 = 1066659, B = 614395666, arrivals 180/123. -/
theorem cell9_arrivals :
    iter 180 614395666 = 1 ∧ iter 123 5529560993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614395666 ↔ P 5529560993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 614395666 ≠ iter k 5529560993 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1041: u = 163 + 1041*2048 = 2132131, B = 1228107538, arrivals 143/143. -/
theorem cell10_arrivals :
    iter 143 1228107538 = 1 ∧ iter 143 11052967841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1228107538 ↔ P 11052967841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 48, value 11090459. -/
theorem cell10_meet : iter 48 1228107538 = iter 48 11052967841 := by
  decide +kernel
/-- Cell 11 at j = 1041: u = 1187 + 1041*4096 = 4265123, B = 2456710930, arrivals 106/106. -/
theorem cell11_arrivals :
    iter 106 2456710930 = 1 ∧ iter 106 22110398369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2456710930 ↔ P 22110398369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 15581504. -/
theorem cell11_meet : iter 39 2456710930 = iter 39 22110398369 := by
  decide +kernel
/-- Cell 12 at j = 1041: u = 7331 + 1041*8192 = 8535203, B = 4916277010, arrivals 145/126. -/
theorem cell12_arrivals :
    iter 145 4916277010 = 1 ∧ iter 126 44246493089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4916277010 ↔ P 44246493089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4916277010 ≠ iter k 44246493089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1041: u = 3235 + 1041*16384 = 17058979, B = 9825971986, arrivals 127/176. -/
theorem cell13_arrivals :
    iter 127 9825971986 = 1 ∧ iter 176 88433747873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9825971986 ↔ P 88433747873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9825971986 ≠ iter k 88433747873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1041: u = 11427 + 1041*32768 = 34122915, B = 19654799122, arrivals 177/147. -/
theorem cell14_arrivals :
    iter 177 19654799122 = 1 ∧ iter 147 176893192097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19654799122 ↔ P 176893192097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 19654799122 = iter 176 176893192097 := by
  decide +kernel
/-- Cell 16 at j = 1041: u = 27811 + 1041*131072 = 136473763, B = 78608887570, arrivals 122/122. -/
theorem cell16_arrivals :
    iter 122 78608887570 = 1 ∧ iter 122 707479988129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78608887570 ↔ P 707479988129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 51, value 29578304. -/
theorem cell16_meet : iter 51 78608887570 = iter 51 707479988129 := by
  decide +kernel
/-- Cell 17 at j = 1041: u = 224419 + 1041*262144 = 273116323, B = 157315002130, arrivals 131/291. -/
theorem cell17_arrivals :
    iter 131 157315002130 = 1 ∧ iter 291 1415835019169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157315002130 ↔ P 1415835019169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 290, value 2. -/
theorem cell17_meet : iter 290 157315002130 = iter 290 1415835019169 := by
  decide +kernel
/-- Cell 18 at j = 1041: u = 93347 + 1041*524288 = 545877155, B = 314425241362, arrivals 151/151. -/
theorem cell18_arrivals :
    iter 151 314425241362 = 1 ∧ iter 151 2829827172257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314425241362 ↔ P 2829827172257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 110, value 42257. -/
theorem cell18_meet : iter 110 314425241362 = iter 110 2829827172257 := by
  decide +kernel
/-- Cell 28 at j = 1041: u = 409824419 + 1041*452984832 = 471967034531, B = 271853011889938, arrivals 267/267. -/
theorem cell28_arrivals :
    iter 267 271853011889938 = 1 ∧ iter 267 2446677107009441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271853011889938 ↔ P 2446677107009441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 117, value 2568836. -/
theorem cell28_meet : iter 117 271853011889938 = iter 117 2446677107009441 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1041: [0, 2, 3, 8, 9, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1199314 ≠ iter k 10793825 ∧
    iter k 4801042 ≠ iter k 43209377 ∧
    iter k 9600274 ≠ iter k 86402465 ∧
    iter k 307244818 ≠ iter k 2765203361 ∧
    iter k 614395666 ≠ iter k 5529560993 ∧
    iter k 4916277010 ≠ iter k 44246493089 ∧
    iter k 9825971986 ≠ iter k 88433747873 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1041
