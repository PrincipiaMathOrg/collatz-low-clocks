set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2622.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2622, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2622 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2622.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2622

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










/-- Cell 0 at j = 2622: u = 0 + 2622*2 = 5244, B = 3020626, arrivals 63/139. -/
theorem cell0_arrivals :
    iter 63 3020626 = 1 ∧ iter 139 27185633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3020626 ↔ P 27185633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 3020626 = iter 138 27185633 := by
  decide +kernel
/-- Cell 1 at j = 2622: u = 1 + 2622*4 = 10489, B = 6041746, arrivals 121/121. -/
theorem cell1_arrivals :
    iter 121 6041746 = 1 ∧ iter 121 54375713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6041746 ↔ P 54375713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 13457. -/
theorem cell1_meet : iter 31 6041746 = iter 31 54375713 := by
  decide +kernel
/-- Cell 2 at j = 2622: u = 7 + 2622*8 = 20983, B = 12086290, arrivals 68/103. -/
theorem cell2_arrivals :
    iter 68 12086290 = 1 ∧ iter 103 108776609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12086290 ↔ P 108776609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12086290 ≠ iter k 108776609 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2622: u = 11 + 2622*16 = 41963, B = 24170770, arrivals 142/142. -/
theorem cell3_arrivals :
    iter 142 24170770 = 1 ∧ iter 142 217536929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24170770 ↔ P 217536929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 71, value 4610. -/
theorem cell3_meet : iter 71 24170770 = iter 71 217536929 := by
  decide +kernel
/-- Cell 4 at j = 2622: u = 19 + 2622*32 = 83923, B = 48339730, arrivals 143/143. -/
theorem cell4_arrivals :
    iter 143 48339730 = 1 ∧ iter 143 435057569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48339730 ↔ P 435057569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 43, value 19163. -/
theorem cell4_meet : iter 43 48339730 = iter 43 435057569 := by
  decide +kernel
/-- Cell 5 at j = 2622: u = 3 + 2622*64 = 167811, B = 96659218, arrivals 106/106. -/
theorem cell5_arrivals :
    iter 106 96659218 = 1 ∧ iter 106 869932961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96659218 ↔ P 869932961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 15500423. -/
theorem cell5_meet : iter 28 96659218 = iter 28 869932961 := by
  decide +kernel
/-- Cell 6 at j = 2622: u = 99 + 2622*128 = 335715, B = 193371922, arrivals 145/145. -/
theorem cell6_arrivals :
    iter 145 193371922 = 1 ∧ iter 145 1740347297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193371922 ↔ P 1740347297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 1722746. -/
theorem cell6_meet : iter 29 193371922 = iter 29 1740347297 := by
  decide +kernel
/-- Cell 7 at j = 2622: u = 35 + 2622*256 = 671267, B = 386649874, arrivals 146/70. -/
theorem cell7_arrivals :
    iter 146 386649874 = 1 ∧ iter 70 3479848865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386649874 ↔ P 3479848865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 145, value 2. -/
theorem cell7_meet : iter 145 386649874 = iter 145 3479848865 := by
  decide +kernel
/-- Cell 8 at j = 2622: u = 419 + 2622*512 = 1342883, B = 773500690, arrivals 212/212. -/
theorem cell8_arrivals :
    iter 212 773500690 = 1 ∧ iter 212 6961506209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773500690 ↔ P 6961506209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 87117086. -/
theorem cell8_meet : iter 19 773500690 = iter 19 6961506209 := by
  decide +kernel
/-- Cell 9 at j = 2622: u = 675 + 2622*1024 = 2685603, B = 1546907410, arrivals 148/213. -/
theorem cell9_arrivals :
    iter 148 1546907410 = 1 ∧ iter 213 13922166689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1546907410 ↔ P 13922166689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1546907410 ≠ iter k 13922166689 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2622: u = 163 + 2622*2048 = 5370019, B = 3093131026, arrivals 149/157. -/
theorem cell10_arrivals :
    iter 149 3093131026 = 1 ∧ iter 157 27838179233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3093131026 ↔ P 27838179233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 156, value 2. -/
theorem cell10_meet : iter 156 3093131026 = iter 156 27838179233 := by
  decide +kernel
/-- Cell 11 at j = 2622: u = 1187 + 2622*4096 = 10740899, B = 6186757906, arrivals 104/104. -/
theorem cell11_arrivals :
    iter 104 6186757906 = 1 ∧ iter 104 55680821153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6186757906 ↔ P 55680821153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 31003688. -/
theorem cell11_meet : iter 33 6186757906 = iter 33 55680821153 := by
  decide +kernel
/-- Cell 12 at j = 2622: u = 7331 + 2622*8192 = 21486755, B = 12376370962, arrivals 159/140. -/
theorem cell12_arrivals :
    iter 159 12376370962 = 1 ∧ iter 140 111387338657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12376370962 ↔ P 111387338657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12376370962 ≠ iter k 111387338657 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2622: u = 3235 + 2622*16384 = 42962083, B = 24746159890, arrivals 141/141. -/
theorem cell13_arrivals :
    iter 141 24746159890 = 1 ∧ iter 141 222715439009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24746159890 ↔ P 222715439009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 8838443. -/
theorem cell13_meet : iter 59 24746159890 = iter 59 222715439009 := by
  decide +kernel
/-- Cell 14 at j = 2622: u = 11427 + 2622*32768 = 85929123, B = 49495174930, arrivals 107/115. -/
theorem cell14_arrivals :
    iter 107 49495174930 = 1 ∧ iter 115 445456574369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49495174930 ↔ P 445456574369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 114, value 2. -/
theorem cell14_meet : iter 114 49495174930 = iter 114 445456574369 := by
  decide +kernel
/-- Cell 16 at j = 2622: u = 27811 + 2622*131072 = 343698595, B = 197970390802, arrivals 117/163. -/
theorem cell16_arrivals :
    iter 117 197970390802 = 1 ∧ iter 163 1781733517217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197970390802 ↔ P 1781733517217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 162, value 2. -/
theorem cell16_meet : iter 162 197970390802 = iter 162 1781733517217 := by
  decide +kernel
/-- Cell 17 at j = 2622: u = 224419 + 2622*262144 = 687565987, B = 396038008594, arrivals 145/267. -/
theorem cell17_arrivals :
    iter 145 396038008594 = 1 ∧ iter 267 3564342077345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396038008594 ↔ P 3564342077345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 266, value 2. -/
theorem cell17_meet : iter 266 396038008594 = iter 266 3564342077345 := by
  decide +kernel
/-- Cell 18 at j = 2622: u = 93347 + 2622*524288 = 1374776483, B = 791871254290, arrivals 146/184. -/
theorem cell18_arrivals :
    iter 146 791871254290 = 1 ∧ iter 184 7126841288609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 791871254290 ↔ P 7126841288609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 791871254290 = iter 183 7126841288609 := by
  decide +kernel
/-- Cell 28 at j = 2622: u = 409824419 + 2622*452984832 = 1188136053923, B = 684366367059730, arrivals 273/273. -/
theorem cell28_arrivals :
    iter 273 684366367059730 = 1 ∧ iter 273 6159297303537569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684366367059730 ↔ P 6159297303537569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 61, value 2263251413. -/
theorem cell28_meet : iter 61 684366367059730 = iter 61 6159297303537569 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2622: [2, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12086290 ≠ iter k 108776609 ∧
    iter k 1546907410 ≠ iter k 13922166689 ∧
    iter k 12376370962 ≠ iter k 111387338657 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2622
