set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 171.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 171, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 171 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 171.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ171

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










/-- Cell 0 at j = 171: u = 0 + 171*2 = 342, B = 197074, arrivals 151/81. -/
theorem cell0_arrivals :
    iter 151 197074 = 1 ∧ iter 81 1773665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197074 ↔ P 1773665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 150, value 2. -/
theorem cell0_meet : iter 150 197074 = iter 150 1773665 := by
  decide +kernel
/-- Cell 1 at j = 171: u = 1 + 171*4 = 685, B = 394642, arrivals 106/60. -/
theorem cell1_arrivals :
    iter 106 394642 = 1 ∧ iter 60 3551777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394642 ↔ P 3551777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 105, value 2. -/
theorem cell1_meet : iter 105 394642 = iter 105 3551777 := by
  decide +kernel
/-- Cell 2 at j = 171: u = 7 + 171*8 = 1375, B = 792082, arrivals 69/69. -/
theorem cell2_arrivals :
    iter 69 792082 = 1 ∧ iter 69 7128737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792082 ↔ P 7128737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 21, value 66908. -/
theorem cell2_meet : iter 21 792082 = iter 21 7128737 := by
  decide +kernel
/-- Cell 3 at j = 171: u = 11 + 171*16 = 2747, B = 1582354, arrivals 127/116. -/
theorem cell3_arrivals :
    iter 127 1582354 = 1 ∧ iter 116 14241185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1582354 ↔ P 14241185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1582354 ≠ iter k 14241185 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 171: u = 19 + 171*32 = 5491, B = 3162898, arrivals 74/117. -/
theorem cell4_arrivals :
    iter 74 3162898 = 1 ∧ iter 117 28466081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3162898 ↔ P 28466081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3162898 ≠ iter k 28466081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 171: u = 3 + 171*64 = 10947, B = 6305554, arrivals 102/186. -/
theorem cell5_arrivals :
    iter 102 6305554 = 1 ∧ iter 186 56749985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6305554 ↔ P 56749985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 185, value 2. -/
theorem cell5_meet : iter 185 6305554 = iter 185 56749985 := by
  decide +kernel
/-- Cell 6 at j = 171: u = 99 + 171*128 = 21987, B = 12664594, arrivals 87/119. -/
theorem cell6_arrivals :
    iter 87 12664594 = 1 ∧ iter 119 113981345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12664594 ↔ P 113981345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 118, value 2. -/
theorem cell6_meet : iter 118 12664594 = iter 118 113981345 := by
  decide +kernel
/-- Cell 7 at j = 171: u = 35 + 171*256 = 43811, B = 25235218, arrivals 177/177. -/
theorem cell7_arrivals :
    iter 177 25235218 = 1 ∧ iter 177 227116961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25235218 ↔ P 227116961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 12789758. -/
theorem cell7_meet : iter 20 25235218 = iter 20 227116961 := by
  decide +kernel
/-- Cell 8 at j = 171: u = 419 + 171*512 = 87971, B = 50671378, arrivals 121/121. -/
theorem cell8_arrivals :
    iter 121 50671378 = 1 ∧ iter 121 456042401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50671378 ↔ P 456042401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 64, value 45812. -/
theorem cell8_meet : iter 64 50671378 = iter 64 456042401 := by
  decide +kernel
/-- Cell 9 at j = 171: u = 675 + 171*1024 = 175779, B = 101248786, arrivals 106/179. -/
theorem cell9_arrivals :
    iter 106 101248786 = 1 ∧ iter 179 911239073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101248786 ↔ P 911239073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 101248786 ≠ iter k 911239073 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 171: u = 163 + 171*2048 = 350371, B = 201813778, arrivals 91/172. -/
theorem cell10_arrivals :
    iter 91 201813778 = 1 ∧ iter 172 1816324001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201813778 ↔ P 1816324001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 201813778 ≠ iter k 1816324001 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 171: u = 1187 + 171*4096 = 701603, B = 404123410, arrivals 108/108. -/
theorem cell11_arrivals :
    iter 108 404123410 = 1 ∧ iter 108 3637110689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404123410 ↔ P 3637110689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 50, value 304121. -/
theorem cell11_meet : iter 50 404123410 = iter 50 3637110689 := by
  decide +kernel
/-- Cell 12 at j = 171: u = 7331 + 171*8192 = 1408163, B = 811101970, arrivals 220/125. -/
theorem cell12_arrivals :
    iter 220 811101970 = 1 ∧ iter 125 7299917729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811101970 ↔ P 7299917729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 811101970 ≠ iter k 7299917729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 171: u = 3235 + 171*16384 = 2804899, B = 1615621906, arrivals 137/137. -/
theorem cell13_arrivals :
    iter 137 1615621906 = 1 ∧ iter 137 14540597153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1615621906 ↔ P 14540597153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 90, value 104105. -/
theorem cell13_meet : iter 90 1615621906 = iter 90 14540597153 := by
  decide +kernel
/-- Cell 14 at j = 171: u = 11427 + 171*32768 = 5614755, B = 3234098962, arrivals 95/203. -/
theorem cell14_arrivals :
    iter 95 3234098962 = 1 ∧ iter 203 29106890657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3234098962 ↔ P 29106890657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 202, value 2. -/
theorem cell14_meet : iter 202 3234098962 = iter 202 29106890657 := by
  decide +kernel
/-- Cell 16 at j = 171: u = 27811 + 171*131072 = 22441123, B = 12926086930, arrivals 97/97. -/
theorem cell16_arrivals :
    iter 97 12926086930 = 1 ∧ iter 97 116334782369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12926086930 ↔ P 116334782369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 5398040. -/
theorem cell16_meet : iter 35 12926086930 = iter 35 116334782369 := by
  decide +kernel
/-- Cell 17 at j = 171: u = 224419 + 171*262144 = 45051043, B = 25949400850, arrivals 98/187. -/
theorem cell17_arrivals :
    iter 98 25949400850 = 1 ∧ iter 187 233544607649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25949400850 ↔ P 233544607649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 25949400850 ≠ iter k 233544607649 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 171: u = 93347 + 171*524288 = 89746595, B = 51694038802, arrivals 99/207. -/
theorem cell18_arrivals :
    iter 99 51694038802 = 1 ∧ iter 207 465246349217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51694038802 ↔ P 465246349217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 206, value 2. -/
theorem cell18_meet : iter 206 51694038802 = iter 206 465246349217 := by
  decide +kernel
/-- Cell 28 at j = 171: u = 409824419 + 171*452984832 = 77870230691, B = 44853252878098, arrivals 212/174. -/
theorem cell28_arrivals :
    iter 212 44853252878098 = 1 ∧ iter 174 403679275902881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44853252878098 ↔ P 403679275902881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 211, value 2. -/
theorem cell28_meet : iter 211 44853252878098 = iter 211 403679275902881 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 171: [3, 4, 9, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1582354 ≠ iter k 14241185 ∧
    iter k 3162898 ≠ iter k 28466081 ∧
    iter k 101248786 ≠ iter k 911239073 ∧
    iter k 201813778 ≠ iter k 1816324001 ∧
    iter k 811101970 ≠ iter k 7299917729 ∧
    iter k 25949400850 ≠ iter k 233544607649 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ171
