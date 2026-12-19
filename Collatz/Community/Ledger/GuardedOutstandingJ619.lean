set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 619.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 619, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 619 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 619.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ619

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










/-- Cell 0 at j = 619: u = 0 + 619*2 = 1238, B = 713170, arrivals 110/129. -/
theorem cell0_arrivals :
    iter 110 713170 = 1 ∧ iter 129 6418529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713170 ↔ P 6418529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 713170 ≠ iter k 6418529 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 619: u = 1 + 619*4 = 2477, B = 1426834, arrivals 157/184. -/
theorem cell1_arrivals :
    iter 157 1426834 = 1 ∧ iter 184 12841505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1426834 ↔ P 12841505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1426834 ≠ iter k 12841505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 619: u = 7 + 619*8 = 4959, B = 2856466, arrivals 101/139. -/
theorem cell2_arrivals :
    iter 101 2856466 = 1 ∧ iter 139 25708193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2856466 ↔ P 25708193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 2856466 = iter 138 25708193 := by
  decide +kernel
/-- Cell 3 at j = 619: u = 11 + 619*16 = 9915, B = 5711122, arrivals 70/70. -/
theorem cell3_arrivals :
    iter 70 5711122 = 1 ∧ iter 70 51400097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5711122 ↔ P 51400097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 257582. -/
theorem cell3_meet : iter 33 5711122 = iter 33 51400097 := by
  decide +kernel
/-- Cell 4 at j = 619: u = 19 + 619*32 = 19827, B = 11420434, arrivals 87/160. -/
theorem cell4_arrivals :
    iter 87 11420434 = 1 ∧ iter 160 102783905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11420434 ↔ P 102783905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11420434 ≠ iter k 102783905 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 619: u = 3 + 619*64 = 39619, B = 22820626, arrivals 72/180. -/
theorem cell5_arrivals :
    iter 72 22820626 = 1 ∧ iter 180 205385633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22820626 ↔ P 205385633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 179, value 2. -/
theorem cell5_meet : iter 179 22820626 = iter 179 205385633 := by
  decide +kernel
/-- Cell 6 at j = 619: u = 99 + 619*128 = 79331, B = 45694738, arrivals 105/105. -/
theorem cell6_arrivals :
    iter 105 45694738 = 1 ∧ iter 105 411252641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45694738 ↔ P 411252641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 81, value 692. -/
theorem cell6_meet : iter 81 45694738 = iter 81 411252641 := by
  decide +kernel
/-- Cell 7 at j = 619: u = 35 + 619*256 = 158499, B = 91295506, arrivals 74/74. -/
theorem cell7_arrivals :
    iter 74 91295506 = 1 ∧ iter 74 821659553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91295506 ↔ P 821659553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 46270541. -/
theorem cell7_meet : iter 20 91295506 = iter 20 821659553 := by
  decide +kernel
/-- Cell 8 at j = 619: u = 419 + 619*512 = 317347, B = 182791954, arrivals 175/99. -/
theorem cell8_arrivals :
    iter 175 182791954 = 1 ∧ iter 99 1645127585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182791954 ↔ P 1645127585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 174, value 2. -/
theorem cell8_meet : iter 174 182791954 = iter 174 1645127585 := by
  decide +kernel
/-- Cell 9 at j = 619: u = 675 + 619*1024 = 634531, B = 365489938, arrivals 92/184. -/
theorem cell9_arrivals :
    iter 92 365489938 = 1 ∧ iter 184 3289409441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365489938 ↔ P 3289409441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 183, value 2. -/
theorem cell9_meet : iter 183 365489938 = iter 183 3289409441 := by
  decide +kernel
/-- Cell 10 at j = 619: u = 163 + 619*2048 = 1267875, B = 730296082, arrivals 77/166. -/
theorem cell10_arrivals :
    iter 77 730296082 = 1 ∧ iter 166 6572664737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 730296082 ↔ P 6572664737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 730296082 ≠ iter k 6572664737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 619: u = 1187 + 619*4096 = 2536611, B = 1461088018, arrivals 194/186. -/
theorem cell11_arrivals :
    iter 194 1461088018 = 1 ∧ iter 186 13149792161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1461088018 ↔ P 13149792161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 193, value 2. -/
theorem cell11_meet : iter 193 1461088018 = iter 193 13149792161 := by
  decide +kernel
/-- Cell 12 at j = 619: u = 7331 + 619*8192 = 5078179, B = 2925031186, arrivals 149/149. -/
theorem cell12_arrivals :
    iter 149 2925031186 = 1 ∧ iter 149 26325280673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2925031186 ↔ P 26325280673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 74, value 209180. -/
theorem cell12_meet : iter 74 2925031186 = iter 74 26325280673 := by
  decide +kernel
/-- Cell 13 at j = 619: u = 3235 + 619*16384 = 10144931, B = 5843480338, arrivals 177/177. -/
theorem cell13_arrivals :
    iter 177 5843480338 = 1 ∧ iter 177 52591323041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5843480338 ↔ P 52591323041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 43925132. -/
theorem cell13_meet : iter 34 5843480338 = iter 34 52591323041 := by
  decide +kernel
/-- Cell 14 at j = 619: u = 11427 + 619*32768 = 20294819, B = 11689815826, arrivals 151/151. -/
theorem cell14_arrivals :
    iter 151 11689815826 = 1 ∧ iter 151 105208342433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11689815826 ↔ P 105208342433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 37070885. -/
theorem cell14_meet : iter 40 11689815826 = iter 40 105208342433 := by
  decide +kernel
/-- Cell 16 at j = 619: u = 27811 + 619*131072 = 81161379, B = 46748954386, arrivals 256/88. -/
theorem cell16_arrivals :
    iter 256 46748954386 = 1 ∧ iter 88 420740589473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46748954386 ↔ P 420740589473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 255, value 2. -/
theorem cell16_meet : iter 255 46748954386 = iter 255 420740589473 := by
  decide +kernel
/-- Cell 17 at j = 619: u = 224419 + 619*262144 = 162491555, B = 93595135762, arrivals 173/154. -/
theorem cell17_arrivals :
    iter 173 93595135762 = 1 ∧ iter 154 842356221857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93595135762 ↔ P 842356221857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 93595135762 ≠ iter k 842356221857 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 619: u = 93347 + 619*524288 = 324627619, B = 186985508626, arrivals 147/182. -/
theorem cell18_arrivals :
    iter 147 186985508626 = 1 ∧ iter 182 1682869577633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186985508626 ↔ P 1682869577633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 186985508626 ≠ iter k 1682869577633 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 619: u = 409824419 + 619*452984832 = 280807435427, B = 161745082806034, arrivals 198/198. -/
theorem cell28_arrivals :
    iter 198 161745082806034 = 1 ∧ iter 198 1455705745254305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161745082806034 ↔ P 1455705745254305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 42743994806. -/
theorem cell28_meet : iter 42 161745082806034 = iter 42 1455705745254305 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 619: [0, 1, 4, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 713170 ≠ iter k 6418529 ∧
    iter k 1426834 ≠ iter k 12841505 ∧
    iter k 11420434 ≠ iter k 102783905 ∧
    iter k 730296082 ≠ iter k 6572664737 ∧
    iter k 93595135762 ≠ iter k 842356221857 ∧
    iter k 186985508626 ≠ iter k 1682869577633 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ619
