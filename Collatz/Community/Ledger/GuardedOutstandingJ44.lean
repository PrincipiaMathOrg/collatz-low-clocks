set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 44.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 44, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 44 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 44.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ44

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










/-- Cell 0 at j = 44: u = 0 + 44*2 = 88, B = 50770, arrivals 73/157. -/
theorem cell0_arrivals :
    iter 73 50770 = 1 ∧ iter 157 456929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50770 ↔ P 456929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 50770 = iter 156 456929 := by
  decide +kernel
/-- Cell 1 at j = 44: u = 1 + 44*4 = 177, B = 102034, arrivals 58/74. -/
theorem cell1_arrivals :
    iter 58 102034 = 1 ∧ iter 74 918305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102034 ↔ P 918305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 73, value 2. -/
theorem cell1_meet : iter 73 102034 = iter 73 918305 := by
  decide +kernel
/-- Cell 2 at j = 44: u = 7 + 44*8 = 359, B = 206866, arrivals 59/121. -/
theorem cell2_arrivals :
    iter 59 206866 = 1 ∧ iter 121 1861793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206866 ↔ P 1861793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 120, value 2. -/
theorem cell2_meet : iter 120 206866 = iter 120 1861793 := by
  decide +kernel
/-- Cell 3 at j = 44: u = 11 + 44*16 = 715, B = 411922, arrivals 152/141. -/
theorem cell3_arrivals :
    iter 152 411922 = 1 ∧ iter 141 3707297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411922 ↔ P 3707297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 411922 ≠ iter k 3707297 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 44: u = 19 + 44*32 = 1427, B = 822034, arrivals 199/134. -/
theorem cell4_arrivals :
    iter 199 822034 = 1 ∧ iter 134 7398305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822034 ↔ P 7398305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 822034 ≠ iter k 7398305 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 44: u = 3 + 44*64 = 2819, B = 1623826, arrivals 81/135. -/
theorem cell5_arrivals :
    iter 81 1623826 = 1 ∧ iter 135 14614433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1623826 ↔ P 14614433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 1623826 = iter 134 14614433 := by
  decide +kernel
/-- Cell 6 at j = 44: u = 99 + 44*128 = 5731, B = 3301138, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 3301138 = 1 ∧ iter 117 29710241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3301138 ↔ P 29710241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 278849. -/
theorem cell6_meet : iter 21 3301138 = iter 21 29710241 := by
  decide +kernel
/-- Cell 7 at j = 44: u = 35 + 44*256 = 11299, B = 6508306, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 6508306 = 1 ∧ iter 80 58574753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6508306 ↔ P 58574753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 651566. -/
theorem cell7_meet : iter 16 6508306 = iter 16 58574753 := by
  decide +kernel
/-- Cell 8 at j = 44: u = 419 + 44*512 = 22947, B = 13217554, arrivals 111/119. -/
theorem cell8_arrivals :
    iter 111 13217554 = 1 ∧ iter 119 118957985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13217554 ↔ P 118957985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 118, value 2. -/
theorem cell8_meet : iter 118 13217554 = iter 118 118957985 := by
  decide +kernel
/-- Cell 9 at j = 44: u = 675 + 44*1024 = 45731, B = 26341138, arrivals 158/158. -/
theorem cell9_arrivals :
    iter 158 26341138 = 1 ∧ iter 158 237070241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26341138 ↔ P 237070241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 65, value 11909. -/
theorem cell9_meet : iter 65 26341138 = iter 65 237070241 := by
  decide +kernel
/-- Cell 10 at j = 44: u = 163 + 44*2048 = 90275, B = 51998482, arrivals 75/105. -/
theorem cell10_arrivals :
    iter 75 51998482 = 1 ∧ iter 105 467986337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51998482 ↔ P 467986337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 104, value 2. -/
theorem cell10_meet : iter 104 51998482 = iter 104 467986337 := by
  decide +kernel
/-- Cell 11 at j = 44: u = 1187 + 44*4096 = 181411, B = 104492818, arrivals 217/122. -/
theorem cell11_arrivals :
    iter 217 104492818 = 1 ∧ iter 122 940435361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104492818 ↔ P 940435361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 104492818 ≠ iter k 940435361 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 44: u = 7331 + 44*8192 = 367779, B = 211840786, arrivals 131/104. -/
theorem cell12_arrivals :
    iter 131 211840786 = 1 ∧ iter 104 1906567073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211840786 ↔ P 1906567073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 211840786 ≠ iter k 1906567073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 44: u = 3235 + 44*16384 = 724131, B = 417099538, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 417099538 = 1 ∧ iter 162 3753895841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417099538 ↔ P 3753895841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 156, value 20. -/
theorem cell13_meet : iter 156 417099538 = iter 156 3753895841 := by
  decide +kernel
/-- Cell 14 at j = 44: u = 11427 + 44*32768 = 1453219, B = 837054226, arrivals 209/209. -/
theorem cell14_arrivals :
    iter 209 837054226 = 1 ∧ iter 209 7533488033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 837054226 ↔ P 7533488033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 9438140. -/
theorem cell14_meet : iter 35 837054226 = iter 35 7533488033 := by
  decide +kernel
/-- Cell 16 at j = 44: u = 27811 + 44*131072 = 5794979, B = 3337907986, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 3337907986 = 1 ∧ iter 154 30041171873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3337907986 ↔ P 30041171873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 112, value 1010. -/
theorem cell16_meet : iter 112 3337907986 = iter 112 30041171873 := by
  decide +kernel
/-- Cell 17 at j = 44: u = 224419 + 44*262144 = 11758755, B = 6773042962, arrivals 112/185. -/
theorem cell17_arrivals :
    iter 112 6773042962 = 1 ∧ iter 185 60957386657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6773042962 ↔ P 60957386657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 6773042962 ≠ iter k 60957386657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 44: u = 93347 + 44*524288 = 23162019, B = 13341323026, arrivals 213/232. -/
theorem cell18_arrivals :
    iter 213 13341323026 = 1 ∧ iter 232 120071907233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13341323026 ↔ P 120071907233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 13341323026 ≠ iter k 120071907233 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 44: u = 409824419 + 44*452984832 = 20341157027, B = 11716506447634, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 11716506447634 = 1 ∧ iter 264 105448558028705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11716506447634 ↔ P 105448558028705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 734765024. -/
theorem cell28_meet : iter 52 11716506447634 = iter 52 105448558028705 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 44: [3, 4, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 411922 ≠ iter k 3707297 ∧
    iter k 822034 ≠ iter k 7398305 ∧
    iter k 104492818 ≠ iter k 940435361 ∧
    iter k 211840786 ≠ iter k 1906567073 ∧
    iter k 6773042962 ≠ iter k 60957386657 ∧
    iter k 13341323026 ≠ iter k 120071907233 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ44
