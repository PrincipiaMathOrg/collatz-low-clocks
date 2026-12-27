set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2552.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2552, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2552 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2552.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2552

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










/-- Cell 0 at j = 2552: u = 0 + 2552*2 = 5104, B = 2939986, arrivals 120/82. -/
theorem cell0_arrivals :
    iter 120 2939986 = 1 ∧ iter 82 26459873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2939986 ↔ P 26459873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2. -/
theorem cell0_meet : iter 119 2939986 = iter 119 26459873 := by
  decide +kernel
/-- Cell 1 at j = 2552: u = 1 + 2552*4 = 10209, B = 5880466, arrivals 159/140. -/
theorem cell1_arrivals :
    iter 159 5880466 = 1 ∧ iter 140 52924193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5880466 ↔ P 52924193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5880466 ≠ iter k 52924193 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2552: u = 7 + 2552*8 = 20423, B = 11763730, arrivals 106/103. -/
theorem cell2_arrivals :
    iter 106 11763730 = 1 ∧ iter 103 105873569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11763730 ↔ P 105873569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11763730 ≠ iter k 105873569 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2552: u = 11 + 2552*16 = 40843, B = 23525650, arrivals 180/104. -/
theorem cell3_arrivals :
    iter 180 23525650 = 1 ∧ iter 104 211730849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23525650 ↔ P 211730849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 179, value 2. -/
theorem cell3_meet : iter 179 23525650 = iter 179 211730849 := by
  decide +kernel
/-- Cell 4 at j = 2552: u = 19 + 2552*32 = 81683, B = 47049490, arrivals 116/105. -/
theorem cell4_arrivals :
    iter 116 47049490 = 1 ∧ iter 105 423445409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47049490 ↔ P 423445409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47049490 ≠ iter k 423445409 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2552: u = 3 + 2552*64 = 163331, B = 94078738, arrivals 87/144. -/
theorem cell5_arrivals :
    iter 87 94078738 = 1 ∧ iter 144 846708641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94078738 ↔ P 846708641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 94078738 ≠ iter k 846708641 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2552: u = 99 + 2552*128 = 326755, B = 188210962, arrivals 107/107. -/
theorem cell6_arrivals :
    iter 107 188210962 = 1 ∧ iter 107 1693898657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188210962 ↔ P 1693898657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 62, value 25211. -/
theorem cell6_meet : iter 62 188210962 = iter 62 1693898657 := by
  decide +kernel
/-- Cell 7 at j = 2552: u = 35 + 2552*256 = 653347, B = 376327954, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 376327954 = 1 ∧ iter 108 3386951585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376327954 ↔ P 3386951585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37675289. -/
theorem cell7_meet : iter 16 376327954 = iter 16 3386951585 := by
  decide +kernel
/-- Cell 8 at j = 2552: u = 419 + 2552*512 = 1307043, B = 752856850, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 752856850 = 1 ∧ iter 128 6775711649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 752856850 ↔ P 6775711649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 56528021. -/
theorem cell8_meet : iter 18 752856850 = iter 18 6775711649 := by
  decide +kernel
/-- Cell 9 at j = 2552: u = 675 + 2552*1024 = 2613923, B = 1505619730, arrivals 121/167. -/
theorem cell9_arrivals :
    iter 121 1505619730 = 1 ∧ iter 167 13550577569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1505619730 ↔ P 13550577569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 166, value 2. -/
theorem cell9_meet : iter 166 1505619730 = iter 166 13550577569 := by
  decide +kernel
/-- Cell 10 at j = 2552: u = 163 + 2552*2048 = 5226659, B = 3010555666, arrivals 130/168. -/
theorem cell10_arrivals :
    iter 130 3010555666 = 1 ∧ iter 168 27095000993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3010555666 ↔ P 27095000993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 3010555666 = iter 167 27095000993 := by
  decide +kernel
/-- Cell 11 at j = 2552: u = 1187 + 2552*4096 = 10454179, B = 6021607186, arrivals 169/150. -/
theorem cell11_arrivals :
    iter 169 6021607186 = 1 ∧ iter 150 54194464673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6021607186 ↔ P 54194464673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6021607186 ≠ iter k 54194464673 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2552: u = 7331 + 2552*8192 = 20913315, B = 12046069522, arrivals 124/116. -/
theorem cell12_arrivals :
    iter 124 12046069522 = 1 ∧ iter 116 108414625697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12046069522 ↔ P 108414625697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 123, value 2. -/
theorem cell12_meet : iter 123 12046069522 = iter 123 108414625697 := by
  decide +kernel
/-- Cell 13 at j = 2552: u = 3235 + 2552*16384 = 41815203, B = 24085557010, arrivals 217/171. -/
theorem cell13_arrivals :
    iter 217 24085557010 = 1 ∧ iter 171 216770013089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24085557010 ↔ P 216770013089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 24085557010 = iter 216 216770013089 := by
  decide +kernel
/-- Cell 14 at j = 2552: u = 11427 + 2552*32768 = 83635363, B = 48173969170, arrivals 145/218. -/
theorem cell14_arrivals :
    iter 145 48173969170 = 1 ∧ iter 218 433565722529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48173969170 ↔ P 433565722529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48173969170 ≠ iter k 433565722529 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2552: u = 27811 + 2552*131072 = 334523555, B = 192685567762, arrivals 174/147. -/
theorem cell16_arrivals :
    iter 174 192685567762 = 1 ∧ iter 147 1734170109857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192685567762 ↔ P 1734170109857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 192685567762 ≠ iter k 1734170109857 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2552: u = 224419 + 2552*262144 = 669215907, B = 385468362514, arrivals 118/183. -/
theorem cell17_arrivals :
    iter 118 385468362514 = 1 ∧ iter 183 3469215262625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385468362514 ↔ P 3469215262625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 385468362514 ≠ iter k 3469215262625 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2552: u = 93347 + 2552*524288 = 1338076323, B = 770731962130, arrivals 119/149. -/
theorem cell18_arrivals :
    iter 119 770731962130 = 1 ∧ iter 149 6936587659169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 770731962130 ↔ P 6936587659169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 148, value 2. -/
theorem cell18_meet : iter 148 770731962130 = iter 148 6936587659169 := by
  decide +kernel
/-- Cell 28 at j = 2552: u = 409824419 + 2552*452984832 = 1156427115683, B = 666102018633490, arrivals 208/208. -/
theorem cell28_arrivals :
    iter 208 666102018633490 = 1 ∧ iter 208 5994918167701409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 666102018633490 ↔ P 5994918167701409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 95, value 447085037. -/
theorem cell28_meet : iter 95 666102018633490 = iter 95 5994918167701409 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2552: [1, 2, 4, 5, 11, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5880466 ≠ iter k 52924193 ∧
    iter k 11763730 ≠ iter k 105873569 ∧
    iter k 47049490 ≠ iter k 423445409 ∧
    iter k 94078738 ≠ iter k 846708641 ∧
    iter k 6021607186 ≠ iter k 54194464673 ∧
    iter k 48173969170 ≠ iter k 433565722529 ∧
    iter k 192685567762 ≠ iter k 1734170109857 ∧
    iter k 385468362514 ≠ iter k 3469215262625 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2552
