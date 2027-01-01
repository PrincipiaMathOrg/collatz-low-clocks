set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3264.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3264, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3264 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3264.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3264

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










/-- Cell 0 at j = 3264: u = 0 + 3264*2 = 6528, B = 3760210, arrivals 141/179. -/
theorem cell0_arrivals :
    iter 141 3760210 = 1 ∧ iter 179 33841889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3760210 ↔ P 33841889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 178, value 2. -/
theorem cell0_meet : iter 178 3760210 = iter 178 33841889 := by
  decide +kernel
/-- Cell 1 at j = 3264: u = 1 + 3264*4 = 13057, B = 7520914, arrivals 58/123. -/
theorem cell1_arrivals :
    iter 58 7520914 = 1 ∧ iter 123 67688225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7520914 ↔ P 67688225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7520914 ≠ iter k 67688225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3264: u = 7 + 3264*8 = 26119, B = 15044626, arrivals 135/200. -/
theorem cell2_arrivals :
    iter 135 15044626 = 1 ∧ iter 200 135401633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15044626 ↔ P 135401633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15044626 ≠ iter k 135401633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3264: u = 11 + 3264*16 = 52235, B = 30087442, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 30087442 = 1 ∧ iter 125 270786977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30087442 ↔ P 270786977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 74, value 2153. -/
theorem cell3_meet : iter 74 30087442 = iter 74 270786977 := by
  decide +kernel
/-- Cell 4 at j = 3264: u = 19 + 3264*32 = 104467, B = 60173074, arrivals 137/126. -/
theorem cell4_arrivals :
    iter 137 60173074 = 1 ∧ iter 126 541557665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60173074 ↔ P 541557665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60173074 ≠ iter k 541557665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3264: u = 3 + 3264*64 = 208899, B = 120325906, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 120325906 = 1 ∧ iter 119 1082933153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120325906 ↔ P 1082933153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 13551950. -/
theorem cell5_meet : iter 19 120325906 = iter 19 1082933153 := by
  decide +kernel
/-- Cell 6 at j = 3264: u = 99 + 3264*128 = 417891, B = 240705298, arrivals 204/204. -/
theorem cell6_arrivals :
    iter 204 240705298 = 1 ∧ iter 204 2166347681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240705298 ↔ P 2166347681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 125. -/
theorem cell6_meet : iter 135 240705298 = iter 135 2166347681 := by
  decide +kernel
/-- Cell 7 at j = 3264: u = 35 + 3264*256 = 835619, B = 481316626, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 481316626 = 1 ∧ iter 129 4331849633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481316626 ↔ P 4331849633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48186011. -/
theorem cell7_meet : iter 16 481316626 = iter 16 4331849633 := by
  decide +kernel
/-- Cell 8 at j = 3264: u = 419 + 3264*512 = 1671587, B = 962834194, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 962834194 = 1 ∧ iter 130 8665507745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 962834194 ↔ P 8665507745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 72294104. -/
theorem cell8_meet : iter 18 962834194 = iter 18 8665507745 := by
  decide +kernel
/-- Cell 9 at j = 3264: u = 675 + 3264*1024 = 3343011, B = 1925574418, arrivals 85/104. -/
theorem cell9_arrivals :
    iter 85 1925574418 = 1 ∧ iter 104 17330169761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1925574418 ↔ P 17330169761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1925574418 ≠ iter k 17330169761 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3264: u = 163 + 3264*2048 = 6684835, B = 3850465042, arrivals 105/200. -/
theorem cell10_arrivals :
    iter 105 3850465042 = 1 ∧ iter 200 34654185377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3850465042 ↔ P 34654185377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3850465042 ≠ iter k 34654185377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3264: u = 1187 + 3264*4096 = 13370531, B = 7701425938, arrivals 133/125. -/
theorem cell11_arrivals :
    iter 133 7701425938 = 1 ∧ iter 125 69312833441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7701425938 ↔ P 69312833441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 132, value 2. -/
theorem cell11_meet : iter 132 7701425938 = iter 132 69312833441 := by
  decide +kernel
/-- Cell 12 at j = 3264: u = 7331 + 3264*8192 = 26746019, B = 15405707026, arrivals 134/134. -/
theorem cell12_arrivals :
    iter 134 15405707026 = 1 ∧ iter 134 138651363233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15405707026 ↔ P 138651363233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 83, value 2153. -/
theorem cell12_meet : iter 83 15405707026 = iter 83 138651363233 := by
  decide +kernel
/-- Cell 13 at j = 3264: u = 3235 + 3264*16384 = 53480611, B = 30804832018, arrivals 154/211. -/
theorem cell13_arrivals :
    iter 154 30804832018 = 1 ∧ iter 211 277243488161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30804832018 ↔ P 277243488161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30804832018 ≠ iter k 277243488161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3264: u = 11427 + 3264*32768 = 106966179, B = 61612519186, arrivals 136/204. -/
theorem cell14_arrivals :
    iter 136 61612519186 = 1 ∧ iter 204 554512672673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61612519186 ↔ P 554512672673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 61612519186 = iter 203 554512672673 := by
  decide +kernel
/-- Cell 16 at j = 3264: u = 27811 + 3264*131072 = 427846819, B = 246439767826, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 246439767826 = 1 ∧ iter 195 2217957910433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246439767826 ↔ P 2217957910433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 27475058. -/
theorem cell16_meet : iter 48 246439767826 = iter 48 2217957910433 := by
  decide +kernel
/-- Cell 17 at j = 3264: u = 224419 + 3264*262144 = 855862435, B = 492976762642, arrivals 215/215. -/
theorem cell17_arrivals :
    iter 215 492976762642 = 1 ∧ iter 215 4436790863777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492976762642 ↔ P 4436790863777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 68, value 3095045. -/
theorem cell17_meet : iter 68 492976762642 = iter 68 4436790863777 := by
  decide +kernel
/-- Cell 18 at j = 3264: u = 93347 + 3264*524288 = 1711369379, B = 985748762386, arrivals 113/262. -/
theorem cell18_arrivals :
    iter 113 985748762386 = 1 ∧ iter 262 8871738861473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985748762386 ↔ P 8871738861473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 985748762386 ≠ iter k 8871738861473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3264: u = 409824419 + 3264*452984832 = 1478952316067, B = 851876534054674, arrivals 240/213. -/
theorem cell28_arrivals :
    iter 240 851876534054674 = 1 ∧ iter 213 7666888806492065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851876534054674 ↔ P 7666888806492065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 851876534054674 ≠ iter k 7666888806492065 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3264: [1, 2, 4, 9, 10, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7520914 ≠ iter k 67688225 ∧
    iter k 15044626 ≠ iter k 135401633 ∧
    iter k 60173074 ≠ iter k 541557665 ∧
    iter k 1925574418 ≠ iter k 17330169761 ∧
    iter k 3850465042 ≠ iter k 34654185377 ∧
    iter k 30804832018 ≠ iter k 277243488161 ∧
    iter k 985748762386 ≠ iter k 8871738861473 ∧
    iter k 851876534054674 ≠ iter k 7666888806492065 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3264
