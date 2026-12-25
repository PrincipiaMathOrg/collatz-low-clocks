set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 809.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 809, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 809 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 809.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ809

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










/-- Cell 0 at j = 809: u = 0 + 809*2 = 1618, B = 932050, arrivals 93/93. -/
theorem cell0_arrivals :
    iter 93 932050 = 1 ∧ iter 93 8388449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 932050 ↔ P 8388449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 78, value 38. -/
theorem cell0_meet : iter 78 932050 = iter 78 8388449 := by
  decide +kernel
/-- Cell 1 at j = 809: u = 1 + 809*4 = 3237, B = 1864594, arrivals 94/159. -/
theorem cell1_arrivals :
    iter 94 1864594 = 1 ∧ iter 159 16781345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1864594 ↔ P 16781345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1864594 ≠ iter k 16781345 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 809: u = 7 + 809*8 = 6479, B = 3731986, arrivals 76/106. -/
theorem cell2_arrivals :
    iter 76 3731986 = 1 ∧ iter 106 33587873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3731986 ↔ P 33587873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 105, value 2. -/
theorem cell2_meet : iter 105 3731986 = iter 105 33587873 := by
  decide +kernel
/-- Cell 3 at j = 809: u = 11 + 809*16 = 12955, B = 7462162, arrivals 61/61. -/
theorem cell3_arrivals :
    iter 61 7462162 = 1 ∧ iter 61 67159457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7462162 ↔ P 67159457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 945497. -/
theorem cell3_meet : iter 22 7462162 = iter 22 67159457 := by
  decide +kernel
/-- Cell 4 at j = 809: u = 19 + 809*32 = 25907, B = 14922514, arrivals 97/97. -/
theorem cell4_arrivals :
    iter 97 14922514 = 1 ∧ iter 97 134302625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14922514 ↔ P 134302625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 1890764. -/
theorem cell4_meet : iter 22 14922514 = iter 22 134302625 := by
  decide +kernel
/-- Cell 5 at j = 809: u = 3 + 809*64 = 51779, B = 29824786, arrivals 98/182. -/
theorem cell5_arrivals :
    iter 98 29824786 = 1 ∧ iter 182 268423073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29824786 ↔ P 268423073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 181, value 2. -/
theorem cell5_meet : iter 181 29824786 = iter 181 268423073 := by
  decide +kernel
/-- Cell 6 at j = 809: u = 99 + 809*128 = 103651, B = 59703058, arrivals 99/99. -/
theorem cell6_arrivals :
    iter 99 59703058 = 1 ∧ iter 99 537327521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59703058 ↔ P 537327521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 4787039. -/
theorem cell6_meet : iter 29 59703058 = iter 29 537327521 := by
  decide +kernel
/-- Cell 7 at j = 809: u = 35 + 809*256 = 207139, B = 119312146, arrivals 176/176. -/
theorem cell7_arrivals :
    iter 176 119312146 = 1 ∧ iter 176 1073809313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119312146 ↔ P 1073809313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 17917031. -/
theorem cell7_meet : iter 17 119312146 = iter 17 1073809313 := by
  decide +kernel
/-- Cell 8 at j = 809: u = 419 + 809*512 = 414627, B = 238825234, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 238825234 = 1 ∧ iter 185 2149427105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238825234 ↔ P 2149427105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 13449089. -/
theorem cell8_meet : iter 20 238825234 = iter 20 2149427105 := by
  decide +kernel
/-- Cell 9 at j = 809: u = 675 + 809*1024 = 829091, B = 477556498, arrivals 121/121. -/
theorem cell9_arrivals :
    iter 121 477556498 = 1 ∧ iter 121 4298008481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477556498 ↔ P 4298008481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 13446443. -/
theorem cell9_meet : iter 21 477556498 = iter 21 4298008481 := by
  decide +kernel
/-- Cell 10 at j = 809: u = 163 + 809*2048 = 1656995, B = 954429202, arrivals 122/187. -/
theorem cell10_arrivals :
    iter 122 954429202 = 1 ∧ iter 187 8589862817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 954429202 ↔ P 8589862817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 954429202 ≠ iter k 8589862817 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 809: u = 1187 + 809*4096 = 3314851, B = 1909354258, arrivals 142/142. -/
theorem cell11_arrivals :
    iter 142 1909354258 = 1 ∧ iter 142 17184188321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1909354258 ↔ P 17184188321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 34020776. -/
theorem cell11_meet : iter 28 1909354258 = iter 28 17184188321 := by
  decide +kernel
/-- Cell 12 at j = 809: u = 7331 + 809*8192 = 6634659, B = 3821563666, arrivals 208/208. -/
theorem cell12_arrivals :
    iter 208 3821563666 = 1 ∧ iter 208 34394072993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3821563666 ↔ P 34394072993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 142, value 47. -/
theorem cell12_meet : iter 142 3821563666 = iter 142 34394072993 := by
  decide +kernel
/-- Cell 13 at j = 809: u = 3235 + 809*16384 = 13257891, B = 7636545298, arrivals 163/209. -/
theorem cell13_arrivals :
    iter 163 7636545298 = 1 ∧ iter 209 68728907681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7636545298 ↔ P 68728907681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 208, value 2. -/
theorem cell13_meet : iter 208 7636545298 = iter 208 68728907681 := by
  decide +kernel
/-- Cell 14 at j = 809: u = 11427 + 809*32768 = 26520739, B = 15275945746, arrivals 134/107. -/
theorem cell14_arrivals :
    iter 134 15275945746 = 1 ∧ iter 107 137483511713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15275945746 ↔ P 137483511713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15275945746 ≠ iter k 137483511713 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 809: u = 27811 + 809*131072 = 106065059, B = 61093474066, arrivals 109/166. -/
theorem cell16_arrivals :
    iter 109 61093474066 = 1 ∧ iter 166 549841266593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61093474066 ↔ P 549841266593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 61093474066 ≠ iter k 549841266593 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 809: u = 224419 + 809*262144 = 212298915, B = 122284175122, arrivals 213/213. -/
theorem cell17_arrivals :
    iter 213 122284175122 = 1 ∧ iter 213 1100557576097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122284175122 ↔ P 1100557576097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 55, value 8627267. -/
theorem cell17_meet : iter 55 122284175122 = iter 55 1100557576097 := by
  decide +kernel
/-- Cell 18 at j = 809: u = 93347 + 809*524288 = 424242339, B = 244363587346, arrivals 195/195. -/
theorem cell18_arrivals :
    iter 195 244363587346 = 1 ∧ iter 195 2199272286113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244363587346 ↔ P 2199272286113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 72, value 2588933. -/
theorem cell18_meet : iter 72 244363587346 = iter 72 2199272286113 := by
  decide +kernel
/-- Cell 28 at j = 809: u = 409824419 + 809*452984832 = 366874553507, B = 211319742820114, arrivals 257/257. -/
theorem cell28_arrivals :
    iter 257 211319742820114 = 1 ∧ iter 257 1901877685381025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211319742820114 ↔ P 1901877685381025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 66186636185. -/
theorem cell28_meet : iter 37 211319742820114 = iter 37 1901877685381025 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 809: [1, 10, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1864594 ≠ iter k 16781345 ∧
    iter k 954429202 ≠ iter k 8589862817 ∧
    iter k 15275945746 ≠ iter k 137483511713 ∧
    iter k 61093474066 ≠ iter k 549841266593 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ809
