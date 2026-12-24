set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 965.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 965, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 965 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 965.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ965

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










/-- Cell 0 at j = 965: u = 0 + 965*2 = 1930, B = 1111762, arrivals 117/117. -/
theorem cell0_arrivals :
    iter 117 1111762 = 1 ∧ iter 117 10005857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1111762 ↔ P 10005857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 51, value 47. -/
theorem cell0_meet : iter 51 1111762 = iter 51 10005857 := by
  decide +kernel
/-- Cell 1 at j = 965: u = 1 + 965*4 = 3861, B = 2224018, arrivals 94/94. -/
theorem cell1_arrivals :
    iter 94 2224018 = 1 ∧ iter 94 20016161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2224018 ↔ P 20016161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 65, value 3017. -/
theorem cell1_meet : iter 65 2224018 = iter 65 20016161 := by
  decide +kernel
/-- Cell 2 at j = 965: u = 7 + 965*8 = 7727, B = 4450834, arrivals 81/157. -/
theorem cell2_arrivals :
    iter 81 4450834 = 1 ∧ iter 157 40057505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4450834 ↔ P 40057505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 156, value 2. -/
theorem cell2_meet : iter 156 4450834 = iter 156 40057505 := by
  decide +kernel
/-- Cell 3 at j = 965: u = 11 + 965*16 = 15451, B = 8899858, arrivals 128/82. -/
theorem cell3_arrivals :
    iter 128 8899858 = 1 ∧ iter 82 80098721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8899858 ↔ P 80098721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 8899858 = iter 127 80098721 := by
  decide +kernel
/-- Cell 4 at j = 965: u = 19 + 965*32 = 30899, B = 17797906, arrivals 129/167. -/
theorem cell4_arrivals :
    iter 129 17797906 = 1 ∧ iter 167 160181153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17797906 ↔ P 160181153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 17797906 = iter 166 160181153 := by
  decide +kernel
/-- Cell 5 at j = 965: u = 3 + 965*64 = 61763, B = 35575570, arrivals 130/168. -/
theorem cell5_arrivals :
    iter 130 35575570 = 1 ∧ iter 168 320180129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35575570 ↔ P 320180129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 35575570 = iter 167 320180129 := by
  decide +kernel
/-- Cell 6 at j = 965: u = 99 + 965*128 = 123619, B = 71204626, arrivals 99/142. -/
theorem cell6_arrivals :
    iter 99 71204626 = 1 ∧ iter 142 640841633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71204626 ↔ P 640841633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 71204626 ≠ iter k 640841633 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 965: u = 35 + 965*256 = 247075, B = 142315282, arrivals 86/162. -/
theorem cell7_arrivals :
    iter 86 142315282 = 1 ∧ iter 162 1280837537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142315282 ↔ P 1280837537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 161, value 2. -/
theorem cell7_meet : iter 161 142315282 = iter 161 1280837537 := by
  decide +kernel
/-- Cell 8 at j = 965: u = 419 + 965*512 = 494499, B = 284831506, arrivals 87/101. -/
theorem cell8_arrivals :
    iter 87 284831506 = 1 ∧ iter 101 2563483553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284831506 ↔ P 2563483553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 100, value 2. -/
theorem cell8_meet : iter 100 284831506 = iter 100 2563483553 := by
  decide +kernel
/-- Cell 9 at j = 965: u = 675 + 965*1024 = 988835, B = 569569042, arrivals 118/191. -/
theorem cell9_arrivals :
    iter 118 569569042 = 1 ∧ iter 191 5126121377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569569042 ↔ P 5126121377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 569569042 ≠ iter k 5126121377 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 965: u = 163 + 965*2048 = 1976483, B = 1138454290, arrivals 238/154. -/
theorem cell10_arrivals :
    iter 238 1138454290 = 1 ∧ iter 154 10246088609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1138454290 ↔ P 10246088609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 237, value 2. -/
theorem cell10_meet : iter 237 1138454290 = iter 237 10246088609 := by
  decide +kernel
/-- Cell 11 at j = 965: u = 1187 + 965*4096 = 3953827, B = 2277404434, arrivals 104/104. -/
theorem cell11_arrivals :
    iter 104 2277404434 = 1 ∧ iter 104 20496639905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2277404434 ↔ P 20496639905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 30434006. -/
theorem cell11_meet : iter 30 2277404434 = iter 30 20496639905 := by
  decide +kernel
/-- Cell 12 at j = 965: u = 7331 + 965*8192 = 7912611, B = 4557664018, arrivals 159/105. -/
theorem cell12_arrivals :
    iter 159 4557664018 = 1 ∧ iter 105 41018976161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4557664018 ↔ P 41018976161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 4557664018 = iter 158 41018976161 := by
  decide +kernel
/-- Cell 13 at j = 965: u = 3235 + 965*16384 = 15813795, B = 9108746002, arrivals 195/195. -/
theorem cell13_arrivals :
    iter 195 9108746002 = 1 ∧ iter 195 81978714017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9108746002 ↔ P 81978714017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 2284910. -/
theorem cell13_meet : iter 50 9108746002 = iter 50 81978714017 := by
  decide +kernel
/-- Cell 14 at j = 965: u = 11427 + 965*32768 = 31632547, B = 18220347154, arrivals 204/196. -/
theorem cell14_arrivals :
    iter 204 18220347154 = 1 ∧ iter 196 163983124385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18220347154 ↔ P 163983124385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 18220347154 = iter 203 163983124385 := by
  decide +kernel
/-- Cell 16 at j = 965: u = 27811 + 965*131072 = 126512291, B = 72871079698, arrivals 125/179. -/
theorem cell16_arrivals :
    iter 125 72871079698 = 1 ∧ iter 179 655839717281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72871079698 ↔ P 655839717281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 72871079698 = iter 178 655839717281 := by
  decide +kernel
/-- Cell 17 at j = 965: u = 224419 + 965*262144 = 253193379, B = 145839386386, arrivals 96/256. -/
theorem cell17_arrivals :
    iter 96 145839386386 = 1 ∧ iter 256 1312554477473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145839386386 ↔ P 1312554477473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 255, value 2. -/
theorem cell17_meet : iter 255 145839386386 = iter 255 1312554477473 := by
  decide +kernel
/-- Cell 18 at j = 965: u = 93347 + 965*524288 = 506031267, B = 291474009874, arrivals 219/200. -/
theorem cell18_arrivals :
    iter 219 291474009874 = 1 ∧ iter 200 2623266088865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291474009874 ↔ P 2623266088865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 291474009874 ≠ iter k 2623266088865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 965: u = 409824419 + 965*452984832 = 437540187299, B = 252023147884306, arrivals 262/262. -/
theorem cell28_arrivals :
    iter 262 252023147884306 = 1 ∧ iter 262 2268208330958753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252023147884306 ↔ P 2268208330958753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 8325195995. -/
theorem cell28_meet : iter 45 252023147884306 = iter 45 2268208330958753 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 965: [6, 9, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 71204626 ≠ iter k 640841633 ∧
    iter k 569569042 ≠ iter k 5126121377 ∧
    iter k 291474009874 ≠ iter k 2623266088865 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ965
