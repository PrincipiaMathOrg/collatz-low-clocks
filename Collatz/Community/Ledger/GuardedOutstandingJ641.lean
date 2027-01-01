set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 641.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 641, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 641 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 641.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ641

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










/-- Cell 0 at j = 641: u = 0 + 641*2 = 1282, B = 738514, arrivals 118/110. -/
theorem cell0_arrivals :
    iter 118 738514 = 1 ∧ iter 110 6646625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 738514 ↔ P 6646625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 738514 = iter 117 6646625 := by
  decide +kernel
/-- Cell 1 at j = 641: u = 1 + 641*4 = 2565, B = 1477522, arrivals 46/119. -/
theorem cell1_arrivals :
    iter 46 1477522 = 1 ∧ iter 119 13297697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1477522 ↔ P 13297697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1477522 ≠ iter k 13297697 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 641: u = 7 + 641*8 = 5135, B = 2957842, arrivals 82/185. -/
theorem cell2_arrivals :
    iter 82 2957842 = 1 ∧ iter 185 26620577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2957842 ↔ P 26620577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2957842 ≠ iter k 26620577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 641: u = 11 + 641*16 = 10267, B = 5913874, arrivals 97/97. -/
theorem cell3_arrivals :
    iter 97 5913874 = 1 ∧ iter 97 53224865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5913874 ↔ P 53224865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 69, value 1505. -/
theorem cell3_meet : iter 69 5913874 = iter 69 53224865 := by
  decide +kernel
/-- Cell 4 at j = 641: u = 19 + 641*32 = 20531, B = 11825938, arrivals 122/122. -/
theorem cell4_arrivals :
    iter 122 11825938 = 1 ∧ iter 122 106433441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11825938 ↔ P 106433441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 56, value 47. -/
theorem cell4_meet : iter 56 11825938 = iter 56 106433441 := by
  decide +kernel
/-- Cell 5 at j = 641: u = 3 + 641*64 = 41027, B = 23631634, arrivals 77/77. -/
theorem cell5_arrivals :
    iter 77 23631634 = 1 ∧ iter 77 212684705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23631634 ↔ P 212684705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 71138. -/
theorem cell5_meet : iter 48 23631634 = iter 48 212684705 := by
  decide +kernel
/-- Cell 6 at j = 641: u = 99 + 641*128 = 82147, B = 47316754, arrivals 100/100. -/
theorem cell6_arrivals :
    iter 100 47316754 = 1 ∧ iter 100 425850785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47316754 ↔ P 425850785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 72, value 1505. -/
theorem cell6_meet : iter 72 47316754 = iter 72 425850785 := by
  decide +kernel
/-- Cell 7 at j = 641: u = 35 + 641*256 = 164131, B = 94539538, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 94539538 = 1 ∧ iter 125 850855841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94539538 ↔ P 850855841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 14196944. -/
theorem cell7_meet : iter 17 94539538 = iter 17 850855841 := by
  decide +kernel
/-- Cell 8 at j = 641: u = 419 + 641*512 = 328611, B = 189280018, arrivals 164/164. -/
theorem cell8_arrivals :
    iter 164 189280018 = 1 ∧ iter 164 1703520161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189280018 ↔ P 1703520161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 121412945. -/
theorem cell8_meet : iter 26 189280018 = iter 26 1703520161 := by
  decide +kernel
/-- Cell 9 at j = 641: u = 675 + 641*1024 = 657059, B = 378466066, arrivals 103/103. -/
theorem cell9_arrivals :
    iter 103 378466066 = 1 ∧ iter 103 3406194593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378466066 ↔ P 3406194593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 75, value 1505. -/
theorem cell9_meet : iter 75 378466066 = iter 75 3406194593 := by
  decide +kernel
/-- Cell 10 at j = 641: u = 163 + 641*2048 = 1312931, B = 756248338, arrivals 136/193. -/
theorem cell10_arrivals :
    iter 136 756248338 = 1 ∧ iter 193 6806235041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756248338 ↔ P 6806235041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 756248338 ≠ iter k 6806235041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 641: u = 1187 + 641*4096 = 2626723, B = 1512992530, arrivals 91/105. -/
theorem cell11_arrivals :
    iter 91 1512992530 = 1 ∧ iter 105 13616932769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1512992530 ↔ P 13616932769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 104, value 2. -/
theorem cell11_meet : iter 104 1512992530 = iter 104 13616932769 := by
  decide +kernel
/-- Cell 12 at j = 641: u = 7331 + 641*8192 = 5258403, B = 3028840210, arrivals 195/214. -/
theorem cell12_arrivals :
    iter 195 3028840210 = 1 ∧ iter 214 27259561889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3028840210 ↔ P 27259561889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3028840210 ≠ iter k 27259561889 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 641: u = 3235 + 641*16384 = 10505379, B = 6051098386, arrivals 177/123. -/
theorem cell13_arrivals :
    iter 177 6051098386 = 1 ∧ iter 123 54459885473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6051098386 ↔ P 54459885473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 176, value 2. -/
theorem cell13_meet : iter 176 6051098386 = iter 176 54459885473 := by
  decide +kernel
/-- Cell 14 at j = 641: u = 11427 + 641*32768 = 21015715, B = 12105051922, arrivals 143/178. -/
theorem cell14_arrivals :
    iter 143 12105051922 = 1 ∧ iter 178 108945467297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12105051922 ↔ P 108945467297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12105051922 ≠ iter k 108945467297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 641: u = 27811 + 641*131072 = 84044963, B = 48409898770, arrivals 142/126. -/
theorem cell16_arrivals :
    iter 142 48409898770 = 1 ∧ iter 126 435689088929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48409898770 ↔ P 435689088929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 141, value 2. -/
theorem cell16_meet : iter 141 48409898770 = iter 141 435689088929 := by
  decide +kernel
/-- Cell 17 at j = 641: u = 224419 + 641*262144 = 168258723, B = 96917024530, arrivals 173/173. -/
theorem cell17_arrivals :
    iter 173 96917024530 = 1 ∧ iter 173 872253220769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96917024530 ↔ P 872253220769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 50, value 8103809. -/
theorem cell17_meet : iter 50 96917024530 = iter 50 872253220769 := by
  decide +kernel
/-- Cell 18 at j = 641: u = 93347 + 641*524288 = 336161955, B = 193629286162, arrivals 212/144. -/
theorem cell18_arrivals :
    iter 212 193629286162 = 1 ∧ iter 144 1742663575457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193629286162 ↔ P 1742663575457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 211, value 2. -/
theorem cell18_meet : iter 211 193629286162 = iter 211 1742663575457 := by
  decide +kernel
/-- Cell 28 at j = 641: u = 409824419 + 641*452984832 = 290773101731, B = 167485306597138, arrivals 225/290. -/
theorem cell28_arrivals :
    iter 225 167485306597138 = 1 ∧ iter 290 1507367759374241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167485306597138 ↔ P 1507367759374241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 167485306597138 ≠ iter k 1507367759374241 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 641: [1, 2, 10, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1477522 ≠ iter k 13297697 ∧
    iter k 2957842 ≠ iter k 26620577 ∧
    iter k 756248338 ≠ iter k 6806235041 ∧
    iter k 3028840210 ≠ iter k 27259561889 ∧
    iter k 12105051922 ≠ iter k 108945467297 ∧
    iter k 167485306597138 ≠ iter k 1507367759374241 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ641
