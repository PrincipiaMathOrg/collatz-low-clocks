set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3680.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3680, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3680 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3680.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3680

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










/-- Cell 0 at j = 3680: u = 0 + 3680*2 = 7360, B = 4239442, arrivals 103/103. -/
theorem cell0_arrivals :
    iter 103 4239442 = 1 ∧ iter 103 38154977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4239442 ↔ P 38154977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 60, value 61325. -/
theorem cell0_meet : iter 60 4239442 = iter 60 38154977 := by
  decide +kernel
/-- Cell 1 at j = 3680: u = 1 + 3680*4 = 14721, B = 8479378, arrivals 112/196. -/
theorem cell1_arrivals :
    iter 112 8479378 = 1 ∧ iter 196 76314401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8479378 ↔ P 76314401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 195, value 2. -/
theorem cell1_meet : iter 195 8479378 = iter 195 76314401 := by
  decide +kernel
/-- Cell 2 at j = 3680: u = 7 + 3680*8 = 29447, B = 16961554, arrivals 186/159. -/
theorem cell2_arrivals :
    iter 186 16961554 = 1 ∧ iter 159 152653985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16961554 ↔ P 152653985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16961554 ≠ iter k 152653985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3680: u = 11 + 3680*16 = 58891, B = 33921298, arrivals 133/160. -/
theorem cell3_arrivals :
    iter 133 33921298 = 1 ∧ iter 160 305291681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33921298 ↔ P 305291681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33921298 ≠ iter k 305291681 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3680: u = 19 + 3680*32 = 117779, B = 67840786, arrivals 180/107. -/
theorem cell4_arrivals :
    iter 180 67840786 = 1 ∧ iter 107 610567073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67840786 ↔ P 610567073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67840786 ≠ iter k 610567073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3680: u = 3 + 3680*64 = 235523, B = 135661330, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 135661330 = 1 ∧ iter 108 1220951969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135661330 ↔ P 1220951969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 22918700. -/
theorem cell5_meet : iter 20 135661330 = iter 20 1220951969 := by
  decide +kernel
/-- Cell 6 at j = 3680: u = 99 + 3680*128 = 471139, B = 271376146, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 271376146 = 1 ∧ iter 109 2442385313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271376146 ↔ P 2442385313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 61, value 72695. -/
theorem cell6_meet : iter 61 271376146 = iter 61 2442385313 := by
  decide +kernel
/-- Cell 7 at j = 3680: u = 35 + 3680*256 = 942115, B = 542658322, arrivals 267/267. -/
theorem cell7_arrivals :
    iter 267 542658322 = 1 ∧ iter 267 4883924897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542658322 ↔ P 4883924897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54327107. -/
theorem cell7_meet : iter 16 542658322 = iter 16 4883924897 := by
  decide +kernel
/-- Cell 8 at j = 3680: u = 419 + 3680*512 = 1884579, B = 1085517586, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 1085517586 = 1 ∧ iter 184 9769658273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085517586 ↔ P 9769658273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 81505748. -/
theorem cell8_meet : iter 18 1085517586 = iter 18 9769658273 := by
  decide +kernel
/-- Cell 9 at j = 3680: u = 675 + 3680*1024 = 3768995, B = 2170941202, arrivals 109/112. -/
theorem cell9_arrivals :
    iter 109 2170941202 = 1 ∧ iter 112 19538470817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2170941202 ↔ P 19538470817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2170941202 ≠ iter k 19538470817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3680: u = 163 + 3680*2048 = 7536803, B = 4341198610, arrivals 121/167. -/
theorem cell10_arrivals :
    iter 121 4341198610 = 1 ∧ iter 167 39070787489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4341198610 ↔ P 39070787489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4341198610 = iter 166 39070787489 := by
  decide +kernel
/-- Cell 11 at j = 3680: u = 1187 + 3680*4096 = 15074467, B = 8682893074, arrivals 111/187. -/
theorem cell11_arrivals :
    iter 111 8682893074 = 1 ∧ iter 187 78146037665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8682893074 ↔ P 78146037665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 8682893074 = iter 186 78146037665 := by
  decide +kernel
/-- Cell 12 at j = 3680: u = 7331 + 3680*8192 = 30153891, B = 17368641298, arrivals 123/272. -/
theorem cell12_arrivals :
    iter 123 17368641298 = 1 ∧ iter 272 156317771681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17368641298 ↔ P 156317771681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17368641298 ≠ iter k 156317771681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3680: u = 3235 + 3680*16384 = 60296355, B = 34730700562, arrivals 124/132. -/
theorem cell13_arrivals :
    iter 124 34730700562 = 1 ∧ iter 132 312576305057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34730700562 ↔ P 312576305057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 131, value 2. -/
theorem cell13_meet : iter 131 34730700562 = iter 131 312576305057 := by
  decide +kernel
/-- Cell 14 at j = 3680: u = 11427 + 3680*32768 = 120597667, B = 69464256274, arrivals 312/171. -/
theorem cell14_arrivals :
    iter 312 69464256274 = 1 ∧ iter 171 625178306465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69464256274 ↔ P 625178306465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69464256274 ≠ iter k 625178306465 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3680: u = 27811 + 3680*131072 = 482372771, B = 277846716178, arrivals 173/173. -/
theorem cell16_arrivals :
    iter 173 277846716178 = 1 ∧ iter 173 2500620445601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277846716178 ↔ P 2500620445601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 150, value 119. -/
theorem cell16_meet : iter 150 277846716178 = iter 150 2500620445601 := by
  decide +kernel
/-- Cell 17 at j = 3680: u = 224419 + 3680*262144 = 964914339, B = 555790659346, arrivals 193/231. -/
theorem cell17_arrivals :
    iter 193 555790659346 = 1 ∧ iter 231 5002115934113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555790659346 ↔ P 5002115934113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 230, value 2. -/
theorem cell17_meet : iter 230 555790659346 = iter 230 5002115934113 := by
  decide +kernel
/-- Cell 18 at j = 3680: u = 93347 + 3680*524288 = 1929473187, B = 1111376555794, arrivals 137/137. -/
theorem cell18_arrivals :
    iter 137 1111376555794 = 1 ∧ iter 137 10002389002145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1111376555794 ↔ P 10002389002145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 99, value 419600. -/
theorem cell18_meet : iter 99 1111376555794 = iter 99 10002389002145 := by
  decide +kernel
/-- Cell 28 at j = 3680: u = 409824419 + 3680*452984832 = 1667394006179, B = 960418947559186, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 960418947559186 = 1 ∧ iter 199 8643770528032673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960418947559186 ↔ P 8643770528032673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 65, value 144714619487. -/
theorem cell28_meet : iter 65 960418947559186 = iter 65 8643770528032673 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3680: [2, 3, 4, 9, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16961554 ≠ iter k 152653985 ∧
    iter k 33921298 ≠ iter k 305291681 ∧
    iter k 67840786 ≠ iter k 610567073 ∧
    iter k 2170941202 ≠ iter k 19538470817 ∧
    iter k 17368641298 ≠ iter k 156317771681 ∧
    iter k 69464256274 ≠ iter k 625178306465 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3680
