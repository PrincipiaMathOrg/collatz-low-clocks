set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 82.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 82, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 82 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 82.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ82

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










/-- Cell 0 at j = 82: u = 0 + 82*2 = 164, B = 94546, arrivals 58/142. -/
theorem cell0_arrivals :
    iter 58 94546 = 1 ∧ iter 142 850913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94546 ↔ P 850913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 94546 = iter 141 850913 := by
  decide +kernel
/-- Cell 1 at j = 82: u = 1 + 82*4 = 329, B = 189586, arrivals 54/54. -/
theorem cell1_arrivals :
    iter 54 189586 = 1 ∧ iter 54 1706273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189586 ↔ P 1706273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 27, value 20270. -/
theorem cell1_meet : iter 27 189586 = iter 27 1706273 := by
  decide +kernel
/-- Cell 2 at j = 82: u = 7 + 82*8 = 663, B = 381970, arrivals 98/87. -/
theorem cell2_arrivals :
    iter 98 381970 = 1 ∧ iter 87 3437729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381970 ↔ P 3437729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 381970 ≠ iter k 3437729 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 82: u = 11 + 82*16 = 1323, B = 762130, arrivals 118/88. -/
theorem cell3_arrivals :
    iter 118 762130 = 1 ∧ iter 88 6859169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 762130 ↔ P 6859169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 117, value 2. -/
theorem cell3_meet : iter 117 762130 = iter 117 6859169 := by
  decide +kernel
/-- Cell 4 at j = 82: u = 19 + 82*32 = 2643, B = 1522450, arrivals 46/108. -/
theorem cell4_arrivals :
    iter 46 1522450 = 1 ∧ iter 108 13702049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1522450 ↔ P 13702049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 107, value 2. -/
theorem cell4_meet : iter 107 1522450 = iter 107 13702049 := by
  decide +kernel
/-- Cell 5 at j = 82: u = 3 + 82*64 = 5251, B = 3024658, arrivals 90/120. -/
theorem cell5_arrivals :
    iter 90 3024658 = 1 ∧ iter 120 27221921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3024658 ↔ P 27221921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 119, value 2. -/
theorem cell5_meet : iter 119 3024658 = iter 119 27221921 := by
  decide +kernel
/-- Cell 6 at j = 82: u = 99 + 82*128 = 10595, B = 6102802, arrivals 83/148. -/
theorem cell6_arrivals :
    iter 83 6102802 = 1 ∧ iter 148 54925217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6102802 ↔ P 54925217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 6102802 ≠ iter k 54925217 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 82: u = 35 + 82*256 = 21027, B = 12111634, arrivals 149/65. -/
theorem cell7_arrivals :
    iter 149 12111634 = 1 ∧ iter 65 109004705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12111634 ↔ P 109004705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 148, value 2. -/
theorem cell7_meet : iter 148 12111634 = iter 148 109004705 := by
  decide +kernel
/-- Cell 8 at j = 82: u = 419 + 82*512 = 42403, B = 24424210, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 24424210 = 1 ∧ iter 93 219817889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24424210 ↔ P 219817889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 4126241. -/
theorem cell8_meet : iter 20 24424210 = iter 20 219817889 := by
  decide +kernel
/-- Cell 9 at j = 82: u = 675 + 82*1024 = 84643, B = 48754450, arrivals 124/162. -/
theorem cell9_arrivals :
    iter 124 48754450 = 1 ∧ iter 162 438790049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48754450 ↔ P 438790049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 161, value 2. -/
theorem cell9_meet : iter 161 48754450 = iter 161 438790049 := by
  decide +kernel
/-- Cell 10 at j = 82: u = 163 + 82*2048 = 168099, B = 96825106, arrivals 152/147. -/
theorem cell10_arrivals :
    iter 152 96825106 = 1 ∧ iter 147 871425953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96825106 ↔ P 871425953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 96825106 ≠ iter k 871425953 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 82: u = 1187 + 82*4096 = 337059, B = 194146066, arrivals 172/145. -/
theorem cell11_arrivals :
    iter 172 194146066 = 1 ∧ iter 145 1747314593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194146066 ↔ P 1747314593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 194146066 ≠ iter k 1747314593 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 82: u = 7331 + 82*8192 = 679075, B = 391147282, arrivals 192/192. -/
theorem cell12_arrivals :
    iter 192 391147282 = 1 ∧ iter 192 3520325537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391147282 ↔ P 3520325537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 82, value 238970. -/
theorem cell12_meet : iter 82 391147282 = iter 82 3520325537 := by
  decide +kernel
/-- Cell 13 at j = 82: u = 3235 + 82*16384 = 1346723, B = 775712530, arrivals 101/201. -/
theorem cell13_arrivals :
    iter 101 775712530 = 1 ∧ iter 201 6981412769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 775712530 ↔ P 6981412769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 775712530 = iter 200 6981412769 := by
  decide +kernel
/-- Cell 14 at j = 82: u = 11427 + 82*32768 = 2698403, B = 1554280210, arrivals 99/83. -/
theorem cell14_arrivals :
    iter 99 1554280210 = 1 ∧ iter 83 13988521889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1554280210 ↔ P 13988521889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 98, value 2. -/
theorem cell14_meet : iter 98 1554280210 = iter 98 13988521889 := by
  decide +kernel
/-- Cell 16 at j = 82: u = 27811 + 82*131072 = 10775715, B = 6206811922, arrivals 196/196. -/
theorem cell16_arrivals :
    iter 196 6206811922 = 1 ∧ iter 196 55861307297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6206811922 ↔ P 55861307297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 7776047. -/
theorem cell16_meet : iter 35 6206811922 = iter 35 55861307297 := by
  decide +kernel
/-- Cell 17 at j = 82: u = 224419 + 82*262144 = 21720227, B = 12510850834, arrivals 159/178. -/
theorem cell17_arrivals :
    iter 159 12510850834 = 1 ∧ iter 178 112597657505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12510850834 ↔ P 112597657505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 12510850834 ≠ iter k 112597657505 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 82: u = 93347 + 82*524288 = 43084963, B = 24816938770, arrivals 225/141. -/
theorem cell18_arrivals :
    iter 225 24816938770 = 1 ∧ iter 141 223352448929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24816938770 ↔ P 223352448929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 224, value 2. -/
theorem cell18_meet : iter 224 24816938770 = iter 224 223352448929 := by
  decide +kernel
/-- Cell 28 at j = 82: u = 409824419 + 82*452984832 = 37554580643, B = 21631438450450, arrivals 157/184. -/
theorem cell28_arrivals :
    iter 157 21631438450450 = 1 ∧ iter 184 194682946054049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21631438450450 ↔ P 194682946054049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 21631438450450 ≠ iter k 194682946054049 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 82: [2, 6, 10, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 381970 ≠ iter k 3437729 ∧
    iter k 6102802 ≠ iter k 54925217 ∧
    iter k 96825106 ≠ iter k 871425953 ∧
    iter k 194146066 ≠ iter k 1747314593 ∧
    iter k 12510850834 ≠ iter k 112597657505 ∧
    iter k 21631438450450 ≠ iter k 194682946054049 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ82
