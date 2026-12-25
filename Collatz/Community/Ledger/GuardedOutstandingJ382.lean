set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 382.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 382, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 382 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 382.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ382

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










/-- Cell 0 at j = 382: u = 0 + 382*2 = 764, B = 440146, arrivals 65/65. -/
theorem cell0_arrivals :
    iter 65 440146 = 1 ∧ iter 65 3961313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440146 ↔ P 3961313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 4412. -/
theorem cell0_meet : iter 32 440146 = iter 32 3961313 := by
  decide +kernel
/-- Cell 1 at j = 382: u = 1 + 382*4 = 1529, B = 880786, arrivals 188/112. -/
theorem cell1_arrivals :
    iter 188 880786 = 1 ∧ iter 112 7927073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880786 ↔ P 7927073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 187, value 2. -/
theorem cell1_meet : iter 187 880786 = iter 187 7927073 := by
  decide +kernel
/-- Cell 2 at j = 382: u = 7 + 382*8 = 3063, B = 1764370, arrivals 86/170. -/
theorem cell2_arrivals :
    iter 86 1764370 = 1 ∧ iter 170 15879329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1764370 ↔ P 15879329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 1764370 = iter 169 15879329 := by
  decide +kernel
/-- Cell 3 at j = 382: u = 11 + 382*16 = 6123, B = 3526930, arrivals 87/117. -/
theorem cell3_arrivals :
    iter 87 3526930 = 1 ∧ iter 117 31742369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3526930 ↔ P 31742369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 3526930 = iter 116 31742369 := by
  decide +kernel
/-- Cell 4 at j = 382: u = 19 + 382*32 = 12243, B = 7052050, arrivals 126/88. -/
theorem cell4_arrivals :
    iter 126 7052050 = 1 ∧ iter 88 63468449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7052050 ↔ P 63468449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 7052050 = iter 125 63468449 := by
  decide +kernel
/-- Cell 5 at j = 382: u = 3 + 382*64 = 24451, B = 14083858, arrivals 89/108. -/
theorem cell5_arrivals :
    iter 89 14083858 = 1 ∧ iter 108 126754721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14083858 ↔ P 126754721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 14083858 ≠ iter k 126754721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 382: u = 99 + 382*128 = 48995, B = 28221202, arrivals 212/90. -/
theorem cell6_arrivals :
    iter 212 28221202 = 1 ∧ iter 90 253990817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28221202 ↔ P 253990817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 211, value 2. -/
theorem cell6_meet : iter 211 28221202 = iter 211 253990817 := by
  decide +kernel
/-- Cell 7 at j = 382: u = 35 + 382*256 = 97827, B = 56348434, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 56348434 = 1 ∧ iter 137 507135905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56348434 ↔ P 507135905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 113, value 692. -/
theorem cell7_meet : iter 113 56348434 = iter 113 507135905 := by
  decide +kernel
/-- Cell 8 at j = 382: u = 419 + 382*512 = 196003, B = 112897810, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 112897810 = 1 ∧ iter 119 1016080289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112897810 ↔ P 1016080289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 12715346. -/
theorem cell8_meet : iter 19 112897810 = iter 19 1016080289 := by
  decide +kernel
/-- Cell 9 at j = 382: u = 675 + 382*1024 = 391843, B = 225701650, arrivals 177/177. -/
theorem cell9_arrivals :
    iter 177 225701650 = 1 ∧ iter 177 2031314849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225701650 ↔ P 2031314849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 201305. -/
theorem cell9_meet : iter 45 225701650 = iter 45 2031314849 := by
  decide +kernel
/-- Cell 10 at j = 382: u = 163 + 382*2048 = 782499, B = 450719506, arrivals 159/140. -/
theorem cell10_arrivals :
    iter 159 450719506 = 1 ∧ iter 140 4056475553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450719506 ↔ P 4056475553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 450719506 ≠ iter k 4056475553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 382: u = 1187 + 382*4096 = 1565859, B = 901934866, arrivals 122/198. -/
theorem cell11_arrivals :
    iter 122 901934866 = 1 ∧ iter 198 8117413793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 901934866 ↔ P 8117413793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 197, value 2. -/
theorem cell11_meet : iter 197 901934866 = iter 197 8117413793 := by
  decide +kernel
/-- Cell 12 at j = 382: u = 7331 + 382*8192 = 3136675, B = 1806724882, arrivals 142/126. -/
theorem cell12_arrivals :
    iter 142 1806724882 = 1 ∧ iter 126 16260523937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1806724882 ↔ P 16260523937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 141, value 2. -/
theorem cell12_meet : iter 141 1806724882 = iter 141 16260523937 := by
  decide +kernel
/-- Cell 13 at j = 382: u = 3235 + 382*16384 = 6261923, B = 3606867730, arrivals 143/181. -/
theorem cell13_arrivals :
    iter 143 3606867730 = 1 ∧ iter 181 32461809569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3606867730 ↔ P 32461809569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 3606867730 = iter 180 32461809569 := by
  decide +kernel
/-- Cell 14 at j = 382: u = 11427 + 382*32768 = 12528803, B = 7216590610, arrivals 155/182. -/
theorem cell14_arrivals :
    iter 155 7216590610 = 1 ∧ iter 182 64949315489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7216590610 ↔ P 64949315489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7216590610 ≠ iter k 64949315489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 382: u = 27811 + 382*131072 = 50097315, B = 28856053522, arrivals 146/165. -/
theorem cell16_arrivals :
    iter 146 28856053522 = 1 ∧ iter 165 259704481697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28856053522 ↔ P 259704481697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 28856053522 ≠ iter k 259704481697 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 382: u = 224419 + 382*262144 = 100363427, B = 57809334034, arrivals 128/128. -/
theorem cell17_arrivals :
    iter 128 57809334034 = 1 ∧ iter 128 520284006305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57809334034 ↔ P 520284006305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 69, value 60491. -/
theorem cell17_meet : iter 69 57809334034 = iter 69 520284006305 := by
  decide +kernel
/-- Cell 18 at j = 382: u = 93347 + 382*524288 = 200371363, B = 115413905170, arrivals 186/148. -/
theorem cell18_arrivals :
    iter 186 115413905170 = 1 ∧ iter 148 1038725146529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115413905170 ↔ P 1038725146529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 115413905170 = iter 185 1038725146529 := by
  decide +kernel
/-- Cell 28 at j = 382: u = 409824419 + 382*452984832 = 173450030243, B = 99907217420050, arrivals 153/397. -/
theorem cell28_arrivals :
    iter 153 99907217420050 = 1 ∧ iter 397 899164956780449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99907217420050 ↔ P 899164956780449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 396, value 2. -/
theorem cell28_meet : iter 396 99907217420050 = iter 396 899164956780449 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 382: [5, 10, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14083858 ≠ iter k 126754721 ∧
    iter k 450719506 ≠ iter k 4056475553 ∧
    iter k 7216590610 ≠ iter k 64949315489 ∧
    iter k 28856053522 ≠ iter k 259704481697 :=
  ⟨cell5_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ382
