set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1119.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1119, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1119 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1119.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1119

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










/-- Cell 0 at j = 1119: u = 0 + 1119*2 = 2238, B = 1289170, arrivals 133/133. -/
theorem cell0_arrivals :
    iter 133 1289170 = 1 ∧ iter 133 11602529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1289170 ↔ P 11602529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 74, value 7472. -/
theorem cell0_meet : iter 74 1289170 = iter 74 11602529 := by
  decide +kernel
/-- Cell 1 at j = 1119: u = 1 + 1119*4 = 4477, B = 2578834, arrivals 85/123. -/
theorem cell1_arrivals :
    iter 85 2578834 = 1 ∧ iter 123 23209505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2578834 ↔ P 23209505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 2578834 = iter 122 23209505 := by
  decide +kernel
/-- Cell 2 at j = 1119: u = 7 + 1119*8 = 8959, B = 5160466, arrivals 143/89. -/
theorem cell2_arrivals :
    iter 143 5160466 = 1 ∧ iter 89 46444193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5160466 ↔ P 46444193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 5160466 = iter 142 46444193 := by
  decide +kernel
/-- Cell 3 at j = 1119: u = 11 + 1119*16 = 17915, B = 10319122, arrivals 90/90. -/
theorem cell3_arrivals :
    iter 90 10319122 = 1 ∧ iter 90 92872097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10319122 ↔ P 92872097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 66, value 2333. -/
theorem cell3_meet : iter 66 10319122 = iter 66 92872097 := by
  decide +kernel
/-- Cell 4 at j = 1119: u = 19 + 1119*32 = 35827, B = 20636434, arrivals 145/118. -/
theorem cell4_arrivals :
    iter 145 20636434 = 1 ∧ iter 118 185727905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20636434 ↔ P 185727905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20636434 ≠ iter k 185727905 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1119: u = 3 + 1119*64 = 71619, B = 41252626, arrivals 146/146. -/
theorem cell5_arrivals :
    iter 146 41252626 = 1 ∧ iter 146 371273633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41252626 ↔ P 371273633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 62, value 5528. -/
theorem cell5_meet : iter 62 41252626 = iter 62 371273633 := by
  decide +kernel
/-- Cell 6 at j = 1119: u = 99 + 1119*128 = 143331, B = 82558738, arrivals 128/128. -/
theorem cell6_arrivals :
    iter 128 82558738 = 1 ∧ iter 128 743028641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82558738 ↔ P 743028641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 110, value 101. -/
theorem cell6_meet : iter 110 82558738 = iter 110 743028641 := by
  decide +kernel
/-- Cell 7 at j = 1119: u = 35 + 1119*256 = 286499, B = 165023506, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 165023506 = 1 ∧ iter 110 1485211553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165023506 ↔ P 1485211553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 37172216. -/
theorem cell7_meet : iter 18 165023506 = iter 18 1485211553 := by
  decide +kernel
/-- Cell 8 at j = 1119: u = 419 + 1119*512 = 573347, B = 330247954, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 330247954 = 1 ∧ iter 95 2972231585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330247954 ↔ P 2972231585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 68, value 6221. -/
theorem cell8_meet : iter 68 330247954 = iter 68 2972231585 := by
  decide +kernel
/-- Cell 9 at j = 1119: u = 675 + 1119*1024 = 1146531, B = 660401938, arrivals 96/66. -/
theorem cell9_arrivals :
    iter 96 660401938 = 1 ∧ iter 66 5943617441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660401938 ↔ P 5943617441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 95, value 2. -/
theorem cell9_meet : iter 95 660401938 = iter 95 5943617441 := by
  decide +kernel
/-- Cell 10 at j = 1119: u = 163 + 1119*2048 = 2291875, B = 1320120082, arrivals 97/143. -/
theorem cell10_arrivals :
    iter 97 1320120082 = 1 ∧ iter 143 11881080737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1320120082 ↔ P 11881080737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 1320120082 = iter 142 11881080737 := by
  decide +kernel
/-- Cell 11 at j = 1119: u = 1187 + 1119*4096 = 4584611, B = 2640736018, arrivals 152/133. -/
theorem cell11_arrivals :
    iter 152 2640736018 = 1 ∧ iter 133 23766624161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2640736018 ↔ P 23766624161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2640736018 ≠ iter k 23766624161 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1119: u = 7331 + 1119*8192 = 9174179, B = 5284327186, arrivals 134/172. -/
theorem cell12_arrivals :
    iter 134 5284327186 = 1 ∧ iter 172 47558944673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5284327186 ↔ P 47558944673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 5284327186 = iter 171 47558944673 := by
  decide +kernel
/-- Cell 13 at j = 1119: u = 3235 + 1119*16384 = 18336931, B = 10562072338, arrivals 135/135. -/
theorem cell13_arrivals :
    iter 135 10562072338 = 1 ∧ iter 135 95058651041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10562072338 ↔ P 95058651041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 53, value 2980658. -/
theorem cell13_meet : iter 53 10562072338 = iter 53 95058651041 := by
  decide +kernel
/-- Cell 14 at j = 1119: u = 11427 + 1119*32768 = 36678819, B = 21126999826, arrivals 136/201. -/
theorem cell14_arrivals :
    iter 136 21126999826 = 1 ∧ iter 201 190142998433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21126999826 ↔ P 190142998433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21126999826 ≠ iter k 190142998433 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1119: u = 27811 + 1119*131072 = 146697379, B = 84497690386, arrivals 92/138. -/
theorem cell16_arrivals :
    iter 92 84497690386 = 1 ∧ iter 138 760479213473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84497690386 ↔ P 760479213473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 137, value 2. -/
theorem cell16_meet : iter 137 84497690386 = iter 137 760479213473 := by
  decide +kernel
/-- Cell 17 at j = 1119: u = 224419 + 1119*262144 = 293563555, B = 169092607762, arrivals 158/142. -/
theorem cell17_arrivals :
    iter 158 169092607762 = 1 ∧ iter 142 1521833469857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169092607762 ↔ P 1521833469857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 169092607762 = iter 157 1521833469857 := by
  decide +kernel
/-- Cell 18 at j = 1119: u = 93347 + 1119*524288 = 586771619, B = 337980452626, arrivals 140/327. -/
theorem cell18_arrivals :
    iter 140 337980452626 = 1 ∧ iter 327 3041824073633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337980452626 ↔ P 3041824073633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 337980452626 ≠ iter k 3041824073633 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1119: u = 409824419 + 1119*452984832 = 507299851427, B = 292204714422034, arrivals 172/175. -/
theorem cell28_arrivals :
    iter 172 292204714422034 = 1 ∧ iter 175 2629842429798305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292204714422034 ↔ P 2629842429798305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 292204714422034 ≠ iter k 2629842429798305 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1119: [4, 11, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 20636434 ≠ iter k 185727905 ∧
    iter k 2640736018 ≠ iter k 23766624161 ∧
    iter k 21126999826 ≠ iter k 190142998433 ∧
    iter k 337980452626 ≠ iter k 3041824073633 ∧
    iter k 292204714422034 ≠ iter k 2629842429798305 :=
  ⟨cell4_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1119
