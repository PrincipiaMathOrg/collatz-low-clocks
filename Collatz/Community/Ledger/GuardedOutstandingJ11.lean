set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 11.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 11, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 11 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 11.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ11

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






/-- Cell 0 at j = 11: u = 0 + 11*2 = 22, B = 12754, arrivals 55/74. -/
theorem cell0_arrivals :
    iter 55 12754 = 1 ∧ iter 74 114785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12754 ↔ P 114785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 12754 ≠ iter k 114785 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 11: u = 1 + 11*4 = 45, B = 26002, arrivals 83/110. -/
theorem cell1_arrivals :
    iter 83 26002 = 1 ∧ iter 110 234017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26002 ↔ P 234017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 26002 ≠ iter k 234017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 11: u = 7 + 11*8 = 95, B = 54802, arrivals 54/46. -/
theorem cell2_arrivals :
    iter 54 54802 = 1 ∧ iter 46 493217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54802 ↔ P 493217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 53, value 2. -/
theorem cell2_meet : iter 53 54802 = iter 53 493217 := by
  decide +kernel
/-- Cell 3 at j = 11: u = 11 + 11*16 = 187, B = 107794, arrivals 93/139. -/
theorem cell3_arrivals :
    iter 93 107794 = 1 ∧ iter 139 970145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107794 ↔ P 970145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 107794 = iter 138 970145 := by
  decide +kernel
/-- Cell 4 at j = 11: u = 19 + 11*32 = 371, B = 213778, arrivals 51/121. -/
theorem cell4_arrivals :
    iter 51 213778 = 1 ∧ iter 121 1924001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213778 ↔ P 1924001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 213778 = iter 120 1924001 := by
  decide +kernel
/-- Cell 5 at j = 11: u = 3 + 11*64 = 707, B = 407314, arrivals 76/68. -/
theorem cell5_arrivals :
    iter 76 407314 = 1 ∧ iter 68 3665825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407314 ↔ P 3665825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 75, value 2. -/
theorem cell5_meet : iter 75 407314 = iter 75 3665825 := by
  decide +kernel
/-- Cell 6 at j = 11: u = 99 + 11*128 = 1507, B = 868114, arrivals 104/69. -/
theorem cell6_arrivals :
    iter 104 868114 = 1 ∧ iter 69 7813025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 868114 ↔ P 7813025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 868114 ≠ iter k 7813025 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 11: u = 35 + 11*256 = 2851, B = 1642258, arrivals 154/116. -/
theorem cell7_arrivals :
    iter 154 1642258 = 1 ∧ iter 116 14780321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1642258 ↔ P 14780321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 153, value 2. -/
theorem cell7_meet : iter 153 1642258 = iter 153 14780321 := by
  decide +kernel
/-- Cell 8 at j = 11: u = 419 + 11*512 = 6051, B = 3485458, arrivals 106/117. -/
theorem cell8_arrivals :
    iter 106 3485458 = 1 ∧ iter 117 31369121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3485458 ↔ P 31369121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 3485458 ≠ iter k 31369121 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 11: u = 675 + 11*1024 = 11939, B = 6876946, arrivals 88/91. -/
theorem cell9_arrivals :
    iter 88 6876946 = 1 ∧ iter 91 61892513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6876946 ↔ P 61892513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 6876946 ≠ iter k 61892513 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 11: u = 163 + 11*2048 = 22691, B = 13070098, arrivals 119/119. -/
theorem cell10_arrivals :
    iter 119 13070098 = 1 ∧ iter 119 117630881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13070098 ↔ P 117630881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 40, value 13817. -/
theorem cell10_meet : iter 40 13070098 = iter 40 117630881 := by
  decide +kernel
/-- Cell 11 at j = 11: u = 1187 + 11*4096 = 46243, B = 26636050, arrivals 96/112. -/
theorem cell11_arrivals :
    iter 96 26636050 = 1 ∧ iter 112 239724449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26636050 ↔ P 239724449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 111, value 2. -/
theorem cell11_meet : iter 111 26636050 = iter 111 239724449 := by
  decide +kernel
/-- Cell 12 at j = 11: u = 7331 + 11*8192 = 97443, B = 56127250, arrivals 129/105. -/
theorem cell12_arrivals :
    iter 129 56127250 = 1 ∧ iter 105 505145249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56127250 ↔ P 505145249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 128, value 2. -/
theorem cell12_meet : iter 128 56127250 = iter 128 505145249 := by
  decide +kernel
/-- Cell 13 at j = 11: u = 3235 + 11*16384 = 183459, B = 105672466, arrivals 133/122. -/
theorem cell13_arrivals :
    iter 133 105672466 = 1 ∧ iter 122 951052193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105672466 ↔ P 951052193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 105672466 ≠ iter k 951052193 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 11: u = 11427 + 11*32768 = 371875, B = 214200082, arrivals 188/115. -/
theorem cell14_arrivals :
    iter 188 214200082 = 1 ∧ iter 115 1927800737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214200082 ↔ P 1927800737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 214200082 ≠ iter k 1927800737 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 11: u = 27811 + 11*131072 = 1469603, B = 846491410, arrivals 109/87. -/
theorem cell16_arrivals :
    iter 109 846491410 = 1 ∧ iter 87 7618422689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 846491410 ↔ P 7618422689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 108, value 2. -/
theorem cell16_meet : iter 108 846491410 = iter 108 7618422689 := by
  decide +kernel
/-- Cell 17 at j = 11: u = 224419 + 11*262144 = 3108003, B = 1790209810, arrivals 96/126. -/
theorem cell17_arrivals :
    iter 96 1790209810 = 1 ∧ iter 126 16111888289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1790209810 ↔ P 16111888289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 125, value 2. -/
theorem cell17_meet : iter 125 1790209810 = iter 125 16111888289 := by
  decide +kernel
/-- Cell 18 at j = 11: u = 93347 + 11*524288 = 5860515, B = 3375656722, arrivals 135/203. -/
theorem cell18_arrivals :
    iter 135 3375656722 = 1 ∧ iter 203 30380910497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3375656722 ↔ P 30380910497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 202, value 2. -/
theorem cell18_meet : iter 202 3375656722 = iter 202 30380910497 := by
  decide +kernel
/-- Cell 28 at j = 11: u = 409824419 + 11*452984832 = 5392657571, B = 3106170760978, arrivals 116/105. -/
theorem cell28_arrivals :
    iter 116 3106170760978 = 1 ∧ iter 105 27955536848801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3106170760978 ↔ P 27955536848801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 3106170760978 ≠ iter k 27955536848801 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 11: [0, 1, 6, 8, 9, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12754 ≠ iter k 114785 ∧
    iter k 26002 ≠ iter k 234017 ∧
    iter k 868114 ≠ iter k 7813025 ∧
    iter k 3485458 ≠ iter k 31369121 ∧
    iter k 6876946 ≠ iter k 61892513 ∧
    iter k 105672466 ≠ iter k 951052193 ∧
    iter k 214200082 ≠ iter k 1927800737 ∧
    iter k 3106170760978 ≠ iter k 27955536848801 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ11
