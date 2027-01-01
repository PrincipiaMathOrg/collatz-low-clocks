set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 33.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 33, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 33 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 33.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ33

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










/-- Cell 0 at j = 33: u = 0 + 33*2 = 66, B = 38098, arrivals 128/90. -/
theorem cell0_arrivals :
    iter 128 38098 = 1 ∧ iter 90 342881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38098 ↔ P 342881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 2. -/
theorem cell0_meet : iter 127 38098 = iter 127 342881 := by
  decide +kernel
/-- Cell 1 at j = 33: u = 1 + 33*4 = 133, B = 76690, arrivals 29/121. -/
theorem cell1_arrivals :
    iter 29 76690 = 1 ∧ iter 121 690209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76690 ↔ P 690209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 76690 = iter 120 690209 := by
  decide +kernel
/-- Cell 2 at j = 33: u = 7 + 33*8 = 271, B = 156178, arrivals 84/111. -/
theorem cell2_arrivals :
    iter 84 156178 = 1 ∧ iter 111 1405601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156178 ↔ P 1405601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 156178 ≠ iter k 1405601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 33: u = 11 + 33*16 = 539, B = 310546, arrivals 93/150. -/
theorem cell3_arrivals :
    iter 93 310546 = 1 ∧ iter 150 2794913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310546 ↔ P 2794913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 310546 ≠ iter k 2794913 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 33: u = 19 + 33*32 = 1075, B = 619282, arrivals 132/132. -/
theorem cell4_arrivals :
    iter 132 619282 = 1 ∧ iter 132 5573537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619282 ↔ P 5573537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 26156. -/
theorem cell4_meet : iter 22 619282 = iter 22 5573537 := by
  decide +kernel
/-- Cell 5 at j = 33: u = 3 + 33*64 = 2115, B = 1218322, arrivals 106/98. -/
theorem cell5_arrivals :
    iter 106 1218322 = 1 ∧ iter 98 10964897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1218322 ↔ P 10964897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 105, value 2. -/
theorem cell5_meet : iter 105 1218322 = iter 105 10964897 := by
  decide +kernel
/-- Cell 6 at j = 33: u = 99 + 33*128 = 4323, B = 2490130, arrivals 161/180. -/
theorem cell6_arrivals :
    iter 161 2490130 = 1 ∧ iter 180 22411169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2490130 ↔ P 22411169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 2490130 ≠ iter k 22411169 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 33: u = 35 + 33*256 = 8483, B = 4886290, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 4886290 = 1 ∧ iter 116 43976609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4886290 ↔ P 43976609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 733772. -/
theorem cell7_meet : iter 17 4886290 = iter 17 43976609 := by
  decide +kernel
/-- Cell 8 at j = 33: u = 419 + 33*512 = 17315, B = 9973522, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 9973522 = 1 ∧ iter 117 89761697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9973522 ↔ P 89761697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 1263701. -/
theorem cell8_meet : iter 22 9973522 = iter 22 89761697 := by
  decide +kernel
/-- Cell 9 at j = 33: u = 675 + 33*1024 = 34467, B = 19853074, arrivals 80/64. -/
theorem cell9_arrivals :
    iter 80 19853074 = 1 ∧ iter 64 178677665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19853074 ↔ P 178677665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 79, value 2. -/
theorem cell9_meet : iter 79 19853074 = iter 79 178677665 := by
  decide +kernel
/-- Cell 10 at j = 33: u = 163 + 33*2048 = 67747, B = 39022354, arrivals 49/100. -/
theorem cell10_arrivals :
    iter 49 39022354 = 1 ∧ iter 100 351201185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39022354 ↔ P 351201185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 39022354 ≠ iter k 351201185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 33: u = 1187 + 33*4096 = 136355, B = 78540562, arrivals 101/101. -/
theorem cell11_arrivals :
    iter 101 78540562 = 1 ∧ iter 101 706865057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78540562 ↔ P 706865057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 49, value 39404. -/
theorem cell11_meet : iter 49 78540562 = iter 49 706865057 := by
  decide +kernel
/-- Cell 12 at j = 33: u = 7331 + 33*8192 = 277667, B = 159936274, arrivals 113/121. -/
theorem cell12_arrivals :
    iter 113 159936274 = 1 ∧ iter 121 1439426465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159936274 ↔ P 1439426465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 120, value 2. -/
theorem cell12_meet : iter 120 159936274 = iter 120 1439426465 := by
  decide +kernel
/-- Cell 13 at j = 33: u = 3235 + 33*16384 = 543907, B = 313290514, arrivals 149/122. -/
theorem cell13_arrivals :
    iter 149 313290514 = 1 ∧ iter 122 2819614625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313290514 ↔ P 2819614625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 313290514 ≠ iter k 2819614625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 33: u = 11427 + 33*32768 = 1092771, B = 629436178, arrivals 142/218. -/
theorem cell14_arrivals :
    iter 142 629436178 = 1 ∧ iter 218 5664925601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629436178 ↔ P 5664925601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 217, value 2. -/
theorem cell14_meet : iter 217 629436178 = iter 217 5664925601 := by
  decide +kernel
/-- Cell 16 at j = 33: u = 27811 + 33*131072 = 4353187, B = 2507435794, arrivals 152/117. -/
theorem cell16_arrivals :
    iter 152 2507435794 = 1 ∧ iter 117 22566922145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2507435794 ↔ P 22566922145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 2507435794 ≠ iter k 22566922145 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 33: u = 224419 + 33*262144 = 8875171, B = 5112098578, arrivals 134/102. -/
theorem cell17_arrivals :
    iter 134 5112098578 = 1 ∧ iter 102 46008887201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5112098578 ↔ P 46008887201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 133, value 2. -/
theorem cell17_meet : iter 133 5112098578 = iter 133 46008887201 := by
  decide +kernel
/-- Cell 18 at j = 33: u = 93347 + 33*524288 = 17394851, B = 10019434258, arrivals 127/203. -/
theorem cell18_arrivals :
    iter 127 10019434258 = 1 ∧ iter 203 90174908321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10019434258 ↔ P 90174908321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 202, value 2. -/
theorem cell18_meet : iter 202 10019434258 = iter 202 90174908321 := by
  decide +kernel
/-- Cell 28 at j = 33: u = 409824419 + 33*452984832 = 15358323875, B = 8846394552082, arrivals 319/162. -/
theorem cell28_arrivals :
    iter 319 8846394552082 = 1 ∧ iter 162 79617550968737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8846394552082 ↔ P 79617550968737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 8846394552082 ≠ iter k 79617550968737 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 33: [2, 3, 6, 10, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 156178 ≠ iter k 1405601 ∧
    iter k 310546 ≠ iter k 2794913 ∧
    iter k 2490130 ≠ iter k 22411169 ∧
    iter k 39022354 ≠ iter k 351201185 ∧
    iter k 313290514 ≠ iter k 2819614625 ∧
    iter k 2507435794 ≠ iter k 22566922145 ∧
    iter k 8846394552082 ≠ iter k 79617550968737 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ33
