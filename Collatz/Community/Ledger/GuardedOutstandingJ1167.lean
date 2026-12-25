set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1167.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1167, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1167 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1167.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1167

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










/-- Cell 0 at j = 1167: u = 0 + 1167*2 = 2334, B = 1344466, arrivals 65/168. -/
theorem cell0_arrivals :
    iter 65 1344466 = 1 ∧ iter 168 12100193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1344466 ↔ P 12100193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1344466 ≠ iter k 12100193 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1167: u = 1 + 1167*4 = 4669, B = 2689426, arrivals 85/150. -/
theorem cell1_arrivals :
    iter 85 2689426 = 1 ∧ iter 150 24204833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2689426 ↔ P 24204833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2689426 ≠ iter k 24204833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1167: u = 7 + 1167*8 = 9343, B = 5381650, arrivals 124/67. -/
theorem cell2_arrivals :
    iter 124 5381650 = 1 ∧ iter 67 48434849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5381650 ↔ P 48434849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5381650 ≠ iter k 48434849 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1167: u = 11 + 1167*16 = 18683, B = 10761490, arrivals 68/171. -/
theorem cell3_arrivals :
    iter 68 10761490 = 1 ∧ iter 171 96853409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10761490 ↔ P 96853409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10761490 ≠ iter k 96853409 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1167: u = 19 + 1167*32 = 37363, B = 21521170, arrivals 88/99. -/
theorem cell4_arrivals :
    iter 88 21521170 = 1 ∧ iter 99 193690529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21521170 ↔ P 193690529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21521170 ≠ iter k 193690529 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1167: u = 3 + 1167*64 = 74691, B = 43022098, arrivals 127/173. -/
theorem cell5_arrivals :
    iter 127 43022098 = 1 ∧ iter 173 387198881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43022098 ↔ P 387198881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 43022098 = iter 172 387198881 := by
  decide +kernel
/-- Cell 6 at j = 1167: u = 99 + 1167*128 = 149475, B = 86097682, arrivals 136/90. -/
theorem cell6_arrivals :
    iter 136 86097682 = 1 ∧ iter 90 774879137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86097682 ↔ P 774879137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 86097682 = iter 135 774879137 := by
  decide +kernel
/-- Cell 7 at j = 1167: u = 35 + 1167*256 = 298787, B = 172101394, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 172101394 = 1 ∧ iter 137 1548912545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172101394 ↔ P 1548912545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 38766539. -/
theorem cell7_meet : iter 18 172101394 = iter 18 1548912545 := by
  decide +kernel
/-- Cell 8 at j = 1167: u = 419 + 1167*512 = 597923, B = 344403730, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 344403730 = 1 ∧ iter 138 3099633569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344403730 ↔ P 3099633569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 8182091. -/
theorem cell8_meet : iter 26 344403730 = iter 26 3099633569 := by
  decide +kernel
/-- Cell 9 at j = 1167: u = 675 + 1167*1024 = 1195683, B = 688713490, arrivals 104/177. -/
theorem cell9_arrivals :
    iter 104 688713490 = 1 ∧ iter 177 6198421409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 688713490 ↔ P 6198421409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 688713490 ≠ iter k 6198421409 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1167: u = 163 + 1167*2048 = 2390179, B = 1376743186, arrivals 178/132. -/
theorem cell10_arrivals :
    iter 178 1376743186 = 1 ∧ iter 132 12390688673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1376743186 ↔ P 12390688673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 1376743186 = iter 177 12390688673 := by
  decide +kernel
/-- Cell 11 at j = 1167: u = 1187 + 1167*4096 = 4781219, B = 2753982226, arrivals 160/122. -/
theorem cell11_arrivals :
    iter 160 2753982226 = 1 ∧ iter 122 24785840033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2753982226 ↔ P 24785840033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 2753982226 = iter 159 24785840033 := by
  decide +kernel
/-- Cell 12 at j = 1167: u = 7331 + 1167*8192 = 9567395, B = 5510819602, arrivals 156/134. -/
theorem cell12_arrivals :
    iter 156 5510819602 = 1 ∧ iter 134 49597376417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5510819602 ↔ P 49597376417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 5510819602 = iter 155 49597376417 := by
  decide +kernel
/-- Cell 13 at j = 1167: u = 3235 + 1167*16384 = 19123363, B = 11015057170, arrivals 181/227. -/
theorem cell13_arrivals :
    iter 181 11015057170 = 1 ∧ iter 227 99135514529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11015057170 ↔ P 99135514529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 11015057170 = iter 226 99135514529 := by
  decide +kernel
/-- Cell 14 at j = 1167: u = 11427 + 1167*32768 = 38251683, B = 22032969490, arrivals 125/144. -/
theorem cell14_arrivals :
    iter 125 22032969490 = 1 ∧ iter 144 198296725409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22032969490 ↔ P 198296725409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22032969490 ≠ iter k 198296725409 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1167: u = 27811 + 1167*131072 = 152988835, B = 88121569042, arrivals 100/146. -/
theorem cell16_arrivals :
    iter 100 88121569042 = 1 ∧ iter 146 793094121377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88121569042 ↔ P 793094121377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 145, value 2. -/
theorem cell16_meet : iter 145 88121569042 = iter 145 793094121377 := by
  decide +kernel
/-- Cell 17 at j = 1167: u = 224419 + 1167*262144 = 306146467, B = 176340365074, arrivals 161/161. -/
theorem cell17_arrivals :
    iter 161 176340365074 = 1 ∧ iter 161 1587063285665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176340365074 ↔ P 1587063285665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 84, value 2992583. -/
theorem cell17_meet : iter 84 176340365074 = iter 84 1587063285665 := by
  decide +kernel
/-- Cell 18 at j = 1167: u = 93347 + 1167*524288 = 611937443, B = 352475967250, arrivals 83/162. -/
theorem cell18_arrivals :
    iter 83 352475967250 = 1 ∧ iter 162 3172283705249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352475967250 ↔ P 3172283705249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 352475967250 ≠ iter k 3172283705249 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1167: u = 409824419 + 1167*452984832 = 529043123363, B = 304728839057170, arrivals 167/251. -/
theorem cell28_arrivals :
    iter 167 304728839057170 = 1 ∧ iter 251 2742559551514529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304728839057170 ↔ P 2742559551514529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 250, value 2. -/
theorem cell28_meet : iter 250 304728839057170 = iter 250 2742559551514529 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1167: [0, 1, 2, 3, 4, 9, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1344466 ≠ iter k 12100193 ∧
    iter k 2689426 ≠ iter k 24204833 ∧
    iter k 5381650 ≠ iter k 48434849 ∧
    iter k 10761490 ≠ iter k 96853409 ∧
    iter k 21521170 ≠ iter k 193690529 ∧
    iter k 688713490 ≠ iter k 6198421409 ∧
    iter k 22032969490 ≠ iter k 198296725409 ∧
    iter k 352475967250 ≠ iter k 3172283705249 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1167
