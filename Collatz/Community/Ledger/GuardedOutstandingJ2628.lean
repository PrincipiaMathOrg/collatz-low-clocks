set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2628.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2628, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2628 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2628.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2628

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










/-- Cell 0 at j = 2628: u = 0 + 2628*2 = 5256, B = 3027538, arrivals 44/128. -/
theorem cell0_arrivals :
    iter 44 3027538 = 1 ∧ iter 128 27247841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3027538 ↔ P 27247841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 2. -/
theorem cell0_meet : iter 127 3027538 = iter 127 27247841 := by
  decide +kernel
/-- Cell 1 at j = 2628: u = 1 + 2628*4 = 10513, B = 6055570, arrivals 121/121. -/
theorem cell1_arrivals :
    iter 121 6055570 = 1 ∧ iter 121 54500129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6055570 ↔ P 54500129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 51212. -/
theorem cell1_meet : iter 37 6055570 = iter 37 54500129 := by
  decide +kernel
/-- Cell 2 at j = 2628: u = 7 + 2628*8 = 21031, B = 12113938, arrivals 149/149. -/
theorem cell2_arrivals :
    iter 149 12113938 = 1 ∧ iter 149 109025441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12113938 ↔ P 109025441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 37, value 34148. -/
theorem cell2_meet : iter 37 12113938 = iter 37 109025441 := by
  decide +kernel
/-- Cell 3 at j = 2628: u = 11 + 2628*16 = 42059, B = 24226066, arrivals 169/150. -/
theorem cell3_arrivals :
    iter 169 24226066 = 1 ∧ iter 150 218034593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24226066 ↔ P 218034593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24226066 ≠ iter k 218034593 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2628: u = 19 + 2628*32 = 84115, B = 48450322, arrivals 86/97. -/
theorem cell4_arrivals :
    iter 86 48450322 = 1 ∧ iter 97 436052897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48450322 ↔ P 436052897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48450322 ≠ iter k 436052897 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2628: u = 3 + 2628*64 = 168195, B = 96880402, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 96880402 = 1 ∧ iter 125 871923617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96880402 ↔ P 871923617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 31071782. -/
theorem cell5_meet : iter 27 96880402 = iter 27 871923617 := by
  decide +kernel
/-- Cell 6 at j = 2628: u = 99 + 2628*128 = 336483, B = 193814290, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 193814290 = 1 ∧ iter 134 1744328609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193814290 ↔ P 1744328609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 4092887. -/
theorem cell6_meet : iter 23 193814290 = iter 23 1744328609 := by
  decide +kernel
/-- Cell 7 at j = 2628: u = 35 + 2628*256 = 672803, B = 387534610, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 387534610 = 1 ∧ iter 149 3487811489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387534610 ↔ P 3487811489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38797220. -/
theorem cell7_meet : iter 16 387534610 = iter 16 3487811489 := by
  decide +kernel
/-- Cell 8 at j = 2628: u = 419 + 2628*512 = 1345955, B = 775270162, arrivals 193/136. -/
theorem cell8_arrivals :
    iter 193 775270162 = 1 ∧ iter 136 6977431457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 775270162 ↔ P 6977431457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 775270162 ≠ iter k 6977431457 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2628: u = 675 + 2628*1024 = 2691747, B = 1550446354, arrivals 156/137. -/
theorem cell9_arrivals :
    iter 156 1550446354 = 1 ∧ iter 137 13954017185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1550446354 ↔ P 13954017185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1550446354 ≠ iter k 13954017185 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2628: u = 163 + 2628*2048 = 5382307, B = 3100208914, arrivals 168/103. -/
theorem cell10_arrivals :
    iter 168 3100208914 = 1 ∧ iter 103 27901880225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3100208914 ↔ P 27901880225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3100208914 ≠ iter k 27901880225 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2628: u = 1187 + 2628*4096 = 10765475, B = 6200913682, arrivals 158/158. -/
theorem cell11_arrivals :
    iter 158 6200913682 = 1 ∧ iter 158 55808223137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6200913682 ↔ P 55808223137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 147316745. -/
theorem cell11_meet : iter 26 6200913682 = iter 26 55808223137 := by
  decide +kernel
/-- Cell 12 at j = 2628: u = 7331 + 2628*8192 = 21535907, B = 12404682514, arrivals 159/140. -/
theorem cell12_arrivals :
    iter 159 12404682514 = 1 ∧ iter 140 111642142625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12404682514 ↔ P 111642142625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12404682514 ≠ iter k 111642142625 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2628: u = 3235 + 2628*16384 = 43060387, B = 24802782994, arrivals 155/155. -/
theorem cell13_arrivals :
    iter 155 24802782994 = 1 ∧ iter 155 223225046945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24802782994 ↔ P 223225046945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 48, value 223982066. -/
theorem cell13_meet : iter 48 24802782994 = iter 48 223225046945 := by
  decide +kernel
/-- Cell 14 at j = 2628: u = 11427 + 2628*32768 = 86125731, B = 49608421138, arrivals 142/329. -/
theorem cell14_arrivals :
    iter 142 49608421138 = 1 ∧ iter 329 446475790241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49608421138 ↔ P 446475790241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49608421138 ≠ iter k 446475790241 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2628: u = 27811 + 2628*131072 = 344485027, B = 198423375634, arrivals 242/277. -/
theorem cell16_arrivals :
    iter 242 198423375634 = 1 ∧ iter 277 1785810380705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198423375634 ↔ P 1785810380705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 198423375634 ≠ iter k 1785810380705 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2628: u = 224419 + 2628*262144 = 689138851, B = 396943978258, arrivals 145/259. -/
theorem cell17_arrivals :
    iter 145 396943978258 = 1 ∧ iter 259 3572495804321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396943978258 ↔ P 3572495804321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 258, value 2. -/
theorem cell17_meet : iter 258 396943978258 = iter 258 3572495804321 := by
  decide +kernel
/-- Cell 18 at j = 2628: u = 93347 + 2628*524288 = 1377922211, B = 793683193618, arrivals 165/260. -/
theorem cell18_arrivals :
    iter 165 793683193618 = 1 ∧ iter 260 7143148742561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 793683193618 ↔ P 7143148742561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 793683193618 ≠ iter k 7143148742561 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2628: u = 409824419 + 2628*452984832 = 1190853962915, B = 685931882639122, arrivals 181/197. -/
theorem cell28_arrivals :
    iter 181 685931882639122 = 1 ∧ iter 197 6173386943752097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 685931882639122 ↔ P 6173386943752097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 196, value 2. -/
theorem cell28_meet : iter 196 685931882639122 = iter 196 6173386943752097 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2628: [3, 4, 8, 9, 10, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 24226066 ≠ iter k 218034593 ∧
    iter k 48450322 ≠ iter k 436052897 ∧
    iter k 775270162 ≠ iter k 6977431457 ∧
    iter k 1550446354 ≠ iter k 13954017185 ∧
    iter k 3100208914 ≠ iter k 27901880225 ∧
    iter k 12404682514 ≠ iter k 111642142625 ∧
    iter k 49608421138 ≠ iter k 446475790241 ∧
    iter k 198423375634 ≠ iter k 1785810380705 ∧
    iter k 793683193618 ≠ iter k 7143148742561 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2628
