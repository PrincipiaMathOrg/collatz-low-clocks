set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3582.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3582, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3582 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3582.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3582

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










/-- Cell 0 at j = 3582: u = 0 + 3582*2 = 7164, B = 4126546, arrivals 149/141. -/
theorem cell0_arrivals :
    iter 149 4126546 = 1 ∧ iter 141 37138913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4126546 ↔ P 37138913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4126546 = iter 148 37138913 := by
  decide +kernel
/-- Cell 1 at j = 3582: u = 1 + 3582*4 = 14329, B = 8253586, arrivals 74/112. -/
theorem cell1_arrivals :
    iter 74 8253586 = 1 ∧ iter 112 74282273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8253586 ↔ P 74282273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 8253586 = iter 111 74282273 := by
  decide +kernel
/-- Cell 2 at j = 3582: u = 7 + 3582*8 = 28663, B = 16509970, arrivals 43/143. -/
theorem cell2_arrivals :
    iter 43 16509970 = 1 ∧ iter 143 148589729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16509970 ↔ P 148589729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 16509970 = iter 142 148589729 := by
  decide +kernel
/-- Cell 3 at j = 3582: u = 11 + 3582*16 = 57323, B = 33018130, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 33018130 = 1 ∧ iter 114 297163169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33018130 ↔ P 297163169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 95, value 200. -/
theorem cell3_meet : iter 95 33018130 = iter 95 297163169 := by
  decide +kernel
/-- Cell 4 at j = 3582: u = 19 + 3582*32 = 114643, B = 66034450, arrivals 115/115. -/
theorem cell4_arrivals :
    iter 115 66034450 = 1 ∧ iter 115 594310049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66034450 ↔ P 594310049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 57, value 31448. -/
theorem cell4_meet : iter 57 66034450 = iter 57 594310049 := by
  decide +kernel
/-- Cell 5 at j = 3582: u = 3 + 3582*64 = 229251, B = 132048658, arrivals 154/116. -/
theorem cell5_arrivals :
    iter 154 132048658 = 1 ∧ iter 116 1188437921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132048658 ↔ P 1188437921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 132048658 = iter 153 1188437921 := by
  decide +kernel
/-- Cell 6 at j = 3582: u = 99 + 3582*128 = 458595, B = 264150802, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 264150802 = 1 ∧ iter 117 2377357217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264150802 ↔ P 2377357217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 98, value 200. -/
theorem cell6_meet : iter 98 264150802 = iter 98 2377357217 := by
  decide +kernel
/-- Cell 7 at j = 3582: u = 35 + 3582*256 = 917027, B = 528207634, arrivals 202/156. -/
theorem cell7_arrivals :
    iter 202 528207634 = 1 ∧ iter 156 4753868705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528207634 ↔ P 4753868705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 201, value 2. -/
theorem cell7_meet : iter 201 528207634 = iter 201 4753868705 := by
  decide +kernel
/-- Cell 8 at j = 3582: u = 419 + 3582*512 = 1834403, B = 1056616210, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1056616210 = 1 ∧ iter 119 9509545889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1056616210 ↔ P 9509545889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 119003546. -/
theorem cell8_meet : iter 19 1056616210 = iter 19 9509545889 := by
  decide +kernel
/-- Cell 9 at j = 3582: u = 675 + 3582*1024 = 3668643, B = 2113138450, arrivals 139/204. -/
theorem cell9_arrivals :
    iter 139 2113138450 = 1 ∧ iter 204 19018246049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2113138450 ↔ P 19018246049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2113138450 ≠ iter k 19018246049 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3582: u = 163 + 3582*2048 = 7336099, B = 4225593106, arrivals 159/170. -/
theorem cell10_arrivals :
    iter 159 4225593106 = 1 ∧ iter 170 38030337953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4225593106 ↔ P 38030337953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4225593106 ≠ iter k 38030337953 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3582: u = 1187 + 3582*4096 = 14673059, B = 8451682066, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 8451682066 = 1 ∧ iter 122 76065138593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8451682066 ↔ P 76065138593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 93, value 2522. -/
theorem cell11_meet : iter 93 8451682066 = iter 93 76065138593 := by
  decide +kernel
/-- Cell 12 at j = 3582: u = 7331 + 3582*8192 = 29351075, B = 16906219282, arrivals 123/153. -/
theorem cell12_arrivals :
    iter 123 16906219282 = 1 ∧ iter 153 152155973537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16906219282 ↔ P 152155973537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 16906219282 = iter 152 152155973537 := by
  decide +kernel
/-- Cell 13 at j = 3582: u = 3235 + 3582*16384 = 58690723, B = 33805856530, arrivals 151/173. -/
theorem cell13_arrivals :
    iter 151 33805856530 = 1 ∧ iter 173 304252708769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33805856530 ↔ P 304252708769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 33805856530 = iter 172 304252708769 := by
  decide +kernel
/-- Cell 14 at j = 3582: u = 11427 + 3582*32768 = 117386403, B = 67614568210, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 67614568210 = 1 ∧ iter 155 608531113889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67614568210 ↔ P 608531113889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 95, value 11027981. -/
theorem cell14_meet : iter 95 67614568210 = iter 95 608531113889 := by
  decide +kernel
/-- Cell 16 at j = 3582: u = 27811 + 3582*131072 = 469527715, B = 270447963922, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 270447963922 = 1 ∧ iter 127 2434031675297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270447963922 ↔ P 2434031675297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 241213448. -/
theorem cell16_meet : iter 45 270447963922 = iter 45 2434031675297 := by
  decide +kernel
/-- Cell 17 at j = 3582: u = 224419 + 3582*262144 = 939224227, B = 540993154834, arrivals 147/158. -/
theorem cell17_arrivals :
    iter 147 540993154834 = 1 ∧ iter 158 4868938393505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540993154834 ↔ P 4868938393505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 540993154834 ≠ iter k 4868938393505 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3582: u = 93347 + 3582*524288 = 1878092963, B = 1081781546770, arrivals 213/167. -/
theorem cell18_arrivals :
    iter 213 1081781546770 = 1 ∧ iter 167 9736033920929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1081781546770 ↔ P 9736033920929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 1081781546770 = iter 212 9736033920929 := by
  decide +kernel
/-- Cell 28 at j = 3582: u = 409824419 + 3582*452984832 = 1623001492643, B = 934848859762450, arrivals 134/275. -/
theorem cell28_arrivals :
    iter 134 934848859762450 = 1 ∧ iter 275 8413639737862049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934848859762450 ↔ P 8413639737862049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 934848859762450 ≠ iter k 8413639737862049 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3582: [9, 10, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2113138450 ≠ iter k 19018246049 ∧
    iter k 4225593106 ≠ iter k 38030337953 ∧
    iter k 540993154834 ≠ iter k 4868938393505 ∧
    iter k 934848859762450 ≠ iter k 8413639737862049 :=
  ⟨cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3582
