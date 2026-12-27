set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3069.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3069, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3069 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3069.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3069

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










/-- Cell 0 at j = 3069: u = 0 + 3069*2 = 6138, B = 3535570, arrivals 125/87. -/
theorem cell0_arrivals :
    iter 125 3535570 = 1 ∧ iter 87 31820129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3535570 ↔ P 31820129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3535570 = iter 124 31820129 := by
  decide +kernel
/-- Cell 1 at j = 3069: u = 1 + 3069*4 = 12277, B = 7071634, arrivals 53/191. -/
theorem cell1_arrivals :
    iter 53 7071634 = 1 ∧ iter 191 63644705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7071634 ↔ P 63644705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 190, value 2. -/
theorem cell1_meet : iter 190 7071634 = iter 190 63644705 := by
  decide +kernel
/-- Cell 2 at j = 3069: u = 7 + 3069*8 = 24559, B = 14146066, arrivals 154/184. -/
theorem cell2_arrivals :
    iter 154 14146066 = 1 ∧ iter 184 127314593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14146066 ↔ P 127314593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 183, value 2. -/
theorem cell2_meet : iter 183 14146066 = iter 183 127314593 := by
  decide +kernel
/-- Cell 3 at j = 3069: u = 11 + 3069*16 = 49115, B = 28290322, arrivals 117/117. -/
theorem cell3_arrivals :
    iter 117 28290322 = 1 ∧ iter 117 254612897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28290322 ↔ P 254612897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 1593128. -/
theorem cell3_meet : iter 20 28290322 = iter 20 254612897 := by
  decide +kernel
/-- Cell 4 at j = 3069: u = 19 + 3069*32 = 98227, B = 56578834, arrivals 156/91. -/
theorem cell4_arrivals :
    iter 156 56578834 = 1 ∧ iter 91 509209505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56578834 ↔ P 509209505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 56578834 ≠ iter k 509209505 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3069: u = 3 + 3069*64 = 196419, B = 113137426, arrivals 122/92. -/
theorem cell5_arrivals :
    iter 122 113137426 = 1 ∧ iter 92 1018236833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113137426 ↔ P 1018236833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 121, value 2. -/
theorem cell5_meet : iter 121 113137426 = iter 121 1018236833 := by
  decide +kernel
/-- Cell 6 at j = 3069: u = 99 + 3069*128 = 392931, B = 226328338, arrivals 93/177. -/
theorem cell6_arrivals :
    iter 93 226328338 = 1 ∧ iter 177 2036955041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226328338 ↔ P 2036955041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 226328338 = iter 176 2036955041 := by
  decide +kernel
/-- Cell 7 at j = 3069: u = 35 + 3069*256 = 785699, B = 452562706, arrivals 113/197. -/
theorem cell7_arrivals :
    iter 113 452562706 = 1 ∧ iter 197 4073064353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452562706 ↔ P 4073064353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 196, value 2. -/
theorem cell7_meet : iter 196 452562706 = iter 196 4073064353 := by
  decide +kernel
/-- Cell 8 at j = 3069: u = 419 + 3069*512 = 1571747, B = 905326354, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 905326354 = 1 ∧ iter 95 8147937185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905326354 ↔ P 8147937185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 53, value 28388. -/
theorem cell8_meet : iter 53 905326354 = iter 53 8147937185 := by
  decide +kernel
/-- Cell 9 at j = 3069: u = 675 + 3069*1024 = 3143331, B = 1810558738, arrivals 96/115. -/
theorem cell9_arrivals :
    iter 96 1810558738 = 1 ∧ iter 115 16295028641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1810558738 ↔ P 16295028641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1810558738 ≠ iter k 16295028641 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3069: u = 163 + 3069*2048 = 6285475, B = 3620433682, arrivals 97/246. -/
theorem cell10_arrivals :
    iter 97 3620433682 = 1 ∧ iter 246 32583903137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3620433682 ↔ P 32583903137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3620433682 ≠ iter k 32583903137 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3069: u = 1187 + 3069*4096 = 12571811, B = 7241363218, arrivals 239/201. -/
theorem cell11_arrivals :
    iter 239 7241363218 = 1 ∧ iter 201 65172268961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7241363218 ↔ P 65172268961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 238, value 2. -/
theorem cell11_meet : iter 238 7241363218 = iter 238 65172268961 := by
  decide +kernel
/-- Cell 12 at j = 3069: u = 7331 + 3069*8192 = 25148579, B = 14485581586, arrivals 164/286. -/
theorem cell12_arrivals :
    iter 164 14485581586 = 1 ∧ iter 286 130370234273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14485581586 ↔ P 130370234273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 285, value 2. -/
theorem cell12_meet : iter 285 14485581586 = iter 285 130370234273 := by
  decide +kernel
/-- Cell 13 at j = 3069: u = 3235 + 3069*16384 = 50285731, B = 28964581138, arrivals 127/127. -/
theorem cell13_arrivals :
    iter 127 28964581138 = 1 ∧ iter 127 260681230241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28964581138 ↔ P 260681230241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 61, value 95789. -/
theorem cell13_meet : iter 61 28964581138 = iter 61 260681230241 := by
  decide +kernel
/-- Cell 14 at j = 3069: u = 11427 + 3069*32768 = 100576419, B = 57932017426, arrivals 185/185. -/
theorem cell14_arrivals :
    iter 185 57932017426 = 1 ∧ iter 185 521388156833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57932017426 ↔ P 521388156833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 67, value 727427. -/
theorem cell14_meet : iter 67 57932017426 = iter 67 521388156833 := by
  decide +kernel
/-- Cell 16 at j = 3069: u = 27811 + 3069*131072 = 402287779, B = 231717760786, arrivals 206/133. -/
theorem cell16_arrivals :
    iter 206 231717760786 = 1 ∧ iter 133 2085459847073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231717760786 ↔ P 2085459847073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 231717760786 ≠ iter k 2085459847073 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3069: u = 224419 + 3069*262144 = 804744355, B = 463532748562, arrivals 104/161. -/
theorem cell17_arrivals :
    iter 104 463532748562 = 1 ∧ iter 161 4171794737057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463532748562 ↔ P 4171794737057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 463532748562 ≠ iter k 4171794737057 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3069: u = 93347 + 3069*524288 = 1609133219, B = 926860734226, arrivals 208/200. -/
theorem cell18_arrivals :
    iter 208 926860734226 = 1 ∧ iter 200 8341746608033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 926860734226 ↔ P 8341746608033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 926860734226 = iter 207 8341746608033 := by
  decide +kernel
/-- Cell 28 at j = 3069: u = 409824419 + 3069*452984832 = 1390620273827, B = 800997277724434, arrivals 259/259. -/
theorem cell28_arrivals :
    iter 259 800997277724434 = 1 ∧ iter 259 7208975499519905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800997277724434 ↔ P 7208975499519905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 66, value 2235058877. -/
theorem cell28_meet : iter 66 800997277724434 = iter 66 7208975499519905 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3069: [4, 9, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 56578834 ≠ iter k 509209505 ∧
    iter k 1810558738 ≠ iter k 16295028641 ∧
    iter k 3620433682 ≠ iter k 32583903137 ∧
    iter k 231717760786 ≠ iter k 2085459847073 ∧
    iter k 463532748562 ≠ iter k 4171794737057 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3069
