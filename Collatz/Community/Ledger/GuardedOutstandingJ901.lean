set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 901.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 901, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 901 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 901.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ901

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










/-- Cell 0 at j = 901: u = 0 + 901*2 = 1802, B = 1038034, arrivals 55/147. -/
theorem cell0_arrivals :
    iter 55 1038034 = 1 ∧ iter 147 9342305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1038034 ↔ P 9342305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 1038034 = iter 146 9342305 := by
  decide +kernel
/-- Cell 1 at j = 901: u = 1 + 901*4 = 3605, B = 2076562, arrivals 129/148. -/
theorem cell1_arrivals :
    iter 129 2076562 = 1 ∧ iter 148 18689057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2076562 ↔ P 18689057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2076562 ≠ iter k 18689057 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 901: u = 7 + 901*8 = 7215, B = 4155922, arrivals 195/106. -/
theorem cell2_arrivals :
    iter 195 4155922 = 1 ∧ iter 106 37403297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4155922 ↔ P 37403297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4155922 ≠ iter k 37403297 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 901: u = 11 + 901*16 = 14427, B = 8310034, arrivals 112/123. -/
theorem cell3_arrivals :
    iter 112 8310034 = 1 ∧ iter 123 74790305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8310034 ↔ P 74790305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8310034 ≠ iter k 74790305 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 901: u = 19 + 901*32 = 28851, B = 16618258, arrivals 151/151. -/
theorem cell4_arrivals :
    iter 151 16618258 = 1 ∧ iter 151 149564321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16618258 ↔ P 149564321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 63, value 3341. -/
theorem cell4_meet : iter 63 16618258 = iter 63 149564321 := by
  decide +kernel
/-- Cell 5 at j = 901: u = 3 + 901*64 = 57667, B = 33216274, arrivals 109/190. -/
theorem cell5_arrivals :
    iter 109 33216274 = 1 ∧ iter 190 298946465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33216274 ↔ P 298946465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 33216274 ≠ iter k 298946465 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 901: u = 99 + 901*128 = 115427, B = 66486034, arrivals 180/126. -/
theorem cell6_arrivals :
    iter 180 66486034 = 1 ∧ iter 126 598374305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66486034 ↔ P 598374305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 66486034 = iter 179 598374305 := by
  decide +kernel
/-- Cell 7 at j = 901: u = 35 + 901*256 = 230691, B = 132878098, arrivals 322/154. -/
theorem cell7_arrivals :
    iter 322 132878098 = 1 ∧ iter 154 1195902881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132878098 ↔ P 1195902881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 321, value 2. -/
theorem cell7_meet : iter 321 132878098 = iter 321 1195902881 := by
  decide +kernel
/-- Cell 8 at j = 901: u = 419 + 901*512 = 461731, B = 265957138, arrivals 128/147. -/
theorem cell8_arrivals :
    iter 128 265957138 = 1 ∧ iter 147 2393614241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265957138 ↔ P 2393614241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 265957138 ≠ iter k 2393614241 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 901: u = 675 + 901*1024 = 923299, B = 531820306, arrivals 129/175. -/
theorem cell9_arrivals :
    iter 129 531820306 = 1 ∧ iter 175 4786382753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531820306 ↔ P 4786382753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 174, value 2. -/
theorem cell9_meet : iter 174 531820306 = iter 174 4786382753 := by
  decide +kernel
/-- Cell 10 at j = 901: u = 163 + 901*2048 = 1845411, B = 1062956818, arrivals 157/92. -/
theorem cell10_arrivals :
    iter 157 1062956818 = 1 ∧ iter 92 9566611361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062956818 ↔ P 9566611361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1062956818 ≠ iter k 9566611361 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 901: u = 1187 + 901*4096 = 3691683, B = 2126409490, arrivals 177/147. -/
theorem cell11_arrivals :
    iter 177 2126409490 = 1 ∧ iter 147 19137685409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2126409490 ↔ P 19137685409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 2126409490 = iter 176 19137685409 := by
  decide +kernel
/-- Cell 12 at j = 901: u = 7331 + 901*8192 = 7388323, B = 4255674130, arrivals 159/116. -/
theorem cell12_arrivals :
    iter 159 4255674130 = 1 ∧ iter 116 38301067169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4255674130 ↔ P 38301067169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4255674130 ≠ iter k 38301067169 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 901: u = 3235 + 901*16384 = 14765219, B = 8504766226, arrivals 179/179. -/
theorem cell13_arrivals :
    iter 179 8504766226 = 1 ∧ iter 179 76542896033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8504766226 ↔ P 76542896033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 109, value 2288. -/
theorem cell13_meet : iter 109 8504766226 = iter 109 76542896033 := by
  decide +kernel
/-- Cell 14 at j = 901: u = 11427 + 901*32768 = 29535395, B = 17012387602, arrivals 188/69. -/
theorem cell14_arrivals :
    iter 188 17012387602 = 1 ∧ iter 69 153111488417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17012387602 ↔ P 153111488417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17012387602 ≠ iter k 153111488417 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 901: u = 27811 + 901*131072 = 118123683, B = 68039241490, arrivals 98/182. -/
theorem cell16_arrivals :
    iter 98 68039241490 = 1 ∧ iter 182 612353173409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68039241490 ↔ P 612353173409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 68039241490 = iter 181 612353173409 := by
  decide +kernel
/-- Cell 17 at j = 901: u = 224419 + 901*262144 = 236416163, B = 136175709970, arrivals 164/205. -/
theorem cell17_arrivals :
    iter 164 136175709970 = 1 ∧ iter 205 1225581389729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136175709970 ↔ P 1225581389729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 136175709970 ≠ iter k 1225581389729 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 901: u = 93347 + 901*524288 = 472476835, B = 272146657042, arrivals 165/195. -/
theorem cell18_arrivals :
    iter 165 272146657042 = 1 ∧ iter 195 2449319913377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272146657042 ↔ P 2449319913377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 272146657042 = iter 194 2449319913377 := by
  decide +kernel
/-- Cell 28 at j = 901: u = 409824419 + 901*452984832 = 408549158051, B = 235324315037458, arrivals 178/319. -/
theorem cell28_arrivals :
    iter 178 235324315037458 = 1 ∧ iter 319 2117918835337121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235324315037458 ↔ P 2117918835337121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 235324315037458 ≠ iter k 2117918835337121 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 901: [1, 2, 3, 5, 8, 10, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2076562 ≠ iter k 18689057 ∧
    iter k 4155922 ≠ iter k 37403297 ∧
    iter k 8310034 ≠ iter k 74790305 ∧
    iter k 33216274 ≠ iter k 298946465 ∧
    iter k 265957138 ≠ iter k 2393614241 ∧
    iter k 1062956818 ≠ iter k 9566611361 ∧
    iter k 4255674130 ≠ iter k 38301067169 ∧
    iter k 17012387602 ≠ iter k 153111488417 ∧
    iter k 136175709970 ≠ iter k 1225581389729 ∧
    iter k 235324315037458 ≠ iter k 2117918835337121 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ901
