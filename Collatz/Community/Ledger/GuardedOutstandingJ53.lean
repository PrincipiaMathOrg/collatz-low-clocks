set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 53.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 53, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 53 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 53.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ53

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










/-- Cell 0 at j = 53: u = 0 + 53*2 = 106, B = 61138, arrivals 51/59. -/
theorem cell0_arrivals :
    iter 51 61138 = 1 ∧ iter 59 550241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61138 ↔ P 550241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 58, value 2. -/
theorem cell0_meet : iter 58 61138 = iter 58 550241 := by
  decide +kernel
/-- Cell 1 at j = 53: u = 1 + 53*4 = 213, B = 122770, arrivals 52/136. -/
theorem cell1_arrivals :
    iter 52 122770 = 1 ∧ iter 136 1104929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122770 ↔ P 1104929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 122770 = iter 135 1104929 := by
  decide +kernel
/-- Cell 2 at j = 53: u = 7 + 53*8 = 431, B = 248338, arrivals 80/83. -/
theorem cell2_arrivals :
    iter 80 248338 = 1 ∧ iter 83 2235041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248338 ↔ P 2235041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 248338 ≠ iter k 2235041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 53: u = 11 + 53*16 = 859, B = 494866, arrivals 111/81. -/
theorem cell3_arrivals :
    iter 111 494866 = 1 ∧ iter 81 4453793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494866 ↔ P 4453793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 110, value 2. -/
theorem cell3_meet : iter 110 494866 = iter 110 4453793 := by
  decide +kernel
/-- Cell 4 at j = 53: u = 19 + 53*32 = 1715, B = 987922, arrivals 128/120. -/
theorem cell4_arrivals :
    iter 128 987922 = 1 ∧ iter 120 8891297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 987922 ↔ P 8891297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 127, value 2. -/
theorem cell4_meet : iter 127 987922 = iter 127 8891297 := by
  decide +kernel
/-- Cell 5 at j = 53: u = 3 + 53*64 = 3395, B = 1955602, arrivals 102/67. -/
theorem cell5_arrivals :
    iter 102 1955602 = 1 ∧ iter 67 17600417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1955602 ↔ P 17600417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 1955602 ≠ iter k 17600417 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 53: u = 99 + 53*128 = 6883, B = 3964690, arrivals 114/65. -/
theorem cell6_arrivals :
    iter 114 3964690 = 1 ∧ iter 65 35682209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3964690 ↔ P 35682209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 3964690 ≠ iter k 35682209 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 53: u = 35 + 53*256 = 13603, B = 7835410, arrivals 188/66. -/
theorem cell7_arrivals :
    iter 188 7835410 = 1 ∧ iter 66 70518689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7835410 ↔ P 70518689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 187, value 2. -/
theorem cell7_meet : iter 187 7835410 = iter 187 70518689 := by
  decide +kernel
/-- Cell 8 at j = 53: u = 419 + 53*512 = 27555, B = 15871762, arrivals 86/86. -/
theorem cell8_arrivals :
    iter 86 15871762 = 1 ∧ iter 86 142845857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15871762 ↔ P 142845857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 46, value 2360. -/
theorem cell8_meet : iter 46 15871762 = iter 46 142845857 := by
  decide +kernel
/-- Cell 9 at j = 53: u = 675 + 53*1024 = 54947, B = 31649554, arrivals 101/71. -/
theorem cell9_arrivals :
    iter 101 31649554 = 1 ∧ iter 71 284845985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31649554 ↔ P 284845985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 100, value 2. -/
theorem cell9_meet : iter 100 31649554 = iter 100 284845985 := by
  decide +kernel
/-- Cell 10 at j = 53: u = 163 + 53*2048 = 108707, B = 62615314, arrivals 164/191. -/
theorem cell10_arrivals :
    iter 164 62615314 = 1 ∧ iter 191 563537825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62615314 ↔ P 563537825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 62615314 ≠ iter k 563537825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 53: u = 1187 + 53*4096 = 218275, B = 125726482, arrivals 73/73. -/
theorem cell11_arrivals :
    iter 73 125726482 = 1 ∧ iter 73 1131538337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125726482 ↔ P 1131538337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 99677. -/
theorem cell11_meet : iter 42 125726482 = iter 42 1131538337 := by
  decide +kernel
/-- Cell 12 at j = 53: u = 7331 + 53*8192 = 441507, B = 254308114, arrivals 90/155. -/
theorem cell12_arrivals :
    iter 90 254308114 = 1 ∧ iter 155 2288773025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254308114 ↔ P 2288773025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 254308114 ≠ iter k 2288773025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 53: u = 3235 + 53*16384 = 871587, B = 502034194, arrivals 110/167. -/
theorem cell13_arrivals :
    iter 110 502034194 = 1 ∧ iter 167 4518307745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502034194 ↔ P 4518307745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 502034194 ≠ iter k 4518307745 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 53: u = 11427 + 53*32768 = 1748131, B = 1006923538, arrivals 168/214. -/
theorem cell14_arrivals :
    iter 168 1006923538 = 1 ∧ iter 214 9062311841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006923538 ↔ P 9062311841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 213, value 2. -/
theorem cell14_meet : iter 213 1006923538 = iter 213 9062311841 := by
  decide +kernel
/-- Cell 16 at j = 53: u = 27811 + 53*131072 = 6974627, B = 4017385234, arrivals 75/132. -/
theorem cell16_arrivals :
    iter 75 4017385234 = 1 ∧ iter 132 36156467105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4017385234 ↔ P 36156467105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 4017385234 ≠ iter k 36156467105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 53: u = 224419 + 53*262144 = 14118051, B = 8131997458, arrivals 95/179. -/
theorem cell17_arrivals :
    iter 95 8131997458 = 1 ∧ iter 179 73187977121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8131997458 ↔ P 73187977121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 8131997458 = iter 178 73187977121 := by
  decide +kernel
/-- Cell 18 at j = 53: u = 93347 + 53*524288 = 27880611, B = 16059232018, arrivals 115/191. -/
theorem cell18_arrivals :
    iter 115 16059232018 = 1 ∧ iter 191 144533088161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16059232018 ↔ P 144533088161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 16059232018 = iter 190 144533088161 := by
  decide +kernel
/-- Cell 28 at j = 53: u = 409824419 + 53*452984832 = 24418020515, B = 14064779816722, arrivals 166/177. -/
theorem cell28_arrivals :
    iter 166 14064779816722 = 1 ∧ iter 177 126583018350497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14064779816722 ↔ P 126583018350497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 14064779816722 ≠ iter k 126583018350497 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 53: [2, 5, 6, 10, 12, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 248338 ≠ iter k 2235041 ∧
    iter k 1955602 ≠ iter k 17600417 ∧
    iter k 3964690 ≠ iter k 35682209 ∧
    iter k 62615314 ≠ iter k 563537825 ∧
    iter k 254308114 ≠ iter k 2288773025 ∧
    iter k 502034194 ≠ iter k 4518307745 ∧
    iter k 4017385234 ≠ iter k 36156467105 ∧
    iter k 14064779816722 ≠ iter k 126583018350497 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ53
