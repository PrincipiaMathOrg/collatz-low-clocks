set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2286.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2286, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2286 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2286.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2286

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










/-- Cell 0 at j = 2286: u = 0 + 2286*2 = 4572, B = 2633554, arrivals 131/131. -/
theorem cell0_arrivals :
    iter 131 2633554 = 1 ∧ iter 131 23701985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2633554 ↔ P 23701985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 47, value 428105. -/
theorem cell0_meet : iter 47 2633554 = iter 47 23701985 := by
  decide +kernel
/-- Cell 1 at j = 2286: u = 1 + 2286*4 = 9145, B = 5267602, arrivals 124/105. -/
theorem cell1_arrivals :
    iter 124 5267602 = 1 ∧ iter 105 47408417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5267602 ↔ P 47408417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5267602 ≠ iter k 47408417 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2286: u = 7 + 2286*8 = 18295, B = 10538002, arrivals 101/90. -/
theorem cell2_arrivals :
    iter 101 10538002 = 1 ∧ iter 90 94842017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10538002 ↔ P 94842017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10538002 ≠ iter k 94842017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2286: u = 11 + 2286*16 = 36587, B = 21074194, arrivals 88/153. -/
theorem cell3_arrivals :
    iter 88 21074194 = 1 ∧ iter 153 189667745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21074194 ↔ P 189667745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21074194 ≠ iter k 189667745 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2286: u = 19 + 2286*32 = 73171, B = 42146578, arrivals 89/103. -/
theorem cell4_arrivals :
    iter 89 42146578 = 1 ∧ iter 103 379319201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42146578 ↔ P 379319201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 102, value 2. -/
theorem cell4_meet : iter 102 42146578 = iter 102 379319201 := by
  decide +kernel
/-- Cell 5 at j = 2286: u = 3 + 2286*64 = 146307, B = 84272914, arrivals 136/193. -/
theorem cell5_arrivals :
    iter 136 84272914 = 1 ∧ iter 193 758456225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84272914 ↔ P 758456225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 84272914 ≠ iter k 758456225 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2286: u = 99 + 2286*128 = 292707, B = 168599314, arrivals 159/159. -/
theorem cell6_arrivals :
    iter 159 168599314 = 1 ∧ iter 159 1517393825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168599314 ↔ P 1517393825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 61, value 45164. -/
theorem cell6_meet : iter 61 168599314 = iter 61 1517393825 := by
  decide +kernel
/-- Cell 7 at j = 2286: u = 35 + 2286*256 = 585251, B = 337104658, arrivals 138/57. -/
theorem cell7_arrivals :
    iter 138 337104658 = 1 ∧ iter 57 3033941921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337104658 ↔ P 3033941921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 337104658 ≠ iter k 3033941921 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2286: u = 419 + 2286*512 = 1170851, B = 674410258, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 674410258 = 1 ∧ iter 150 6069692321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 674410258 ↔ P 6069692321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 75956825. -/
theorem cell8_meet : iter 19 674410258 = iter 19 6069692321 := by
  decide +kernel
/-- Cell 9 at j = 2286: u = 675 + 2286*1024 = 2341539, B = 1348726546, arrivals 151/151. -/
theorem cell9_arrivals :
    iter 151 1348726546 = 1 ∧ iter 151 12138538913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1348726546 ↔ P 12138538913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 9011828. -/
theorem cell9_meet : iter 31 1348726546 = iter 31 12138538913 := by
  decide +kernel
/-- Cell 10 at j = 2286: u = 163 + 2286*2048 = 4681891, B = 2696769298, arrivals 198/198. -/
theorem cell10_arrivals :
    iter 198 2696769298 = 1 ∧ iter 198 24270923681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2696769298 ↔ P 24270923681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 120, value 776. -/
theorem cell10_meet : iter 120 2696769298 = iter 120 24270923681 := by
  decide +kernel
/-- Cell 11 at j = 2286: u = 1187 + 2286*4096 = 9364643, B = 5394034450, arrivals 126/126. -/
theorem cell11_arrivals :
    iter 126 5394034450 = 1 ∧ iter 126 48546310049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5394034450 ↔ P 48546310049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 2138204. -/
theorem cell11_meet : iter 43 5394034450 = iter 43 48546310049 := by
  decide +kernel
/-- Cell 12 at j = 2286: u = 7331 + 2286*8192 = 18734243, B = 10790924050, arrivals 111/200. -/
theorem cell12_arrivals :
    iter 111 10790924050 = 1 ∧ iter 200 97118316449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10790924050 ↔ P 97118316449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10790924050 ≠ iter k 97118316449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2286: u = 3235 + 2286*16384 = 37457059, B = 21575266066, arrivals 163/201. -/
theorem cell13_arrivals :
    iter 163 21575266066 = 1 ∧ iter 201 194177394593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21575266066 ↔ P 194177394593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 21575266066 = iter 200 194177394593 := by
  decide +kernel
/-- Cell 14 at j = 2286: u = 11427 + 2286*32768 = 74919075, B = 43153387282, arrivals 129/183. -/
theorem cell14_arrivals :
    iter 129 43153387282 = 1 ∧ iter 183 388380485537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43153387282 ↔ P 388380485537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 182, value 2. -/
theorem cell14_meet : iter 182 43153387282 = iter 182 388380485537 := by
  decide +kernel
/-- Cell 16 at j = 2286: u = 27811 + 2286*131072 = 299658403, B = 172603240210, arrivals 166/166. -/
theorem cell16_arrivals :
    iter 166 172603240210 = 1 ∧ iter 166 1553429161889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172603240210 ↔ P 1553429161889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 54, value 73063937. -/
theorem cell16_meet : iter 54 172603240210 = iter 54 1553429161889 := by
  decide +kernel
/-- Cell 17 at j = 2286: u = 224419 + 2286*262144 = 599485603, B = 345303707410, arrivals 167/151. -/
theorem cell17_arrivals :
    iter 167 345303707410 = 1 ∧ iter 151 3107733366689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345303707410 ↔ P 3107733366689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 166, value 2. -/
theorem cell17_meet : iter 166 345303707410 = iter 166 3107733366689 := by
  decide +kernel
/-- Cell 18 at j = 2286: u = 93347 + 2286*524288 = 1198615715, B = 690402651922, arrivals 198/198. -/
theorem cell18_arrivals :
    iter 198 690402651922 = 1 ∧ iter 198 6213623867297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690402651922 ↔ P 6213623867297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 134, value 26453. -/
theorem cell18_meet : iter 134 690402651922 = iter 134 6213623867297 := by
  decide +kernel
/-- Cell 28 at j = 2286: u = 409824419 + 2286*452984832 = 1035933150371, B = 596697494613778, arrivals 176/176. -/
theorem cell28_arrivals :
    iter 176 596697494613778 = 1 ∧ iter 176 5370277451524001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596697494613778 ↔ P 5370277451524001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 117, value 152236928. -/
theorem cell28_meet : iter 117 596697494613778 = iter 117 5370277451524001 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2286: [1, 2, 3, 5, 7, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5267602 ≠ iter k 47408417 ∧
    iter k 10538002 ≠ iter k 94842017 ∧
    iter k 21074194 ≠ iter k 189667745 ∧
    iter k 84272914 ≠ iter k 758456225 ∧
    iter k 337104658 ≠ iter k 3033941921 ∧
    iter k 10790924050 ≠ iter k 97118316449 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2286
