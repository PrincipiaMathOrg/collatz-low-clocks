set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1611.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1611, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1611 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1611.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1611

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










/-- Cell 0 at j = 1611: u = 0 + 1611*2 = 3222, B = 1855954, arrivals 121/197. -/
theorem cell0_arrivals :
    iter 121 1855954 = 1 ∧ iter 197 16703585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1855954 ↔ P 16703585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 196, value 2. -/
theorem cell0_meet : iter 196 1855954 = iter 196 16703585 := by
  decide +kernel
/-- Cell 1 at j = 1611: u = 1 + 1611*4 = 6445, B = 3712402, arrivals 122/95. -/
theorem cell1_arrivals :
    iter 122 3712402 = 1 ∧ iter 95 33411617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3712402 ↔ P 33411617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3712402 ≠ iter k 33411617 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1611: u = 7 + 1611*8 = 12895, B = 7427602, arrivals 96/80. -/
theorem cell2_arrivals :
    iter 96 7427602 = 1 ∧ iter 80 66848417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7427602 ↔ P 66848417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 95, value 2. -/
theorem cell2_meet : iter 95 7427602 = iter 95 66848417 := by
  decide +kernel
/-- Cell 3 at j = 1611: u = 11 + 1611*16 = 25787, B = 14853394, arrivals 192/124. -/
theorem cell3_arrivals :
    iter 192 14853394 = 1 ∧ iter 124 133680545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14853394 ↔ P 133680545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 191, value 2. -/
theorem cell3_meet : iter 191 14853394 = iter 191 133680545 := by
  decide +kernel
/-- Cell 4 at j = 1611: u = 19 + 1611*32 = 51571, B = 29704978, arrivals 155/201. -/
theorem cell4_arrivals :
    iter 155 29704978 = 1 ∧ iter 201 267344801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29704978 ↔ P 267344801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 200, value 2. -/
theorem cell4_meet : iter 200 29704978 = iter 200 267344801 := by
  decide +kernel
/-- Cell 5 at j = 1611: u = 3 + 1611*64 = 103107, B = 59389714, arrivals 156/156. -/
theorem cell5_arrivals :
    iter 156 59389714 = 1 ∧ iter 156 534507425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59389714 ↔ P 534507425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 41, value 2542556. -/
theorem cell5_meet : iter 41 59389714 = iter 41 534507425 := by
  decide +kernel
/-- Cell 6 at j = 1611: u = 99 + 1611*128 = 206307, B = 118832914, arrivals 157/81. -/
theorem cell6_arrivals :
    iter 157 118832914 = 1 ∧ iter 81 1069496225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118832914 ↔ P 1069496225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 156, value 2. -/
theorem cell6_meet : iter 156 118832914 = iter 156 1069496225 := by
  decide +kernel
/-- Cell 7 at j = 1611: u = 35 + 1611*256 = 412451, B = 237571858, arrivals 204/101. -/
theorem cell7_arrivals :
    iter 204 237571858 = 1 ∧ iter 101 2138146721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237571858 ↔ P 2138146721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 237571858 ≠ iter k 2138146721 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1611: u = 419 + 1611*512 = 825251, B = 475344658, arrivals 86/86. -/
theorem cell8_arrivals :
    iter 86 475344658 = 1 ∧ iter 86 4278101921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475344658 ↔ P 4278101921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 39, value 3014840. -/
theorem cell8_meet : iter 39 475344658 = iter 39 4278101921 := by
  decide +kernel
/-- Cell 9 at j = 1611: u = 675 + 1611*1024 = 1650339, B = 950595346, arrivals 87/149. -/
theorem cell9_arrivals :
    iter 87 950595346 = 1 ∧ iter 149 8555358113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 950595346 ↔ P 8555358113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 148, value 2. -/
theorem cell9_meet : iter 148 950595346 = iter 148 8555358113 := by
  decide +kernel
/-- Cell 10 at j = 1611: u = 163 + 1611*2048 = 3299491, B = 1900506898, arrivals 131/131. -/
theorem cell10_arrivals :
    iter 131 1900506898 = 1 ∧ iter 131 17104562081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1900506898 ↔ P 17104562081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 59, value 8381. -/
theorem cell10_meet : iter 59 1900506898 = iter 59 17104562081 := by
  decide +kernel
/-- Cell 11 at j = 1611: u = 1187 + 1611*4096 = 6599843, B = 3801509650, arrivals 105/151. -/
theorem cell11_arrivals :
    iter 105 3801509650 = 1 ∧ iter 151 34213586849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3801509650 ↔ P 34213586849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 150, value 2. -/
theorem cell11_meet : iter 150 3801509650 = iter 150 34213586849 := by
  decide +kernel
/-- Cell 12 at j = 1611: u = 7331 + 1611*8192 = 13204643, B = 7605874450, arrivals 136/190. -/
theorem cell12_arrivals :
    iter 136 7605874450 = 1 ∧ iter 190 68452870049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7605874450 ↔ P 68452870049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 189, value 2. -/
theorem cell12_meet : iter 189 7605874450 = iter 189 68452870049 := by
  decide +kernel
/-- Cell 13 at j = 1611: u = 3235 + 1611*16384 = 26397859, B = 15205166866, arrivals 210/191. -/
theorem cell13_arrivals :
    iter 210 15205166866 = 1 ∧ iter 191 136846501793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15205166866 ↔ P 136846501793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15205166866 ≠ iter k 136846501793 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1611: u = 11427 + 1611*32768 = 52800675, B = 30413188882, arrivals 154/276. -/
theorem cell14_arrivals :
    iter 154 30413188882 = 1 ∧ iter 276 273718699937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30413188882 ↔ P 273718699937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 275, value 2. -/
theorem cell14_meet : iter 275 30413188882 = iter 275 273718699937 := by
  decide +kernel
/-- Cell 16 at j = 1611: u = 27811 + 1611*131072 = 211184803, B = 121642446610, arrivals 194/140. -/
theorem cell16_arrivals :
    iter 194 121642446610 = 1 ∧ iter 140 1094782019489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121642446610 ↔ P 1094782019489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 193, value 2. -/
theorem cell16_meet : iter 193 121642446610 = iter 193 1094782019489 := by
  decide +kernel
/-- Cell 17 at j = 1611: u = 224419 + 1611*262144 = 422538403, B = 243382120210, arrivals 168/206. -/
theorem cell17_arrivals :
    iter 168 243382120210 = 1 ∧ iter 206 2190439081889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243382120210 ↔ P 2190439081889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 205, value 2. -/
theorem cell17_meet : iter 205 243382120210 = iter 205 2190439081889 := by
  decide +kernel
/-- Cell 18 at j = 1611: u = 93347 + 1611*524288 = 844721315, B = 486559477522, arrivals 158/253. -/
theorem cell18_arrivals :
    iter 158 486559477522 = 1 ∧ iter 253 4379035297697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486559477522 ↔ P 4379035297697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 486559477522 ≠ iter k 4379035297697 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1611: u = 409824419 + 1611*452984832 = 730168388771, B = 420576991932178, arrivals 155/147. -/
theorem cell28_arrivals :
    iter 155 420576991932178 = 1 ∧ iter 147 3785192927389601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420576991932178 ↔ P 3785192927389601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 154, value 2. -/
theorem cell28_meet : iter 154 420576991932178 = iter 154 3785192927389601 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1611: [1, 7, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3712402 ≠ iter k 33411617 ∧
    iter k 237571858 ≠ iter k 2138146721 ∧
    iter k 15205166866 ≠ iter k 136846501793 ∧
    iter k 486559477522 ≠ iter k 4379035297697 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1611
