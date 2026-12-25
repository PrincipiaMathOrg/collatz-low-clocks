set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2602.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2602, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2602 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2602.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2602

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










/-- Cell 0 at j = 2602: u = 0 + 2602*2 = 5204, B = 2997586, arrivals 120/109. -/
theorem cell0_arrivals :
    iter 120 2997586 = 1 ∧ iter 109 26978273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2997586 ↔ P 26978273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2997586 ≠ iter k 26978273 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2602: u = 1 + 2602*4 = 10409, B = 5995666, arrivals 140/140. -/
theorem cell1_arrivals :
    iter 140 5995666 = 1 ∧ iter 140 53960993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5995666 ↔ P 53960993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 65, value 2711. -/
theorem cell1_meet : iter 65 5995666 = iter 65 53960993 := by
  decide +kernel
/-- Cell 2 at j = 2602: u = 7 + 2602*8 = 20823, B = 11994130, arrivals 95/168. -/
theorem cell2_arrivals :
    iter 95 11994130 = 1 ∧ iter 168 107947169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11994130 ↔ P 107947169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11994130 ≠ iter k 107947169 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2602: u = 11 + 2602*16 = 41643, B = 23986450, arrivals 169/112. -/
theorem cell3_arrivals :
    iter 169 23986450 = 1 ∧ iter 112 215878049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23986450 ↔ P 215878049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23986450 ≠ iter k 215878049 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2602: u = 19 + 2602*32 = 83283, B = 47971090, arrivals 97/143. -/
theorem cell4_arrivals :
    iter 97 47971090 = 1 ∧ iter 143 431739809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47971090 ↔ P 431739809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 47971090 = iter 142 431739809 := by
  decide +kernel
/-- Cell 5 at j = 2602: u = 3 + 2602*64 = 166531, B = 95921938, arrivals 98/198. -/
theorem cell5_arrivals :
    iter 98 95921938 = 1 ∧ iter 198 863297441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95921938 ↔ P 863297441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 197, value 2. -/
theorem cell5_meet : iter 197 95921938 = iter 197 863297441 := by
  decide +kernel
/-- Cell 6 at j = 2602: u = 99 + 2602*128 = 333155, B = 191897362, arrivals 99/99. -/
theorem cell6_arrivals :
    iter 99 191897362 = 1 ∧ iter 99 1727076257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191897362 ↔ P 1727076257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 16209623. -/
theorem cell6_meet : iter 21 191897362 = iter 21 1727076257 := by
  decide +kernel
/-- Cell 7 at j = 2602: u = 35 + 2602*256 = 666147, B = 383700754, arrivals 168/84. -/
theorem cell7_arrivals :
    iter 168 383700754 = 1 ∧ iter 84 3453306785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383700754 ↔ P 3453306785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 167, value 2. -/
theorem cell7_meet : iter 167 383700754 = iter 167 3453306785 := by
  decide +kernel
/-- Cell 8 at j = 2602: u = 419 + 2602*512 = 1332643, B = 767602450, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 767602450 = 1 ∧ iter 117 6908422049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767602450 ↔ P 6908422049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 194518766. -/
theorem cell8_meet : iter 21 767602450 = iter 21 6908422049 := by
  decide +kernel
/-- Cell 9 at j = 2602: u = 675 + 2602*1024 = 2665123, B = 1535110930, arrivals 259/194. -/
theorem cell9_arrivals :
    iter 259 1535110930 = 1 ∧ iter 194 13815998369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1535110930 ↔ P 13815998369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1535110930 ≠ iter k 13815998369 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2602: u = 163 + 2602*2048 = 5329059, B = 3069538066, arrivals 119/119. -/
theorem cell10_arrivals :
    iter 119 3069538066 = 1 ∧ iter 119 27625842593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3069538066 ↔ P 27625842593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 42, value 21901853. -/
theorem cell10_meet : iter 42 3069538066 = iter 42 27625842593 := by
  decide +kernel
/-- Cell 11 at j = 2602: u = 1187 + 2602*4096 = 10658979, B = 6139571986, arrivals 158/158. -/
theorem cell11_arrivals :
    iter 158 6139571986 = 1 ∧ iter 158 55256147873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6139571986 ↔ P 55256147873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 124, value 8930. -/
theorem cell11_meet : iter 124 6139571986 = iter 124 55256147873 := by
  decide +kernel
/-- Cell 12 at j = 2602: u = 7331 + 2602*8192 = 21322915, B = 12281999122, arrivals 197/197. -/
theorem cell12_arrivals :
    iter 197 12281999122 = 1 ∧ iter 197 110537992097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12281999122 ↔ P 110537992097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 114, value 929. -/
theorem cell12_meet : iter 114 12281999122 = iter 114 110537992097 := by
  decide +kernel
/-- Cell 13 at j = 2602: u = 3235 + 2602*16384 = 42634403, B = 24557416210, arrivals 122/225. -/
theorem cell13_arrivals :
    iter 122 24557416210 = 1 ∧ iter 225 221016745889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24557416210 ↔ P 221016745889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24557416210 ≠ iter k 221016745889 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2602: u = 11427 + 2602*32768 = 85273763, B = 49117687570, arrivals 291/264. -/
theorem cell14_arrivals :
    iter 291 49117687570 = 1 ∧ iter 264 442059188129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49117687570 ↔ P 442059188129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49117687570 ≠ iter k 442059188129 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2602: u = 27811 + 2602*131072 = 341077155, B = 196460441362, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 196460441362 = 1 ∧ iter 163 1768143972257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196460441362 ↔ P 1768143972257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 138448379. -/
theorem cell16_meet : iter 39 196460441362 = iter 39 1768143972257 := by
  decide +kernel
/-- Cell 17 at j = 2602: u = 224419 + 2602*262144 = 682323107, B = 393018109714, arrivals 202/178. -/
theorem cell17_arrivals :
    iter 202 393018109714 = 1 ∧ iter 178 3537162987425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393018109714 ↔ P 3537162987425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 393018109714 = iter 201 3537162987425 := by
  decide +kernel
/-- Cell 18 at j = 2602: u = 93347 + 2602*524288 = 1364290723, B = 785831456530, arrivals 165/268. -/
theorem cell18_arrivals :
    iter 165 785831456530 = 1 ∧ iter 268 7072483108769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 785831456530 ↔ P 7072483108769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 785831456530 ≠ iter k 7072483108769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2602: u = 409824419 + 2602*452984832 = 1179076357283, B = 679147981795090, arrivals 216/238. -/
theorem cell28_arrivals :
    iter 216 679147981795090 = 1 ∧ iter 238 6112331836155809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 679147981795090 ↔ P 6112331836155809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 237, value 2. -/
theorem cell28_meet : iter 237 679147981795090 = iter 237 6112331836155809 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2602: [0, 2, 3, 9, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2997586 ≠ iter k 26978273 ∧
    iter k 11994130 ≠ iter k 107947169 ∧
    iter k 23986450 ≠ iter k 215878049 ∧
    iter k 1535110930 ≠ iter k 13815998369 ∧
    iter k 24557416210 ≠ iter k 221016745889 ∧
    iter k 49117687570 ≠ iter k 442059188129 ∧
    iter k 785831456530 ≠ iter k 7072483108769 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2602
