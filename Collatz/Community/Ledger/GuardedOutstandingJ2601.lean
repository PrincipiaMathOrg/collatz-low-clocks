set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2601.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2601, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2601 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2601.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2601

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










/-- Cell 0 at j = 2601: u = 0 + 2601*2 = 5202, B = 2996434, arrivals 139/120. -/
theorem cell0_arrivals :
    iter 139 2996434 = 1 ∧ iter 120 26967905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2996434 ↔ P 26967905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2996434 ≠ iter k 26967905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2601: u = 1 + 2601*4 = 10405, B = 5993362, arrivals 167/140. -/
theorem cell1_arrivals :
    iter 167 5993362 = 1 ∧ iter 140 53940257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5993362 ↔ P 53940257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5993362 ≠ iter k 53940257 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2601: u = 7 + 2601*8 = 20815, B = 11989522, arrivals 122/290. -/
theorem cell2_arrivals :
    iter 122 11989522 = 1 ∧ iter 290 107905697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11989522 ↔ P 107905697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 289, value 2. -/
theorem cell2_meet : iter 289 11989522 = iter 289 107905697 := by
  decide +kernel
/-- Cell 3 at j = 2601: u = 11 + 2601*16 = 41627, B = 23977234, arrivals 131/123. -/
theorem cell3_arrivals :
    iter 131 23977234 = 1 ∧ iter 123 215795105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23977234 ↔ P 215795105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 23977234 = iter 130 215795105 := by
  decide +kernel
/-- Cell 4 at j = 2601: u = 19 + 2601*32 = 83251, B = 47952658, arrivals 189/151. -/
theorem cell4_arrivals :
    iter 189 47952658 = 1 ∧ iter 151 431573921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47952658 ↔ P 431573921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 188, value 2. -/
theorem cell4_meet : iter 188 47952658 = iter 188 431573921 := by
  decide +kernel
/-- Cell 5 at j = 2601: u = 3 + 2601*64 = 166467, B = 95885074, arrivals 125/114. -/
theorem cell5_arrivals :
    iter 125 95885074 = 1 ∧ iter 114 862965665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95885074 ↔ P 862965665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 95885074 ≠ iter k 862965665 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2601: u = 99 + 2601*128 = 333027, B = 191823634, arrivals 145/126. -/
theorem cell6_arrivals :
    iter 145 191823634 = 1 ∧ iter 126 1726412705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191823634 ↔ P 1726412705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 191823634 ≠ iter k 1726412705 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2601: u = 35 + 2601*256 = 665891, B = 383553298, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 383553298 = 1 ∧ iter 154 3451979681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383553298 ↔ P 3451979681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 57597959. -/
theorem cell7_meet : iter 17 383553298 = iter 17 3451979681 := by
  decide +kernel
/-- Cell 8 at j = 2601: u = 419 + 2601*512 = 1332131, B = 767307538, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 767307538 = 1 ∧ iter 128 6905767841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767307538 ↔ P 6905767841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 43209785. -/
theorem cell8_meet : iter 20 767307538 = iter 20 6905767841 := by
  decide +kernel
/-- Cell 9 at j = 2601: u = 675 + 2601*1024 = 2664099, B = 1534521106, arrivals 118/118. -/
theorem cell9_arrivals :
    iter 118 1534521106 = 1 ∧ iter 118 13810689953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1534521106 ↔ P 13810689953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 43207139. -/
theorem cell9_meet : iter 21 1534521106 = iter 21 13810689953 := by
  decide +kernel
/-- Cell 10 at j = 2601: u = 163 + 2601*2048 = 5327011, B = 3068358418, arrivals 111/119. -/
theorem cell10_arrivals :
    iter 111 3068358418 = 1 ∧ iter 119 27615225761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3068358418 ↔ P 27615225761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 118, value 2. -/
theorem cell10_meet : iter 118 3068358418 = iter 118 27615225761 := by
  decide +kernel
/-- Cell 11 at j = 2601: u = 1187 + 2601*4096 = 10654883, B = 6137212690, arrivals 196/196. -/
theorem cell11_arrivals :
    iter 196 6137212690 = 1 ∧ iter 196 55234914209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6137212690 ↔ P 55234914209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 61, value 1643996. -/
theorem cell11_meet : iter 61 6137212690 = iter 61 55234914209 := by
  decide +kernel
/-- Cell 12 at j = 2601: u = 7331 + 2601*8192 = 21314723, B = 12277280530, arrivals 159/124. -/
theorem cell12_arrivals :
    iter 159 12277280530 = 1 ∧ iter 124 110495524769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12277280530 ↔ P 110495524769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12277280530 ≠ iter k 110495524769 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2601: u = 3235 + 2601*16384 = 42618019, B = 24547979026, arrivals 206/198. -/
theorem cell13_arrivals :
    iter 206 24547979026 = 1 ∧ iter 198 220931811233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24547979026 ↔ P 220931811233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 24547979026 = iter 205 220931811233 := by
  decide +kernel
/-- Cell 14 at j = 2601: u = 11427 + 2601*32768 = 85240995, B = 49098813202, arrivals 161/199. -/
theorem cell14_arrivals :
    iter 161 49098813202 = 1 ∧ iter 199 441889318817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49098813202 ↔ P 441889318817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 49098813202 = iter 198 441889318817 := by
  decide +kernel
/-- Cell 16 at j = 2601: u = 27811 + 2601*131072 = 340946083, B = 196384943890, arrivals 117/155. -/
theorem cell16_arrivals :
    iter 117 196384943890 = 1 ∧ iter 155 1767464495009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196384943890 ↔ P 1767464495009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 154, value 2. -/
theorem cell16_meet : iter 154 196384943890 = iter 154 1767464495009 := by
  decide +kernel
/-- Cell 17 at j = 2601: u = 224419 + 2601*262144 = 682060963, B = 392867114770, arrivals 267/202. -/
theorem cell17_arrivals :
    iter 267 392867114770 = 1 ∧ iter 202 3535804032929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392867114770 ↔ P 3535804032929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 392867114770 ≠ iter k 3535804032929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2601: u = 93347 + 2601*524288 = 1363766435, B = 785529466642, arrivals 168/168. -/
theorem cell18_arrivals :
    iter 168 785529466642 = 1 ∧ iter 168 7069765199777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 785529466642 ↔ P 7069765199777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 95, value 1581734. -/
theorem cell18_meet : iter 95 785529466642 = iter 95 7069765199777 := by
  decide +kernel
/-- Cell 28 at j = 2601: u = 409824419 + 2601*452984832 = 1178623372451, B = 678887062531858, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 678887062531858 = 1 ∧ iter 235 6109983562786721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678887062531858 ↔ P 6109983562786721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 212631581027. -/
theorem cell28_meet : iter 37 678887062531858 = iter 37 6109983562786721 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2601: [0, 1, 5, 6, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2996434 ≠ iter k 26967905 ∧
    iter k 5993362 ≠ iter k 53940257 ∧
    iter k 95885074 ≠ iter k 862965665 ∧
    iter k 191823634 ≠ iter k 1726412705 ∧
    iter k 12277280530 ≠ iter k 110495524769 ∧
    iter k 392867114770 ≠ iter k 3535804032929 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2601
