set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1622.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1622, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1622 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1622.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1622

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










/-- Cell 0 at j = 1622: u = 0 + 1622*2 = 3244, B = 1868626, arrivals 105/121. -/
theorem cell0_arrivals :
    iter 105 1868626 = 1 ∧ iter 121 16817633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1868626 ↔ P 16817633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 120, value 2. -/
theorem cell0_meet : iter 120 1868626 = iter 120 16817633 := by
  decide +kernel
/-- Cell 1 at j = 1622: u = 1 + 1622*4 = 6489, B = 3737746, arrivals 76/76. -/
theorem cell1_arrivals :
    iter 76 3737746 = 1 ∧ iter 76 33639713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3737746 ↔ P 33639713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 561296. -/
theorem cell1_meet : iter 17 3737746 = iter 17 33639713 := by
  decide +kernel
/-- Cell 2 at j = 1622: u = 7 + 1622*8 = 12983, B = 7478290, arrivals 153/180. -/
theorem cell2_arrivals :
    iter 153 7478290 = 1 ∧ iter 180 67304609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7478290 ↔ P 67304609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7478290 ≠ iter k 67304609 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1622: u = 11 + 1622*16 = 25963, B = 14954770, arrivals 78/192. -/
theorem cell3_arrivals :
    iter 78 14954770 = 1 ∧ iter 192 134592929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14954770 ↔ P 134592929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 191, value 2. -/
theorem cell3_meet : iter 191 14954770 = iter 191 134592929 := by
  decide +kernel
/-- Cell 4 at j = 1622: u = 19 + 1622*32 = 51923, B = 29907730, arrivals 155/117. -/
theorem cell4_arrivals :
    iter 155 29907730 = 1 ∧ iter 117 269169569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29907730 ↔ P 269169569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 154, value 2. -/
theorem cell4_meet : iter 154 29907730 = iter 154 269169569 := by
  decide +kernel
/-- Cell 5 at j = 1622: u = 3 + 1622*64 = 103811, B = 59795218, arrivals 164/110. -/
theorem cell5_arrivals :
    iter 164 59795218 = 1 ∧ iter 110 538156961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59795218 ↔ P 538156961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 163, value 2. -/
theorem cell5_meet : iter 163 59795218 = iter 163 538156961 := by
  decide +kernel
/-- Cell 6 at j = 1622: u = 99 + 1622*128 = 207715, B = 119643922, arrivals 127/119. -/
theorem cell6_arrivals :
    iter 127 119643922 = 1 ∧ iter 119 1076795297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119643922 ↔ P 1076795297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 126, value 2. -/
theorem cell6_meet : iter 126 119643922 = iter 126 1076795297 := by
  decide +kernel
/-- Cell 7 at j = 1622: u = 35 + 1622*256 = 415267, B = 239193874, arrivals 177/96. -/
theorem cell7_arrivals :
    iter 177 239193874 = 1 ∧ iter 96 2152744865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239193874 ↔ P 2152744865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 239193874 ≠ iter k 2152744865 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1622: u = 419 + 1622*512 = 830883, B = 478588690, arrivals 167/186. -/
theorem cell8_arrivals :
    iter 167 478588690 = 1 ∧ iter 186 4307298209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478588690 ↔ P 4307298209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 478588690 ≠ iter k 4307298209 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1622: u = 675 + 1622*1024 = 1661603, B = 957083410, arrivals 114/198. -/
theorem cell9_arrivals :
    iter 114 957083410 = 1 ∧ iter 198 8613750689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957083410 ↔ P 8613750689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 197, value 2. -/
theorem cell9_meet : iter 197 957083410 = iter 197 8613750689 := by
  decide +kernel
/-- Cell 10 at j = 1622: u = 163 + 1622*2048 = 3322019, B = 1913483026, arrivals 99/115. -/
theorem cell10_arrivals :
    iter 99 1913483026 = 1 ∧ iter 115 17221347233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1913483026 ↔ P 17221347233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 114, value 2. -/
theorem cell10_meet : iter 114 1913483026 = iter 114 17221347233 := by
  decide +kernel
/-- Cell 11 at j = 1622: u = 1187 + 1622*4096 = 6644899, B = 3827461906, arrivals 105/143. -/
theorem cell11_arrivals :
    iter 105 3827461906 = 1 ∧ iter 143 34447157153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3827461906 ↔ P 34447157153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 142, value 2. -/
theorem cell11_meet : iter 142 3827461906 = iter 142 34447157153 := by
  decide +kernel
/-- Cell 12 at j = 1622: u = 7331 + 1622*8192 = 13294755, B = 7657778962, arrivals 125/190. -/
theorem cell12_arrivals :
    iter 125 7657778962 = 1 ∧ iter 190 68920010657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7657778962 ↔ P 68920010657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7657778962 ≠ iter k 68920010657 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1622: u = 3235 + 1622*16384 = 26578083, B = 15308975890, arrivals 202/164. -/
theorem cell13_arrivals :
    iter 202 15308975890 = 1 ∧ iter 164 137780783009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15308975890 ↔ P 137780783009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 201, value 2. -/
theorem cell13_meet : iter 201 15308975890 = iter 201 137780783009 := by
  decide +kernel
/-- Cell 14 at j = 1622: u = 11427 + 1622*32768 = 53161123, B = 30620806930, arrivals 165/165. -/
theorem cell14_arrivals :
    iter 165 30620806930 = 1 ∧ iter 165 275587262369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30620806930 ↔ P 275587262369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 113924. -/
theorem cell14_meet : iter 64 30620806930 = iter 64 275587262369 := by
  decide +kernel
/-- Cell 16 at j = 1622: u = 27811 + 1622*131072 = 212626595, B = 122472918802, arrivals 175/186. -/
theorem cell16_arrivals :
    iter 175 122472918802 = 1 ∧ iter 186 1102256269217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122472918802 ↔ P 1102256269217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 122472918802 ≠ iter k 1102256269217 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1622: u = 224419 + 1622*262144 = 425421987, B = 245043064594, arrivals 168/279. -/
theorem cell17_arrivals :
    iter 168 245043064594 = 1 ∧ iter 279 2205387581345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245043064594 ↔ P 2205387581345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 245043064594 ≠ iter k 2205387581345 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1622: u = 93347 + 1622*524288 = 850488483, B = 489881366290, arrivals 107/142. -/
theorem cell18_arrivals :
    iter 107 489881366290 = 1 ∧ iter 142 4408932296609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489881366290 ↔ P 4408932296609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 489881366290 ≠ iter k 4408932296609 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1622: u = 409824419 + 1622*452984832 = 735151221923, B = 423447103827730, arrivals 285/182. -/
theorem cell28_arrivals :
    iter 285 423447103827730 = 1 ∧ iter 182 3811023934449569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423447103827730 ↔ P 3811023934449569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 423447103827730 ≠ iter k 3811023934449569 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1622: [2, 7, 8, 12, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7478290 ≠ iter k 67304609 ∧
    iter k 239193874 ≠ iter k 2152744865 ∧
    iter k 478588690 ≠ iter k 4307298209 ∧
    iter k 7657778962 ≠ iter k 68920010657 ∧
    iter k 122472918802 ≠ iter k 1102256269217 ∧
    iter k 245043064594 ≠ iter k 2205387581345 ∧
    iter k 489881366290 ≠ iter k 4408932296609 ∧
    iter k 423447103827730 ≠ iter k 3811023934449569 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1622
