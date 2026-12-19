set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 355.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 355, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 355 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 355.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ355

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










/-- Cell 0 at j = 355: u = 0 + 355*2 = 710, B = 409042, arrivals 60/106. -/
theorem cell0_arrivals :
    iter 60 409042 = 1 ∧ iter 106 3681377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409042 ↔ P 3681377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 409042 = iter 105 3681377 := by
  decide +kernel
/-- Cell 1 at j = 355: u = 1 + 355*4 = 1421, B = 818578, arrivals 88/134. -/
theorem cell1_arrivals :
    iter 88 818578 = 1 ∧ iter 134 7367201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 818578 ↔ P 7367201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 818578 = iter 133 7367201 := by
  decide +kernel
/-- Cell 2 at j = 355: u = 7 + 355*8 = 2847, B = 1639954, arrivals 154/111. -/
theorem cell2_arrivals :
    iter 154 1639954 = 1 ∧ iter 111 14759585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1639954 ↔ P 14759585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1639954 ≠ iter k 14759585 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 355: u = 11 + 355*16 = 5691, B = 3278098, arrivals 98/128. -/
theorem cell3_arrivals :
    iter 98 3278098 = 1 ∧ iter 128 29502881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3278098 ↔ P 29502881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 3278098 = iter 127 29502881 := by
  decide +kernel
/-- Cell 4 at j = 355: u = 19 + 355*32 = 11379, B = 6554386, arrivals 64/183. -/
theorem cell4_arrivals :
    iter 64 6554386 = 1 ∧ iter 183 58989473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6554386 ↔ P 58989473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6554386 ≠ iter k 58989473 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 355: u = 3 + 355*64 = 22723, B = 13088530, arrivals 130/130. -/
theorem cell5_arrivals :
    iter 130 13088530 = 1 ∧ iter 130 117796769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13088530 ↔ P 117796769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 84, value 668. -/
theorem cell5_meet : iter 84 13088530 = iter 84 117796769 := by
  decide +kernel
/-- Cell 6 at j = 355: u = 99 + 355*128 = 45539, B = 26230546, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 26230546 = 1 ∧ iter 177 236074913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26230546 ↔ P 236074913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 46, value 315839. -/
theorem cell6_meet : iter 46 26230546 = iter 46 236074913 := by
  decide +kernel
/-- Cell 7 at j = 355: u = 35 + 355*256 = 90915, B = 52367122, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 52367122 = 1 ∧ iter 132 471304097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52367122 ↔ P 471304097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 86, value 668. -/
theorem cell7_meet : iter 86 52367122 = iter 86 471304097 := by
  decide +kernel
/-- Cell 8 at j = 355: u = 419 + 355*512 = 182179, B = 104935186, arrivals 103/187. -/
theorem cell8_arrivals :
    iter 103 104935186 = 1 ∧ iter 187 944416673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104935186 ↔ P 944416673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 186, value 2. -/
theorem cell8_meet : iter 186 104935186 = iter 186 944416673 := by
  decide +kernel
/-- Cell 9 at j = 355: u = 675 + 355*1024 = 364195, B = 209776402, arrivals 161/142. -/
theorem cell9_arrivals :
    iter 161 209776402 = 1 ∧ iter 142 1887987617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209776402 ↔ P 1887987617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 209776402 ≠ iter k 1887987617 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 355: u = 163 + 355*2048 = 727203, B = 418869010, arrivals 116/208. -/
theorem cell10_arrivals :
    iter 116 418869010 = 1 ∧ iter 208 3769821089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418869010 ↔ P 3769821089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 418869010 = iter 207 3769821089 := by
  decide +kernel
/-- Cell 11 at j = 355: u = 1187 + 355*4096 = 1455267, B = 838233874, arrivals 106/247. -/
theorem cell11_arrivals :
    iter 106 838233874 = 1 ∧ iter 247 7544104865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838233874 ↔ P 7544104865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 838233874 ≠ iter k 7544104865 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 355: u = 7331 + 355*8192 = 2915491, B = 1679322898, arrivals 145/145. -/
theorem cell12_arrivals :
    iter 145 1679322898 = 1 ∧ iter 145 15113906081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1679322898 ↔ P 15113906081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 41, value 887582. -/
theorem cell12_meet : iter 41 1679322898 = iter 41 15113906081 := by
  decide +kernel
/-- Cell 13 at j = 355: u = 3235 + 355*16384 = 5819555, B = 3352063762, arrivals 184/157. -/
theorem cell13_arrivals :
    iter 184 3352063762 = 1 ∧ iter 157 30168573857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3352063762 ↔ P 30168573857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3352063762 ≠ iter k 30168573857 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 355: u = 11427 + 355*32768 = 11644067, B = 6706982674, arrivals 139/147. -/
theorem cell14_arrivals :
    iter 139 6706982674 = 1 ∧ iter 147 60362844065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6706982674 ↔ P 60362844065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 2. -/
theorem cell14_meet : iter 146 6706982674 = iter 146 60362844065 := by
  decide +kernel
/-- Cell 16 at j = 355: u = 27811 + 355*131072 = 46558371, B = 26817621778, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 26817621778 = 1 ∧ iter 157 241358596001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26817621778 ↔ P 241358596001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 79639166. -/
theorem cell16_meet : iter 29 26817621778 = iter 29 241358596001 := by
  decide +kernel
/-- Cell 17 at j = 355: u = 224419 + 355*262144 = 93285539, B = 53732470546, arrivals 188/142. -/
theorem cell17_arrivals :
    iter 188 53732470546 = 1 ∧ iter 142 483592234913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53732470546 ↔ P 483592234913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 53732470546 = iter 187 483592234913 := by
  decide +kernel
/-- Cell 18 at j = 355: u = 93347 + 355*524288 = 186215587, B = 107260178194, arrivals 216/159. -/
theorem cell18_arrivals :
    iter 216 107260178194 = 1 ∧ iter 159 965341603745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107260178194 ↔ P 965341603745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 107260178194 ≠ iter k 965341603745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 355: u = 409824419 + 355*452984832 = 161219439779, B = 92862397312786, arrivals 167/167. -/
theorem cell28_arrivals :
    iter 167 92862397312786 = 1 ∧ iter 167 835761575815073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92862397312786 ↔ P 835761575815073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 8180176196. -/
theorem cell28_meet : iter 42 92862397312786 = iter 42 835761575815073 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 355: [2, 4, 9, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1639954 ≠ iter k 14759585 ∧
    iter k 6554386 ≠ iter k 58989473 ∧
    iter k 209776402 ≠ iter k 1887987617 ∧
    iter k 838233874 ≠ iter k 7544104865 ∧
    iter k 3352063762 ≠ iter k 30168573857 ∧
    iter k 107260178194 ≠ iter k 965341603745 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ355
