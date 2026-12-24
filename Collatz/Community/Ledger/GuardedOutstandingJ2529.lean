set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2529.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2529, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2529 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2529.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2529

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










/-- Cell 0 at j = 2529: u = 0 + 2529*2 = 5058, B = 2913490, arrivals 66/158. -/
theorem cell0_arrivals :
    iter 66 2913490 = 1 ∧ iter 158 26221409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2913490 ↔ P 26221409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 157, value 2. -/
theorem cell0_meet : iter 157 2913490 = iter 157 26221409 := by
  decide +kernel
/-- Cell 1 at j = 2529: u = 1 + 2529*4 = 10117, B = 5827474, arrivals 102/140. -/
theorem cell1_arrivals :
    iter 102 5827474 = 1 ∧ iter 140 52447265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5827474 ↔ P 52447265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 5827474 = iter 139 52447265 := by
  decide +kernel
/-- Cell 2 at j = 2529: u = 7 + 2529*8 = 20239, B = 11657746, arrivals 187/141. -/
theorem cell2_arrivals :
    iter 187 11657746 = 1 ∧ iter 141 104919713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11657746 ↔ P 104919713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 186, value 2. -/
theorem cell2_meet : iter 186 11657746 = iter 186 104919713 := by
  decide +kernel
/-- Cell 3 at j = 2529: u = 11 + 2529*16 = 40475, B = 23313682, arrivals 104/207. -/
theorem cell3_arrivals :
    iter 104 23313682 = 1 ∧ iter 207 209823137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23313682 ↔ P 209823137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23313682 ≠ iter k 209823137 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2529: u = 19 + 2529*32 = 80947, B = 46625554, arrivals 143/105. -/
theorem cell4_arrivals :
    iter 143 46625554 = 1 ∧ iter 105 419629985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46625554 ↔ P 419629985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 46625554 = iter 142 419629985 := by
  decide +kernel
/-- Cell 5 at j = 2529: u = 3 + 2529*64 = 161859, B = 93230866, arrivals 136/125. -/
theorem cell5_arrivals :
    iter 136 93230866 = 1 ∧ iter 125 839077793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93230866 ↔ P 839077793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 93230866 ≠ iter k 839077793 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2529: u = 99 + 2529*128 = 323811, B = 186515218, arrivals 145/191. -/
theorem cell6_arrivals :
    iter 145 186515218 = 1 ∧ iter 191 1678636961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186515218 ↔ P 1678636961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 190, value 2. -/
theorem cell6_meet : iter 190 186515218 = iter 190 1678636961 := by
  decide +kernel
/-- Cell 7 at j = 2529: u = 35 + 2529*256 = 647459, B = 372936466, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 372936466 = 1 ∧ iter 127 3356428193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372936466 ↔ P 3356428193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 56003636. -/
theorem cell7_meet : iter 17 372936466 = iter 17 3356428193 := by
  decide +kernel
/-- Cell 8 at j = 2529: u = 419 + 2529*512 = 1295267, B = 746073874, arrivals 185/147. -/
theorem cell8_arrivals :
    iter 185 746073874 = 1 ∧ iter 147 6714664865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746073874 ↔ P 6714664865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 184, value 2. -/
theorem cell8_meet : iter 184 746073874 = iter 184 6714664865 := by
  decide +kernel
/-- Cell 9 at j = 2529: u = 675 + 2529*1024 = 2590371, B = 1492053778, arrivals 194/194. -/
theorem cell9_arrivals :
    iter 194 1492053778 = 1 ∧ iter 194 13428484001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1492053778 ↔ P 13428484001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 94525643. -/
theorem cell9_meet : iter 23 1492053778 = iter 23 13428484001 := by
  decide +kernel
/-- Cell 10 at j = 2529: u = 163 + 2529*2048 = 5179555, B = 2983423762, arrivals 209/157. -/
theorem cell10_arrivals :
    iter 209 2983423762 = 1 ∧ iter 157 26850813857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2983423762 ↔ P 26850813857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 208, value 2. -/
theorem cell10_meet : iter 208 2983423762 = iter 208 26850813857 := by
  decide +kernel
/-- Cell 11 at j = 2529: u = 1187 + 2529*4096 = 10359971, B = 5967343378, arrivals 126/126. -/
theorem cell11_arrivals :
    iter 126 5967343378 = 1 ∧ iter 126 53706090401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5967343378 ↔ P 53706090401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 75694844. -/
theorem cell11_meet : iter 38 5967343378 = iter 38 53706090401 := by
  decide +kernel
/-- Cell 12 at j = 2529: u = 7331 + 2529*8192 = 20724899, B = 11937541906, arrivals 151/189. -/
theorem cell12_arrivals :
    iter 151 11937541906 = 1 ∧ iter 189 107437877153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11937541906 ↔ P 107437877153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 11937541906 = iter 188 107437877153 := by
  decide +kernel
/-- Cell 13 at j = 2529: u = 3235 + 2529*16384 = 41438371, B = 23868501778, arrivals 236/133. -/
theorem cell13_arrivals :
    iter 236 23868501778 = 1 ∧ iter 133 214816516001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23868501778 ↔ P 214816516001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23868501778 ≠ iter k 214816516001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2529: u = 11427 + 2529*32768 = 82881699, B = 47739858706, arrivals 134/134. -/
theorem cell14_arrivals :
    iter 134 47739858706 = 1 ∧ iter 134 429658728353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47739858706 ↔ P 429658728353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 96, value 16022. -/
theorem cell14_meet : iter 96 47739858706 = iter 96 429658728353 := by
  decide +kernel
/-- Cell 16 at j = 2529: u = 27811 + 2529*131072 = 331508899, B = 190949125906, arrivals 117/136. -/
theorem cell16_arrivals :
    iter 117 190949125906 = 1 ∧ iter 136 1718542133153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190949125906 ↔ P 1718542133153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 190949125906 ≠ iter k 1718542133153 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2529: u = 224419 + 2529*262144 = 663186595, B = 381995478802, arrivals 118/156. -/
theorem cell17_arrivals :
    iter 118 381995478802 = 1 ∧ iter 156 3437959309217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381995478802 ↔ P 3437959309217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 155, value 2. -/
theorem cell17_meet : iter 155 381995478802 = iter 155 3437959309217 := by
  decide +kernel
/-- Cell 18 at j = 2529: u = 93347 + 2529*524288 = 1326017699, B = 763786194706, arrivals 203/176. -/
theorem cell18_arrivals :
    iter 203 763786194706 = 1 ∧ iter 176 6874075752353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763786194706 ↔ P 6874075752353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 763786194706 ≠ iter k 6874075752353 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2529: u = 409824419 + 2529*452984832 = 1146008464547, B = 660100875579154, arrivals 238/238. -/
theorem cell28_arrivals :
    iter 238 660100875579154 = 1 ∧ iter 238 5940907880212385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660100875579154 ↔ P 5940907880212385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 95, value 147685700. -/
theorem cell28_meet : iter 95 660100875579154 = iter 95 5940907880212385 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2529: [3, 5, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 23313682 ≠ iter k 209823137 ∧
    iter k 93230866 ≠ iter k 839077793 ∧
    iter k 23868501778 ≠ iter k 214816516001 ∧
    iter k 190949125906 ≠ iter k 1718542133153 ∧
    iter k 763786194706 ≠ iter k 6874075752353 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2529
