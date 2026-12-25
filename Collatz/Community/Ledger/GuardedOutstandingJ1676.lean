set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1676.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1676, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1676 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1676.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1676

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










/-- Cell 0 at j = 1676: u = 0 + 1676*2 = 3352, B = 1930834, arrivals 105/140. -/
theorem cell0_arrivals :
    iter 105 1930834 = 1 ∧ iter 140 17377505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1930834 ↔ P 17377505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1930834 ≠ iter k 17377505 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1676: u = 1 + 1676*4 = 6705, B = 3862162, arrivals 141/122. -/
theorem cell1_arrivals :
    iter 141 3862162 = 1 ∧ iter 122 34759457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3862162 ↔ P 34759457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3862162 ≠ iter k 34759457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1676: u = 7 + 1676*8 = 13415, B = 7727122, arrivals 104/85. -/
theorem cell2_arrivals :
    iter 104 7727122 = 1 ∧ iter 85 69544097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7727122 ↔ P 69544097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7727122 ≠ iter k 69544097 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1676: u = 11 + 1676*16 = 26827, B = 15452434, arrivals 143/143. -/
theorem cell3_arrivals :
    iter 143 15452434 = 1 ∧ iter 143 139071905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15452434 ↔ P 139071905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 41, value 73505. -/
theorem cell3_meet : iter 41 15452434 = iter 41 139071905 := by
  decide +kernel
/-- Cell 4 at j = 1676: u = 19 + 1676*32 = 53651, B = 30903058, arrivals 136/136. -/
theorem cell4_arrivals :
    iter 136 30903058 = 1 ∧ iter 136 278127521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30903058 ↔ P 278127521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 489449. -/
theorem cell4_meet : iter 25 30903058 = iter 25 278127521 := by
  decide +kernel
/-- Cell 5 at j = 1676: u = 3 + 1676*64 = 107267, B = 61785874, arrivals 56/56. -/
theorem cell5_arrivals :
    iter 56 61785874 = 1 ∧ iter 56 556072865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61785874 ↔ P 556072865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 1304768. -/
theorem cell5_meet : iter 23 61785874 = iter 23 556072865 := by
  decide +kernel
/-- Cell 6 at j = 1676: u = 99 + 1676*128 = 214627, B = 123625234, arrivals 127/127. -/
theorem cell6_arrivals :
    iter 127 123625234 = 1 ∧ iter 127 1112627105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123625234 ↔ P 1112627105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 6961772. -/
theorem cell6_meet : iter 20 123625234 = iter 20 1112627105 := by
  decide +kernel
/-- Cell 7 at j = 1676: u = 35 + 1676*256 = 429091, B = 247156498, arrivals 250/250. -/
theorem cell7_arrivals :
    iter 250 247156498 = 1 ∧ iter 250 2224408481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247156498 ↔ P 2224408481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24743558. -/
theorem cell7_meet : iter 16 247156498 = iter 16 2224408481 := by
  decide +kernel
/-- Cell 8 at j = 1676: u = 419 + 1676*512 = 858531, B = 494513938, arrivals 83/110. -/
theorem cell8_arrivals :
    iter 83 494513938 = 1 ∧ iter 110 4450625441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494513938 ↔ P 4450625441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 494513938 ≠ iter k 4450625441 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1676: u = 675 + 1676*1024 = 1716899, B = 988933906, arrivals 130/92. -/
theorem cell9_arrivals :
    iter 130 988933906 = 1 ∧ iter 92 8900405153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 988933906 ↔ P 8900405153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 129, value 2. -/
theorem cell9_meet : iter 129 988933906 = iter 129 8900405153 := by
  decide +kernel
/-- Cell 10 at j = 1676: u = 163 + 1676*2048 = 3432611, B = 1977184018, arrivals 145/145. -/
theorem cell10_arrivals :
    iter 145 1977184018 = 1 ∧ iter 145 17794656161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1977184018 ↔ P 17794656161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 68, value 37241. -/
theorem cell10_meet : iter 68 1977184018 = iter 68 17794656161 := by
  decide +kernel
/-- Cell 11 at j = 1676: u = 1187 + 1676*4096 = 6866083, B = 3954863890, arrivals 132/132. -/
theorem cell11_arrivals :
    iter 132 3954863890 = 1 ∧ iter 132 35593775009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3954863890 ↔ P 35593775009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 117, value 38. -/
theorem cell11_meet : iter 117 3954863890 = iter 117 35593775009 := by
  decide +kernel
/-- Cell 12 at j = 1676: u = 7331 + 1676*8192 = 13737123, B = 7912582930, arrivals 160/171. -/
theorem cell12_arrivals :
    iter 160 7912582930 = 1 ∧ iter 171 71213246369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7912582930 ↔ P 71213246369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7912582930 ≠ iter k 71213246369 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1676: u = 3235 + 1676*16384 = 27462819, B = 15818583826, arrivals 134/313. -/
theorem cell13_arrivals :
    iter 134 15818583826 = 1 ∧ iter 313 142367254433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15818583826 ↔ P 142367254433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15818583826 ≠ iter k 142367254433 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1676: u = 11427 + 1676*32768 = 54930595, B = 31640022802, arrivals 162/257. -/
theorem cell14_arrivals :
    iter 162 31640022802 = 1 ∧ iter 257 284760205217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31640022802 ↔ P 284760205217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31640022802 ≠ iter k 284760205217 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1676: u = 27811 + 1676*131072 = 219704483, B = 126549782290, arrivals 186/175. -/
theorem cell16_arrivals :
    iter 186 126549782290 = 1 ∧ iter 175 1138948040609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126549782290 ↔ P 1138948040609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 126549782290 ≠ iter k 1138948040609 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1676: u = 224419 + 1676*262144 = 439577763, B = 253196791570, arrivals 165/165. -/
theorem cell17_arrivals :
    iter 165 253196791570 = 1 ∧ iter 165 2278771124129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253196791570 ↔ P 2278771124129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 123, value 1010. -/
theorem cell17_meet : iter 123 253196791570 = iter 123 2278771124129 := by
  decide +kernel
/-- Cell 18 at j = 1676: u = 93347 + 1676*524288 = 878800035, B = 506188820242, arrivals 139/139. -/
theorem cell18_arrivals :
    iter 139 506188820242 = 1 ∧ iter 139 4555699382177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506188820242 ↔ P 4555699382177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 21162728. -/
theorem cell18_meet : iter 51 506188820242 = iter 51 4555699382177 := by
  decide +kernel
/-- Cell 28 at j = 1676: u = 409824419 + 1676*452984832 = 759612402851, B = 437536744042258, arrivals 182/182. -/
theorem cell28_arrivals :
    iter 182 437536744042258 = 1 ∧ iter 182 3937830696380321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437536744042258 ↔ P 3937830696380321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 176, value 20. -/
theorem cell28_meet : iter 176 437536744042258 = iter 176 3937830696380321 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1676: [0, 1, 2, 8, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1930834 ≠ iter k 17377505 ∧
    iter k 3862162 ≠ iter k 34759457 ∧
    iter k 7727122 ≠ iter k 69544097 ∧
    iter k 494513938 ≠ iter k 4450625441 ∧
    iter k 7912582930 ≠ iter k 71213246369 ∧
    iter k 15818583826 ≠ iter k 142367254433 ∧
    iter k 31640022802 ≠ iter k 284760205217 ∧
    iter k 126549782290 ≠ iter k 1138948040609 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1676
