set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1210.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1210, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1210 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1210.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1210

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










/-- Cell 0 at j = 1210: u = 0 + 1210*2 = 2420, B = 1394002, arrivals 122/119. -/
theorem cell0_arrivals :
    iter 122 1394002 = 1 ∧ iter 119 12546017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1394002 ↔ P 12546017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1394002 ≠ iter k 12546017 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1210: u = 1 + 1210*4 = 4841, B = 2788498, arrivals 131/93. -/
theorem cell1_arrivals :
    iter 131 2788498 = 1 ∧ iter 93 25096481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2788498 ↔ P 25096481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 2788498 = iter 130 25096481 := by
  decide +kernel
/-- Cell 2 at j = 1210: u = 7 + 1210*8 = 9687, B = 5579794, arrivals 113/151. -/
theorem cell2_arrivals :
    iter 113 5579794 = 1 ∧ iter 151 50218145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5579794 ↔ P 50218145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 5579794 = iter 150 50218145 := by
  decide +kernel
/-- Cell 3 at j = 1210: u = 11 + 1210*16 = 19371, B = 11157778, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 11157778 = 1 ∧ iter 95 100420001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11157778 ↔ P 100420001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 3396836. -/
theorem cell3_meet : iter 35 11157778 = iter 35 100420001 := by
  decide +kernel
/-- Cell 4 at j = 1210: u = 19 + 1210*32 = 38739, B = 22313746, arrivals 115/126. -/
theorem cell4_arrivals :
    iter 115 22313746 = 1 ∧ iter 126 200823713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22313746 ↔ P 200823713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22313746 ≠ iter k 200823713 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1210: u = 3 + 1210*64 = 77443, B = 44607250, arrivals 124/108. -/
theorem cell5_arrivals :
    iter 124 44607250 = 1 ∧ iter 108 401465249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44607250 ↔ P 401465249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 123, value 2. -/
theorem cell5_meet : iter 123 44607250 = iter 123 401465249 := by
  decide +kernel
/-- Cell 6 at j = 1210: u = 99 + 1210*128 = 154979, B = 89267986, arrivals 239/239. -/
theorem cell6_arrivals :
    iter 239 89267986 = 1 ∧ iter 239 803411873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89267986 ↔ P 803411873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 12724580. -/
theorem cell6_meet : iter 25 89267986 = iter 25 803411873 := by
  decide +kernel
/-- Cell 7 at j = 1210: u = 35 + 1210*256 = 309795, B = 178442002, arrivals 99/145. -/
theorem cell7_arrivals :
    iter 99 178442002 = 1 ∧ iter 145 1605978017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178442002 ↔ P 1605978017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 144, value 2. -/
theorem cell7_meet : iter 144 178442002 = iter 144 1605978017 := by
  decide +kernel
/-- Cell 8 at j = 1210: u = 419 + 1210*512 = 619939, B = 357084946, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 357084946 = 1 ∧ iter 157 3213764513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357084946 ↔ P 3213764513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 77, value 9578. -/
theorem cell8_meet : iter 77 357084946 = iter 77 3213764513 := by
  decide +kernel
/-- Cell 9 at j = 1210: u = 675 + 1210*1024 = 1239715, B = 714075922, arrivals 147/131. -/
theorem cell9_arrivals :
    iter 147 714075922 = 1 ∧ iter 131 6426683297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 714075922 ↔ P 6426683297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 146, value 2. -/
theorem cell9_meet : iter 146 714075922 = iter 146 6426683297 := by
  decide +kernel
/-- Cell 10 at j = 1210: u = 163 + 1210*2048 = 2478243, B = 1427468050, arrivals 129/132. -/
theorem cell10_arrivals :
    iter 129 1427468050 = 1 ∧ iter 132 12847212449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1427468050 ↔ P 12847212449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1427468050 ≠ iter k 12847212449 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1210: u = 1187 + 1210*4096 = 4957347, B = 2855431954, arrivals 206/206. -/
theorem cell11_arrivals :
    iter 206 2855431954 = 1 ∧ iter 206 25698887585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2855431954 ↔ P 25698887585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 33918626. -/
theorem cell11_meet : iter 27 2855431954 = iter 27 25698887585 := by
  decide +kernel
/-- Cell 12 at j = 1210: u = 7331 + 1210*8192 = 9919651, B = 5713719058, arrivals 180/180. -/
theorem cell12_arrivals :
    iter 180 5713719058 = 1 ∧ iter 180 51423471521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5713719058 ↔ P 51423471521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 56, value 1813988. -/
theorem cell12_meet : iter 56 5713719058 = iter 56 51423471521 := by
  decide +kernel
/-- Cell 13 at j = 1210: u = 3235 + 1210*16384 = 19827875, B = 11420856082, arrivals 105/189. -/
theorem cell13_arrivals :
    iter 105 11420856082 = 1 ∧ iter 189 102787704737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11420856082 ↔ P 102787704737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 11420856082 = iter 188 102787704737 := by
  decide +kernel
/-- Cell 14 at j = 1210: u = 11427 + 1210*32768 = 39660707, B = 22844567314, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 22844567314 = 1 ∧ iter 133 205601105825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22844567314 ↔ P 205601105825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 77, value 22691. -/
theorem cell14_meet : iter 77 22844567314 = iter 77 205601105825 := by
  decide +kernel
/-- Cell 16 at j = 1210: u = 27811 + 1210*131072 = 158624931, B = 91367960338, arrivals 146/219. -/
theorem cell16_arrivals :
    iter 146 91367960338 = 1 ∧ iter 219 822311643041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91367960338 ↔ P 822311643041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 91367960338 ≠ iter k 822311643041 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1210: u = 224419 + 1210*262144 = 317418659, B = 182833147666, arrivals 185/185. -/
theorem cell17_arrivals :
    iter 185 182833147666 = 1 ∧ iter 185 1645498328993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182833147666 ↔ P 1645498328993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 110, value 8201. -/
theorem cell17_meet : iter 110 182833147666 = iter 110 1645498328993 := by
  decide +kernel
/-- Cell 18 at j = 1210: u = 93347 + 1210*524288 = 634481827, B = 365461532434, arrivals 137/156. -/
theorem cell18_arrivals :
    iter 137 365461532434 = 1 ∧ iter 156 3289153791905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365461532434 ↔ P 3289153791905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 365461532434 ≠ iter k 3289153791905 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1210: u = 409824419 + 1210*452984832 = 548521471139, B = 315948367376146, arrivals 191/164. -/
theorem cell28_arrivals :
    iter 191 315948367376146 = 1 ∧ iter 164 2843535306385313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315948367376146 ↔ P 2843535306385313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 315948367376146 ≠ iter k 2843535306385313 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1210: [0, 4, 10, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1394002 ≠ iter k 12546017 ∧
    iter k 22313746 ≠ iter k 200823713 ∧
    iter k 1427468050 ≠ iter k 12847212449 ∧
    iter k 91367960338 ≠ iter k 822311643041 ∧
    iter k 365461532434 ≠ iter k 3289153791905 ∧
    iter k 315948367376146 ≠ iter k 2843535306385313 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell10_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1210
