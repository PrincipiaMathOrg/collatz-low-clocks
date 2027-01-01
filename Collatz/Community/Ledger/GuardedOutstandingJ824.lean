set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 824.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 824, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 824 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 824.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ824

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










/-- Cell 0 at j = 824: u = 0 + 824*2 = 1648, B = 949330, arrivals 158/69. -/
theorem cell0_arrivals :
    iter 158 949330 = 1 ∧ iter 69 8543969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 949330 ↔ P 8543969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 949330 ≠ iter k 8543969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 824: u = 1 + 824*4 = 3297, B = 1899154, arrivals 113/113. -/
theorem cell1_arrivals :
    iter 113 1899154 = 1 ∧ iter 113 17092385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1899154 ↔ P 17092385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 142598. -/
theorem cell1_meet : iter 18 1899154 = iter 18 17092385 := by
  decide +kernel
/-- Cell 2 at j = 824: u = 7 + 824*8 = 6599, B = 3801106, arrivals 160/152. -/
theorem cell2_arrivals :
    iter 160 3801106 = 1 ∧ iter 152 34209953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3801106 ↔ P 34209953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 159, value 2. -/
theorem cell2_meet : iter 159 3801106 = iter 159 34209953 := by
  decide +kernel
/-- Cell 3 at j = 824: u = 11 + 824*16 = 13195, B = 7600402, arrivals 180/180. -/
theorem cell3_arrivals :
    iter 180 7600402 = 1 ∧ iter 180 68403617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7600402 ↔ P 68403617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 75, value 198119. -/
theorem cell3_meet : iter 75 7600402 = iter 75 68403617 := by
  decide +kernel
/-- Cell 4 at j = 824: u = 19 + 824*32 = 26387, B = 15198994, arrivals 59/189. -/
theorem cell4_arrivals :
    iter 59 15198994 = 1 ∧ iter 189 136790945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15198994 ↔ P 136790945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 188, value 2. -/
theorem cell4_meet : iter 188 15198994 = iter 188 136790945 := by
  decide +kernel
/-- Cell 5 at j = 824: u = 3 + 824*64 = 52739, B = 30377746, arrivals 106/74. -/
theorem cell5_arrivals :
    iter 106 30377746 = 1 ∧ iter 74 273399713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30377746 ↔ P 273399713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 105, value 2. -/
theorem cell5_meet : iter 105 30377746 = iter 105 273399713 := by
  decide +kernel
/-- Cell 6 at j = 824: u = 99 + 824*128 = 105571, B = 60808978, arrivals 164/164. -/
theorem cell6_arrivals :
    iter 164 60808978 = 1 ∧ iter 164 547280801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60808978 ↔ P 547280801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 13179287. -/
theorem cell6_meet : iter 45 60808978 = iter 45 547280801 := by
  decide +kernel
/-- Cell 7 at j = 824: u = 35 + 824*256 = 210979, B = 121523986, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 121523986 = 1 ∧ iter 165 1093715873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121523986 ↔ P 1093715873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12166121. -/
theorem cell7_meet : iter 16 121523986 = iter 16 1093715873 := by
  decide +kernel
/-- Cell 8 at j = 824: u = 419 + 824*512 = 422307, B = 243248914, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 243248914 = 1 ∧ iter 166 2189240225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243248914 ↔ P 2189240225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 18264269. -/
theorem cell8_meet : iter 18 243248914 = iter 18 2189240225 := by
  decide +kernel
/-- Cell 9 at j = 824: u = 675 + 824*1024 = 844451, B = 486403858, arrivals 78/167. -/
theorem cell9_arrivals :
    iter 78 486403858 = 1 ∧ iter 167 4377634721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486403858 ↔ P 4377634721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 486403858 ≠ iter k 4377634721 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 824: u = 163 + 824*2048 = 1687715, B = 972123922, arrivals 168/168. -/
theorem cell10_arrivals :
    iter 168 972123922 = 1 ∧ iter 168 8749115297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 972123922 ↔ P 8749115297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 102, value 47. -/
theorem cell10_meet : iter 102 972123922 = iter 102 8749115297 := by
  decide +kernel
/-- Cell 11 at j = 824: u = 1187 + 824*4096 = 3376291, B = 1944743698, arrivals 134/169. -/
theorem cell11_arrivals :
    iter 134 1944743698 = 1 ∧ iter 169 17502693281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1944743698 ↔ P 17502693281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1944743698 ≠ iter k 17502693281 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 824: u = 7331 + 824*8192 = 6757539, B = 3892342546, arrivals 170/113. -/
theorem cell12_arrivals :
    iter 170 3892342546 = 1 ∧ iter 113 35031082913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3892342546 ↔ P 35031082913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3892342546 ≠ iter k 35031082913 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 824: u = 3235 + 824*16384 = 13503651, B = 7778103058, arrivals 171/117. -/
theorem cell13_arrivals :
    iter 171 7778103058 = 1 ∧ iter 117 70002927521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7778103058 ↔ P 70002927521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 170, value 2. -/
theorem cell13_meet : iter 170 7778103058 = iter 170 70002927521 := by
  decide +kernel
/-- Cell 14 at j = 824: u = 11427 + 824*32768 = 27012259, B = 15559061266, arrivals 99/167. -/
theorem cell14_arrivals :
    iter 99 15559061266 = 1 ∧ iter 167 140031551393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15559061266 ↔ P 140031551393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 15559061266 = iter 166 140031551393 := by
  decide +kernel
/-- Cell 16 at j = 824: u = 27811 + 824*131072 = 108031139, B = 62225936146, arrivals 147/120. -/
theorem cell16_arrivals :
    iter 147 62225936146 = 1 ∧ iter 120 560033425313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62225936146 ↔ P 560033425313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 62225936146 ≠ iter k 560033425313 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 824: u = 224419 + 824*262144 = 216231075, B = 124549099282, arrivals 137/175. -/
theorem cell17_arrivals :
    iter 137 124549099282 = 1 ∧ iter 175 1120941893537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124549099282 ↔ P 1120941893537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 174, value 2. -/
theorem cell17_meet : iter 174 124549099282 = iter 174 1120941893537 := by
  decide +kernel
/-- Cell 18 at j = 824: u = 93347 + 824*524288 = 432106659, B = 248893435666, arrivals 122/157. -/
theorem cell18_arrivals :
    iter 122 248893435666 = 1 ∧ iter 157 2240040920993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248893435666 ↔ P 2240040920993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 248893435666 ≠ iter k 2240040920993 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 824: u = 409824419 + 824*452984832 = 373669325987, B = 215233531768594, arrivals 284/173. -/
theorem cell28_arrivals :
    iter 284 215233531768594 = 1 ∧ iter 173 1937101785917345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215233531768594 ↔ P 1937101785917345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 215233531768594 ≠ iter k 1937101785917345 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 824: [0, 9, 11, 12, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 949330 ≠ iter k 8543969 ∧
    iter k 486403858 ≠ iter k 4377634721 ∧
    iter k 1944743698 ≠ iter k 17502693281 ∧
    iter k 3892342546 ≠ iter k 35031082913 ∧
    iter k 62225936146 ≠ iter k 560033425313 ∧
    iter k 248893435666 ≠ iter k 2240040920993 ∧
    iter k 215233531768594 ≠ iter k 1937101785917345 :=
  ⟨cell0_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ824
