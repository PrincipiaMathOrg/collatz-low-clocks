set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2345.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2345, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2345 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2345.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2345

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










/-- Cell 0 at j = 2345: u = 0 + 2345*2 = 4690, B = 2701522, arrivals 93/123. -/
theorem cell0_arrivals :
    iter 93 2701522 = 1 ∧ iter 123 24313697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2701522 ↔ P 24313697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 2701522 = iter 122 24313697 := by
  decide +kernel
/-- Cell 1 at j = 2345: u = 1 + 2345*4 = 9381, B = 5403538, arrivals 132/178. -/
theorem cell1_arrivals :
    iter 132 5403538 = 1 ∧ iter 178 48631841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5403538 ↔ P 48631841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 177, value 2. -/
theorem cell1_meet : iter 177 5403538 = iter 177 48631841 := by
  decide +kernel
/-- Cell 2 at j = 2345: u = 7 + 2345*8 = 18767, B = 10809874, arrivals 147/114. -/
theorem cell2_arrivals :
    iter 147 10809874 = 1 ∧ iter 114 97288865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10809874 ↔ P 97288865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10809874 ≠ iter k 97288865 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2345: u = 11 + 2345*16 = 37531, B = 21617938, arrivals 134/134. -/
theorem cell3_arrivals :
    iter 134 21617938 = 1 ∧ iter 134 194561441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21617938 ↔ P 194561441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 2054333. -/
theorem cell3_meet : iter 24 21617938 = iter 24 194561441 := by
  decide +kernel
/-- Cell 4 at j = 2345: u = 19 + 2345*32 = 75059, B = 43234066, arrivals 127/116. -/
theorem cell4_arrivals :
    iter 127 43234066 = 1 ∧ iter 116 389106593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43234066 ↔ P 389106593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43234066 ≠ iter k 389106593 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2345: u = 3 + 2345*64 = 150083, B = 86447890, arrivals 182/155. -/
theorem cell5_arrivals :
    iter 182 86447890 = 1 ∧ iter 155 778031009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86447890 ↔ P 778031009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 86447890 ≠ iter k 778031009 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2345: u = 99 + 2345*128 = 300259, B = 172949266, arrivals 259/137. -/
theorem cell6_arrivals :
    iter 259 172949266 = 1 ∧ iter 137 1556543393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172949266 ↔ P 1556543393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 258, value 2. -/
theorem cell6_meet : iter 258 172949266 = iter 258 1556543393 := by
  decide +kernel
/-- Cell 7 at j = 2345: u = 35 + 2345*256 = 600355, B = 345804562, arrivals 241/241. -/
theorem cell7_arrivals :
    iter 241 345804562 = 1 ∧ iter 241 3112241057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345804562 ↔ P 3112241057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 51929255. -/
theorem cell7_meet : iter 17 345804562 = iter 17 3112241057 := by
  decide +kernel
/-- Cell 8 at j = 2345: u = 419 + 2345*512 = 1201059, B = 691810066, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 691810066 = 1 ∧ iter 153 6226290593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691810066 ↔ P 6226290593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 38958257. -/
theorem cell8_meet : iter 20 691810066 = iter 20 6226290593 := by
  decide +kernel
/-- Cell 9 at j = 2345: u = 675 + 2345*1024 = 2401955, B = 1383526162, arrivals 170/170. -/
theorem cell9_arrivals :
    iter 170 1383526162 = 1 ∧ iter 170 12451735457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1383526162 ↔ P 12451735457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 38955611. -/
theorem cell9_meet : iter 21 1383526162 = iter 21 12451735457 := by
  decide +kernel
/-- Cell 10 at j = 2345: u = 163 + 2345*2048 = 4802723, B = 2766368530, arrivals 103/103. -/
theorem cell10_arrivals :
    iter 103 2766368530 = 1 ∧ iter 103 24897316769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2766368530 ↔ P 24897316769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 41, value 1462124. -/
theorem cell10_meet : iter 41 2766368530 = iter 41 24897316769 := by
  decide +kernel
/-- Cell 11 at j = 2345: u = 1187 + 2345*4096 = 9606307, B = 5533232914, arrivals 188/180. -/
theorem cell11_arrivals :
    iter 188 5533232914 = 1 ∧ iter 180 49799096225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5533232914 ↔ P 49799096225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 187, value 2. -/
theorem cell11_meet : iter 187 5533232914 = iter 187 49799096225 := by
  decide +kernel
/-- Cell 12 at j = 2345: u = 7331 + 2345*8192 = 19217571, B = 11069320978, arrivals 143/143. -/
theorem cell12_arrivals :
    iter 143 11069320978 = 1 ∧ iter 143 99623888801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11069320978 ↔ P 99623888801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 133, value 11. -/
theorem cell12_meet : iter 133 11069320978 = iter 133 99623888801 := by
  decide +kernel
/-- Cell 13 at j = 2345: u = 3235 + 2345*16384 = 38423715, B = 22132059922, arrivals 144/174. -/
theorem cell13_arrivals :
    iter 144 22132059922 = 1 ∧ iter 174 199188539297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22132059922 ↔ P 199188539297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 173, value 2. -/
theorem cell13_meet : iter 173 22132059922 = iter 173 199188539297 := by
  decide +kernel
/-- Cell 14 at j = 2345: u = 11427 + 2345*32768 = 76852387, B = 44266974994, arrivals 248/248. -/
theorem cell14_arrivals :
    iter 248 44266974994 = 1 ∧ iter 248 398402774945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44266974994 ↔ P 398402774945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 187173281. -/
theorem cell14_meet : iter 38 44266974994 = iter 38 398402774945 := by
  decide +kernel
/-- Cell 16 at j = 2345: u = 27811 + 2345*131072 = 307391651, B = 177057591058, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 177057591058 = 1 ∧ iter 185 1593518319521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177057591058 ↔ P 1593518319521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 96, value 19808. -/
theorem cell16_meet : iter 96 177057591058 = iter 96 1593518319521 := by
  decide +kernel
/-- Cell 17 at j = 2345: u = 224419 + 2345*262144 = 614952099, B = 354212409106, arrivals 162/129. -/
theorem cell17_arrivals :
    iter 162 354212409106 = 1 ∧ iter 129 3187911681953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354212409106 ↔ P 3187911681953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 354212409106 ≠ iter k 3187911681953 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2345: u = 93347 + 2345*524288 = 1229548707, B = 708220055314, arrivals 187/149. -/
theorem cell18_arrivals :
    iter 187 708220055314 = 1 ∧ iter 149 6373980497825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 708220055314 ↔ P 6373980497825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 708220055314 = iter 186 6373980497825 := by
  decide +kernel
/-- Cell 28 at j = 2345: u = 409824419 + 2345*452984832 = 1062659255459, B = 612091731144466, arrivals 276/276. -/
theorem cell28_arrivals :
    iter 276 612091731144466 = 1 ∧ iter 276 5508825580300193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612091731144466 ↔ P 5508825580300193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 191710874621. -/
theorem cell28_meet : iter 37 612091731144466 = iter 37 5508825580300193 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2345: [2, 4, 5, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10809874 ≠ iter k 97288865 ∧
    iter k 43234066 ≠ iter k 389106593 ∧
    iter k 86447890 ≠ iter k 778031009 ∧
    iter k 354212409106 ≠ iter k 3187911681953 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2345
