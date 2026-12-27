set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3120.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3120, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3120 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3120.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3120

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










/-- Cell 0 at j = 3120: u = 0 + 3120*2 = 6240, B = 3594322, arrivals 171/125. -/
theorem cell0_arrivals :
    iter 171 3594322 = 1 ∧ iter 125 32348897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3594322 ↔ P 32348897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 3594322 = iter 170 32348897 := by
  decide +kernel
/-- Cell 1 at j = 3120: u = 1 + 3120*4 = 12481, B = 7189138, arrivals 80/172. -/
theorem cell1_arrivals :
    iter 80 7189138 = 1 ∧ iter 172 64702241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7189138 ↔ P 64702241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 7189138 = iter 171 64702241 := by
  decide +kernel
/-- Cell 2 at j = 3120: u = 7 + 3120*8 = 24967, B = 14381074, arrivals 154/149. -/
theorem cell2_arrivals :
    iter 154 14381074 = 1 ∧ iter 149 129429665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14381074 ↔ P 129429665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14381074 ≠ iter k 129429665 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3120: u = 11 + 3120*16 = 49931, B = 28760338, arrivals 98/147. -/
theorem cell3_arrivals :
    iter 98 28760338 = 1 ∧ iter 147 258843041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28760338 ↔ P 258843041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28760338 ≠ iter k 258843041 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3120: u = 19 + 3120*32 = 99859, B = 57518866, arrivals 91/175. -/
theorem cell4_arrivals :
    iter 91 57518866 = 1 ∧ iter 175 517669793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57518866 ↔ P 517669793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 57518866 = iter 174 517669793 := by
  decide +kernel
/-- Cell 5 at j = 3120: u = 3 + 3120*64 = 199683, B = 115017490, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 115017490 = 1 ∧ iter 149 1035157409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115017490 ↔ P 1035157409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 24592511. -/
theorem cell5_meet : iter 26 115017490 = iter 26 1035157409 := by
  decide +kernel
/-- Cell 6 at j = 3120: u = 99 + 3120*128 = 399459, B = 230088466, arrivals 158/150. -/
theorem cell6_arrivals :
    iter 158 230088466 = 1 ∧ iter 150 2070796193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230088466 ↔ P 2070796193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 230088466 = iter 157 2070796193 := by
  decide +kernel
/-- Cell 7 at j = 3120: u = 35 + 3120*256 = 798755, B = 460082962, arrivals 197/197. -/
theorem cell7_arrivals :
    iter 197 460082962 = 1 ∧ iter 197 4140746657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460082962 ↔ P 4140746657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46060247. -/
theorem cell7_meet : iter 16 460082962 = iter 16 4140746657 := by
  decide +kernel
/-- Cell 8 at j = 3120: u = 419 + 3120*512 = 1597859, B = 920366866, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 920366866 = 1 ∧ iter 103 8283301793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 920366866 ↔ P 8283301793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 69105458. -/
theorem cell8_meet : iter 18 920366866 = iter 18 8283301793 := by
  decide +kernel
/-- Cell 9 at j = 3120: u = 675 + 3120*1024 = 3195555, B = 1840639762, arrivals 153/161. -/
theorem cell9_arrivals :
    iter 153 1840639762 = 1 ∧ iter 161 16565757857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1840639762 ↔ P 16565757857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 160, value 2. -/
theorem cell9_meet : iter 160 1840639762 = iter 160 16565757857 := by
  decide +kernel
/-- Cell 10 at j = 3120: u = 163 + 3120*2048 = 6389923, B = 3680595730, arrivals 181/181. -/
theorem cell10_arrivals :
    iter 181 3680595730 = 1 ∧ iter 181 33125361569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3680595730 ↔ P 33125361569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 76, value 21935. -/
theorem cell10_meet : iter 76 3680595730 = iter 76 33125361569 := by
  decide +kernel
/-- Cell 11 at j = 3120: u = 1187 + 3120*4096 = 12780707, B = 7361687314, arrivals 90/247. -/
theorem cell11_arrivals :
    iter 90 7361687314 = 1 ∧ iter 247 66255185825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7361687314 ↔ P 66255185825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7361687314 ≠ iter k 66255185825 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3120: u = 7331 + 3120*8192 = 25566371, B = 14726229778, arrivals 175/164. -/
theorem cell12_arrivals :
    iter 175 14726229778 = 1 ∧ iter 164 132536068001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14726229778 ↔ P 132536068001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14726229778 ≠ iter k 132536068001 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3120: u = 3235 + 3120*16384 = 51121315, B = 29445877522, arrivals 184/249. -/
theorem cell13_arrivals :
    iter 184 29445877522 = 1 ∧ iter 249 265012897697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29445877522 ↔ P 265012897697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29445877522 ≠ iter k 265012897697 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3120: u = 11427 + 3120*32768 = 102247587, B = 58894610194, arrivals 185/185. -/
theorem cell14_arrivals :
    iter 185 58894610194 = 1 ∧ iter 185 530051491745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58894610194 ↔ P 530051491745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 98379479. -/
theorem cell14_meet : iter 33 58894610194 = iter 33 530051491745 := by
  decide +kernel
/-- Cell 16 at j = 3120: u = 27811 + 3120*131072 = 408972451, B = 235568131858, arrivals 179/252. -/
theorem cell16_arrivals :
    iter 179 235568131858 = 1 ∧ iter 252 2120113186721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235568131858 ↔ P 2120113186721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 235568131858 ≠ iter k 2120113186721 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3120: u = 224419 + 3120*262144 = 818113699, B = 471233490706, arrivals 207/161. -/
theorem cell17_arrivals :
    iter 207 471233490706 = 1 ∧ iter 161 4241101416353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471233490706 ↔ P 4241101416353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 471233490706 = iter 206 4241101416353 := by
  decide +kernel
/-- Cell 18 at j = 3120: u = 93347 + 3120*524288 = 1635871907, B = 942262218514, arrivals 189/181. -/
theorem cell18_arrivals :
    iter 189 942262218514 = 1 ∧ iter 181 8480359966625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942262218514 ↔ P 8480359966625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 942262218514 = iter 188 8480359966625 := by
  decide +kernel
/-- Cell 28 at j = 3120: u = 409824419 + 3120*452984832 = 1413722500259, B = 814304160149266, arrivals 186/221. -/
theorem cell28_arrivals :
    iter 186 814304160149266 = 1 ∧ iter 221 7328737441343393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 814304160149266 ↔ P 7328737441343393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 814304160149266 ≠ iter k 7328737441343393 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3120: [2, 3, 11, 12, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14381074 ≠ iter k 129429665 ∧
    iter k 28760338 ≠ iter k 258843041 ∧
    iter k 7361687314 ≠ iter k 66255185825 ∧
    iter k 14726229778 ≠ iter k 132536068001 ∧
    iter k 29445877522 ≠ iter k 265012897697 ∧
    iter k 235568131858 ≠ iter k 2120113186721 ∧
    iter k 814304160149266 ≠ iter k 7328737441343393 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3120
