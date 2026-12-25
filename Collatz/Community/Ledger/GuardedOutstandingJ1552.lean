set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1552.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1552, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1552 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1552.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1552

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










/-- Cell 0 at j = 1552: u = 0 + 1552*2 = 3104, B = 1787986, arrivals 97/113. -/
theorem cell0_arrivals :
    iter 97 1787986 = 1 ∧ iter 113 16091873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1787986 ↔ P 16091873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 1787986 = iter 112 16091873 := by
  decide +kernel
/-- Cell 1 at j = 1552: u = 1 + 1552*4 = 6209, B = 3576466, arrivals 68/68. -/
theorem cell1_arrivals :
    iter 68 3576466 = 1 ∧ iter 68 32188193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3576466 ↔ P 32188193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 201404. -/
theorem cell1_meet : iter 20 3576466 = iter 20 32188193 := by
  decide +kernel
/-- Cell 2 at j = 1552: u = 7 + 1552*8 = 12423, B = 7155730, arrivals 172/107. -/
theorem cell2_arrivals :
    iter 172 7155730 = 1 ∧ iter 107 64401569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7155730 ↔ P 64401569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7155730 ≠ iter k 64401569 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1552: u = 11 + 1552*16 = 24843, B = 14309650, arrivals 154/97. -/
theorem cell3_arrivals :
    iter 154 14309650 = 1 ∧ iter 97 128786849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14309650 ↔ P 128786849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14309650 ≠ iter k 128786849 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1552: u = 19 + 1552*32 = 49683, B = 28617490, arrivals 109/174. -/
theorem cell4_arrivals :
    iter 109 28617490 = 1 ∧ iter 174 257557409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28617490 ↔ P 257557409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28617490 ≠ iter k 257557409 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1552: u = 3 + 1552*64 = 99331, B = 57214738, arrivals 118/118. -/
theorem cell5_arrivals :
    iter 118 57214738 = 1 ∧ iter 118 514932641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57214738 ↔ P 514932641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 57, value 9083. -/
theorem cell5_meet : iter 57 57214738 = iter 57 514932641 := by
  decide +kernel
/-- Cell 6 at j = 1552: u = 99 + 1552*128 = 198755, B = 114482962, arrivals 100/100. -/
theorem cell6_arrivals :
    iter 100 114482962 = 1 ∧ iter 100 1030346657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114482962 ↔ P 1030346657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 3442250. -/
theorem cell6_meet : iter 32 114482962 = iter 32 1030346657 := by
  decide +kernel
/-- Cell 7 at j = 1552: u = 35 + 1552*256 = 397347, B = 228871954, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 228871954 = 1 ∧ iter 88 2059847585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228871954 ↔ P 2059847585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22913039. -/
theorem cell7_meet : iter 16 228871954 = iter 16 2059847585 := by
  decide +kernel
/-- Cell 8 at j = 1552: u = 419 + 1552*512 = 795043, B = 457944850, arrivals 178/178. -/
theorem cell8_arrivals :
    iter 178 457944850 = 1 ∧ iter 178 4121503649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457944850 ↔ P 4121503649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 34384646. -/
theorem cell8_meet : iter 18 457944850 = iter 18 4121503649 := by
  decide +kernel
/-- Cell 9 at j = 1552: u = 675 + 1552*1024 = 1589923, B = 915795730, arrivals 179/179. -/
theorem cell9_arrivals :
    iter 179 915795730 = 1 ∧ iter 179 8242161569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915795730 ↔ P 8242161569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 19603235. -/
theorem cell9_meet : iter 42 915795730 = iter 42 8242161569 := by
  decide +kernel
/-- Cell 10 at j = 1552: u = 163 + 1552*2048 = 3178659, B = 1830907666, arrivals 104/161. -/
theorem cell10_arrivals :
    iter 104 1830907666 = 1 ∧ iter 161 16478168993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1830907666 ↔ P 16478168993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1830907666 ≠ iter k 16478168993 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1552: u = 1187 + 1552*4096 = 6358179, B = 3662311186, arrivals 127/127. -/
theorem cell11_arrivals :
    iter 127 3662311186 = 1 ∧ iter 127 32960800673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3662311186 ↔ P 32960800673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 101, value 9335. -/
theorem cell11_meet : iter 101 3662311186 = iter 101 32960800673 := by
  decide +kernel
/-- Cell 12 at j = 1552: u = 7331 + 1552*8192 = 12721315, B = 7327477522, arrivals 182/182. -/
theorem cell12_arrivals :
    iter 182 7327477522 = 1 ∧ iter 182 65947297697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7327477522 ↔ P 65947297697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 43, value 26141609. -/
theorem cell12_meet : iter 43 7327477522 = iter 43 65947297697 := by
  decide +kernel
/-- Cell 13 at j = 1552: u = 3235 + 1552*16384 = 25431203, B = 14648373010, arrivals 164/164. -/
theorem cell13_arrivals :
    iter 164 14648373010 = 1 ∧ iter 164 131835357089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14648373010 ↔ P 131835357089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 95, value 3278. -/
theorem cell13_meet : iter 95 14648373010 = iter 95 131835357089 := by
  decide +kernel
/-- Cell 14 at j = 1552: u = 11427 + 1552*32768 = 50867363, B = 29299601170, arrivals 130/130. -/
theorem cell14_arrivals :
    iter 130 29299601170 = 1 ∧ iter 130 263696410529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29299601170 ↔ P 263696410529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 80, value 98219. -/
theorem cell14_meet : iter 80 29299601170 = iter 80 263696410529 := by
  decide +kernel
/-- Cell 16 at j = 1552: u = 27811 + 1552*131072 = 203451555, B = 117188095762, arrivals 186/197. -/
theorem cell16_arrivals :
    iter 186 117188095762 = 1 ∧ iter 197 1054692861857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117188095762 ↔ P 1054692861857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 117188095762 ≠ iter k 1054692861857 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1552: u = 224419 + 1552*262144 = 407071907, B = 234473418514, arrivals 187/187. -/
theorem cell17_arrivals :
    iter 187 234473418514 = 1 ∧ iter 187 2110260766625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234473418514 ↔ P 2110260766625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 141, value 5690. -/
theorem cell17_meet : iter 141 234473418514 = iter 141 2110260766625 := by
  decide +kernel
/-- Cell 18 at j = 1552: u = 93347 + 1552*524288 = 813788323, B = 468742074130, arrivals 196/337. -/
theorem cell18_arrivals :
    iter 196 468742074130 = 1 ∧ iter 337 4218678667169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468742074130 ↔ P 4218678667169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 468742074130 ≠ iter k 4218678667169 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1552: u = 409824419 + 1552*452984832 = 703442283683, B = 405182755401490, arrivals 239/258. -/
theorem cell28_arrivals :
    iter 239 405182755401490 = 1 ∧ iter 258 3646644798613409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405182755401490 ↔ P 3646644798613409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 405182755401490 ≠ iter k 3646644798613409 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1552: [2, 3, 4, 10, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7155730 ≠ iter k 64401569 ∧
    iter k 14309650 ≠ iter k 128786849 ∧
    iter k 28617490 ≠ iter k 257557409 ∧
    iter k 1830907666 ≠ iter k 16478168993 ∧
    iter k 117188095762 ≠ iter k 1054692861857 ∧
    iter k 468742074130 ≠ iter k 4218678667169 ∧
    iter k 405182755401490 ≠ iter k 3646644798613409 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1552
