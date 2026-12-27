set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2755.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2755, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2755 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2755.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2755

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










/-- Cell 0 at j = 2755: u = 0 + 2755*2 = 5510, B = 3173842, arrivals 117/117. -/
theorem cell0_arrivals :
    iter 117 3173842 = 1 ∧ iter 117 28564577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3173842 ↔ P 28564577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 50, value 7166. -/
theorem cell0_meet : iter 50 3173842 = iter 50 28564577 := by
  decide +kernel
/-- Cell 1 at j = 2755: u = 1 + 2755*4 = 11021, B = 6348178, arrivals 99/102. -/
theorem cell1_arrivals :
    iter 99 6348178 = 1 ∧ iter 102 57133601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6348178 ↔ P 57133601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6348178 ≠ iter k 57133601 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2755: u = 7 + 2755*8 = 22047, B = 12699154, arrivals 138/100. -/
theorem cell2_arrivals :
    iter 138 12699154 = 1 ∧ iter 100 114292385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12699154 ↔ P 114292385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 12699154 = iter 137 114292385 := by
  decide +kernel
/-- Cell 3 at j = 2755: u = 11 + 2755*16 = 44091, B = 25396498, arrivals 120/158. -/
theorem cell3_arrivals :
    iter 120 25396498 = 1 ∧ iter 158 228568481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25396498 ↔ P 228568481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 25396498 = iter 157 228568481 := by
  decide +kernel
/-- Cell 4 at j = 2755: u = 19 + 2755*32 = 88179, B = 50791186, arrivals 178/105. -/
theorem cell4_arrivals :
    iter 178 50791186 = 1 ∧ iter 105 457120673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50791186 ↔ P 457120673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50791186 ≠ iter k 457120673 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2755: u = 3 + 2755*64 = 176323, B = 101562130, arrivals 141/122. -/
theorem cell5_arrivals :
    iter 141 101562130 = 1 ∧ iter 122 914059169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101562130 ↔ P 914059169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 101562130 ≠ iter k 914059169 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2755: u = 99 + 2755*128 = 352739, B = 203177746, arrivals 142/180. -/
theorem cell6_arrivals :
    iter 142 203177746 = 1 ∧ iter 180 1828599713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203177746 ↔ P 1828599713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 203177746 = iter 179 1828599713 := by
  decide +kernel
/-- Cell 7 at j = 2755: u = 35 + 2755*256 = 705315, B = 406261522, arrivals 162/124. -/
theorem cell7_arrivals :
    iter 162 406261522 = 1 ∧ iter 124 3656353697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406261522 ↔ P 3656353697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 161, value 2. -/
theorem cell7_meet : iter 161 406261522 = iter 161 3656353697 := by
  decide +kernel
/-- Cell 8 at j = 2755: u = 419 + 2755*512 = 1410979, B = 812723986, arrivals 79/79. -/
theorem cell8_arrivals :
    iter 79 812723986 = 1 ∧ iter 79 7314515873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 812723986 ↔ P 7314515873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 41, value 429554. -/
theorem cell8_meet : iter 41 812723986 = iter 41 7314515873 := by
  decide +kernel
/-- Cell 9 at j = 2755: u = 675 + 2755*1024 = 2821795, B = 1625354002, arrivals 137/183. -/
theorem cell9_arrivals :
    iter 137 1625354002 = 1 ∧ iter 183 14628186017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1625354002 ↔ P 14628186017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 182, value 2. -/
theorem cell9_meet : iter 182 1625354002 = iter 182 14628186017 := by
  decide +kernel
/-- Cell 10 at j = 2755: u = 163 + 2755*2048 = 5642403, B = 3250024210, arrivals 127/165. -/
theorem cell10_arrivals :
    iter 127 3250024210 = 1 ∧ iter 165 29250217889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3250024210 ↔ P 29250217889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3250024210 = iter 164 29250217889 := by
  decide +kernel
/-- Cell 11 at j = 2755: u = 1187 + 2755*4096 = 11285667, B = 6500544274, arrivals 96/185. -/
theorem cell11_arrivals :
    iter 96 6500544274 = 1 ∧ iter 185 58504898465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6500544274 ↔ P 58504898465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6500544274 ≠ iter k 58504898465 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2755: u = 7331 + 2755*8192 = 22576291, B = 13003943698, arrivals 129/167. -/
theorem cell12_arrivals :
    iter 129 13003943698 = 1 ∧ iter 167 117035493281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13003943698 ↔ P 117035493281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 166, value 2. -/
theorem cell12_meet : iter 166 13003943698 = iter 166 117035493281 := by
  decide +kernel
/-- Cell 13 at j = 2755: u = 3235 + 2755*16384 = 45141155, B = 26001305362, arrivals 130/130. -/
theorem cell13_arrivals :
    iter 130 26001305362 = 1 ∧ iter 130 234011748257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26001305362 ↔ P 234011748257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 24764627. -/
theorem cell13_meet : iter 56 26001305362 = iter 56 234011748257 := by
  decide +kernel
/-- Cell 14 at j = 2755: u = 11427 + 2755*32768 = 90287267, B = 52005465874, arrivals 131/215. -/
theorem cell14_arrivals :
    iter 131 52005465874 = 1 ∧ iter 215 468049192865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52005465874 ↔ P 468049192865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 214, value 2. -/
theorem cell14_meet : iter 214 52005465874 = iter 214 468049192865 := by
  decide +kernel
/-- Cell 16 at j = 2755: u = 27811 + 2755*131072 = 361131171, B = 208011554578, arrivals 133/133. -/
theorem cell16_arrivals :
    iter 133 208011554578 = 1 ∧ iter 133 1872103991201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208011554578 ↔ P 1872103991201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 41228048. -/
theorem cell16_meet : iter 44 208011554578 = iter 44 1872103991201 := by
  decide +kernel
/-- Cell 17 at j = 2755: u = 224419 + 2755*262144 = 722431139, B = 416120336146, arrivals 191/153. -/
theorem cell17_arrivals :
    iter 191 416120336146 = 1 ∧ iter 153 3745083025313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416120336146 ↔ P 3745083025313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 416120336146 = iter 190 3745083025313 := by
  decide +kernel
/-- Cell 18 at j = 2755: u = 93347 + 2755*524288 = 1444506787, B = 832035909394, arrivals 135/173. -/
theorem cell18_arrivals :
    iter 135 832035909394 = 1 ∧ iter 173 7488323184545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832035909394 ↔ P 7488323184545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 172, value 2. -/
theorem cell18_meet : iter 172 832035909394 = iter 172 7488323184545 := by
  decide +kernel
/-- Cell 28 at j = 2755: u = 409824419 + 2755*452984832 = 1248383036579, B = 719068629069586, arrivals 254/224. -/
theorem cell28_arrivals :
    iter 254 719068629069586 = 1 ∧ iter 224 6471617661626273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719068629069586 ↔ P 6471617661626273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 719068629069586 = iter 253 6471617661626273 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2755: [1, 4, 5, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6348178 ≠ iter k 57133601 ∧
    iter k 50791186 ≠ iter k 457120673 ∧
    iter k 101562130 ≠ iter k 914059169 ∧
    iter k 6500544274 ≠ iter k 58504898465 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ2755
