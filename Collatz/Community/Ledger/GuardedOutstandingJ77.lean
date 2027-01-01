set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 77.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 77, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 77 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 77.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ77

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










/-- Cell 0 at j = 77: u = 0 + 77*2 = 154, B = 88786, arrivals 134/237. -/
theorem cell0_arrivals :
    iter 134 88786 = 1 ∧ iter 237 799073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88786 ↔ P 799073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 88786 ≠ iter k 799073 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 77: u = 1 + 77*4 = 309, B = 178066, arrivals 51/65. -/
theorem cell1_arrivals :
    iter 51 178066 = 1 ∧ iter 65 1602593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178066 ↔ P 1602593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 64, value 2. -/
theorem cell1_meet : iter 64 178066 = iter 64 1602593 := by
  decide +kernel
/-- Cell 2 at j = 77: u = 7 + 77*8 = 623, B = 358930, arrivals 52/136. -/
theorem cell2_arrivals :
    iter 52 358930 = 1 ∧ iter 136 3230369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358930 ↔ P 3230369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 358930 = iter 135 3230369 := by
  decide +kernel
/-- Cell 3 at j = 77: u = 11 + 77*16 = 1243, B = 716050, arrivals 137/137. -/
theorem cell3_arrivals :
    iter 137 716050 = 1 ∧ iter 137 6444449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716050 ↔ P 6444449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 79, value 3503. -/
theorem cell3_meet : iter 79 716050 = iter 79 6444449 := by
  decide +kernel
/-- Cell 4 at j = 77: u = 19 + 77*32 = 2483, B = 1430290, arrivals 138/157. -/
theorem cell4_arrivals :
    iter 138 1430290 = 1 ∧ iter 157 12872609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1430290 ↔ P 12872609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1430290 ≠ iter k 12872609 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 77: u = 3 + 77*64 = 4931, B = 2840338, arrivals 85/150. -/
theorem cell5_arrivals :
    iter 85 2840338 = 1 ∧ iter 150 25563041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2840338 ↔ P 25563041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 2840338 ≠ iter k 25563041 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 77: u = 99 + 77*128 = 9955, B = 5734162, arrivals 121/121. -/
theorem cell6_arrivals :
    iter 121 5734162 = 1 ∧ iter 121 51607457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5734162 ↔ P 51607457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 94, value 209. -/
theorem cell6_meet : iter 94 5734162 = iter 94 51607457 := by
  decide +kernel
/-- Cell 7 at j = 77: u = 35 + 77*256 = 19747, B = 11374354, arrivals 179/133. -/
theorem cell7_arrivals :
    iter 179 11374354 = 1 ∧ iter 133 102369185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11374354 ↔ P 102369185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 178, value 2. -/
theorem cell7_meet : iter 178 11374354 = iter 178 102369185 := by
  decide +kernel
/-- Cell 8 at j = 77: u = 419 + 77*512 = 39843, B = 22949650, arrivals 134/199. -/
theorem cell8_arrivals :
    iter 134 22949650 = 1 ∧ iter 199 206546849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22949650 ↔ P 206546849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 22949650 ≠ iter k 206546849 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 77: u = 675 + 77*1024 = 79523, B = 45805330, arrivals 78/105. -/
theorem cell9_arrivals :
    iter 78 45805330 = 1 ∧ iter 105 412247969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45805330 ↔ P 412247969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 45805330 ≠ iter k 412247969 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 77: u = 163 + 77*2048 = 157859, B = 90926866, arrivals 247/201. -/
theorem cell10_arrivals :
    iter 247 90926866 = 1 ∧ iter 201 818341793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90926866 ↔ P 818341793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 246, value 2. -/
theorem cell10_meet : iter 246 90926866 = iter 246 818341793 := by
  decide +kernel
/-- Cell 11 at j = 77: u = 1187 + 77*4096 = 316579, B = 182349586, arrivals 191/129. -/
theorem cell11_arrivals :
    iter 191 182349586 = 1 ∧ iter 129 1641146273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182349586 ↔ P 1641146273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 190, value 2. -/
theorem cell11_meet : iter 190 182349586 = iter 190 1641146273 := by
  decide +kernel
/-- Cell 12 at j = 77: u = 7331 + 77*8192 = 638115, B = 367554322, arrivals 119/211. -/
theorem cell12_arrivals :
    iter 119 367554322 = 1 ∧ iter 211 3307988897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367554322 ↔ P 3307988897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 210, value 2. -/
theorem cell12_meet : iter 210 367554322 = iter 210 3307988897 := by
  decide +kernel
/-- Cell 13 at j = 77: u = 3235 + 77*16384 = 1264803, B = 728526610, arrivals 82/139. -/
theorem cell13_arrivals :
    iter 82 728526610 = 1 ∧ iter 139 6556739489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 728526610 ↔ P 6556739489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 728526610 ≠ iter k 6556739489 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 77: u = 11427 + 77*32768 = 2534563, B = 1459908370, arrivals 167/167. -/
theorem cell14_arrivals :
    iter 167 1459908370 = 1 ∧ iter 167 13139175329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1459908370 ↔ P 13139175329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 6944519. -/
theorem cell14_meet : iter 41 1459908370 = iter 41 13139175329 := by
  decide +kernel
/-- Cell 16 at j = 77: u = 27811 + 77*131072 = 10120355, B = 5829324562, arrivals 96/150. -/
theorem cell16_arrivals :
    iter 96 5829324562 = 1 ∧ iter 150 52463921057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5829324562 ↔ P 52463921057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 149, value 2. -/
theorem cell16_meet : iter 149 5829324562 = iter 149 52463921057 := by
  decide +kernel
/-- Cell 17 at j = 77: u = 224419 + 77*262144 = 20409507, B = 11755876114, arrivals 208/230. -/
theorem cell17_arrivals :
    iter 208 11755876114 = 1 ∧ iter 230 105802885025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11755876114 ↔ P 105802885025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 229, value 2. -/
theorem cell17_meet : iter 229 11755876114 = iter 229 105802885025 := by
  decide +kernel
/-- Cell 18 at j = 77: u = 93347 + 77*524288 = 40463523, B = 23306989330, arrivals 125/190. -/
theorem cell18_arrivals :
    iter 125 23306989330 = 1 ∧ iter 190 209762903969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23306989330 ↔ P 209762903969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 23306989330 ≠ iter k 209762903969 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 77: u = 409824419 + 77*452984832 = 35289656483, B = 20326842134290, arrivals 130/241. -/
theorem cell28_arrivals :
    iter 130 20326842134290 = 1 ∧ iter 241 182941579208609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20326842134290 ↔ P 182941579208609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 20326842134290 ≠ iter k 182941579208609 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 77: [0, 4, 5, 8, 9, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 88786 ≠ iter k 799073 ∧
    iter k 1430290 ≠ iter k 12872609 ∧
    iter k 2840338 ≠ iter k 25563041 ∧
    iter k 22949650 ≠ iter k 206546849 ∧
    iter k 45805330 ≠ iter k 412247969 ∧
    iter k 728526610 ≠ iter k 6556739489 ∧
    iter k 23306989330 ≠ iter k 209762903969 ∧
    iter k 20326842134290 ≠ iter k 182941579208609 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ77
