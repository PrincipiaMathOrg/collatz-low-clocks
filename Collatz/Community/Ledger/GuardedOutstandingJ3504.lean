set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3504.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3504, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3504 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3504.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3504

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










/-- Cell 0 at j = 3504: u = 0 + 3504*2 = 7008, B = 4036690, arrivals 84/144. -/
theorem cell0_arrivals :
    iter 84 4036690 = 1 ∧ iter 144 36330209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4036690 ↔ P 36330209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 4036690 = iter 143 36330209 := by
  decide +kernel
/-- Cell 1 at j = 3504: u = 1 + 3504*4 = 14017, B = 8073874, arrivals 123/93. -/
theorem cell1_arrivals :
    iter 123 8073874 = 1 ∧ iter 93 72664865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8073874 ↔ P 72664865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 8073874 = iter 122 72664865 := by
  decide +kernel
/-- Cell 2 at j = 3504: u = 7 + 3504*8 = 28039, B = 16150546, arrivals 132/151. -/
theorem cell2_arrivals :
    iter 132 16150546 = 1 ∧ iter 151 145354913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16150546 ↔ P 145354913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16150546 ≠ iter k 145354913 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3504: u = 11 + 3504*16 = 56075, B = 32299282, arrivals 152/133. -/
theorem cell3_arrivals :
    iter 152 32299282 = 1 ∧ iter 133 290693537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32299282 ↔ P 290693537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32299282 ≠ iter k 290693537 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3504: u = 19 + 3504*32 = 112147, B = 64596754, arrivals 88/153. -/
theorem cell4_arrivals :
    iter 88 64596754 = 1 ∧ iter 153 581370785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64596754 ↔ P 581370785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64596754 ≠ iter k 581370785 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3504: u = 3 + 3504*64 = 224259, B = 129173266, arrivals 230/230. -/
theorem cell5_arrivals :
    iter 230 129173266 = 1 ∧ iter 230 1162559393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129173266 ↔ P 1162559393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 3068804. -/
theorem cell5_meet : iter 26 129173266 = iter 26 1162559393 := by
  decide +kernel
/-- Cell 6 at j = 3504: u = 99 + 3504*128 = 448611, B = 258400018, arrivals 155/90. -/
theorem cell6_arrivals :
    iter 155 258400018 = 1 ∧ iter 90 2325600161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258400018 ↔ P 2325600161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 258400018 ≠ iter k 2325600161 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3504: u = 35 + 3504*256 = 897059, B = 516706066, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 516706066 = 1 ∧ iter 156 4650354593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516706066 ↔ P 4650354593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51728951. -/
theorem cell7_meet : iter 16 516706066 = iter 16 4650354593 := by
  decide +kernel
/-- Cell 8 at j = 3504: u = 419 + 3504*512 = 1794467, B = 1033613074, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 1033613074 = 1 ∧ iter 92 9302517665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1033613074 ↔ P 9302517665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 77608514. -/
theorem cell8_meet : iter 18 1033613074 = iter 18 9302517665 := by
  decide +kernel
/-- Cell 9 at j = 3504: u = 675 + 3504*1024 = 3588771, B = 2067132178, arrivals 93/139. -/
theorem cell9_arrivals :
    iter 93 2067132178 = 1 ∧ iter 139 18604189601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2067132178 ↔ P 18604189601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 2067132178 = iter 138 18604189601 := by
  decide +kernel
/-- Cell 10 at j = 3504: u = 163 + 3504*2048 = 7176355, B = 4133580562, arrivals 132/178. -/
theorem cell10_arrivals :
    iter 132 4133580562 = 1 ∧ iter 178 37202225057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4133580562 ↔ P 37202225057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 4133580562 = iter 177 37202225057 := by
  decide +kernel
/-- Cell 11 at j = 3504: u = 1187 + 3504*4096 = 14353571, B = 8267656978, arrivals 103/225. -/
theorem cell11_arrivals :
    iter 103 8267656978 = 1 ∧ iter 225 74408912801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8267656978 ↔ P 74408912801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 224, value 2. -/
theorem cell11_meet : iter 224 8267656978 = iter 224 74408912801 := by
  decide +kernel
/-- Cell 12 at j = 3504: u = 7331 + 3504*8192 = 28712099, B = 16538169106, arrivals 134/199. -/
theorem cell12_arrivals :
    iter 134 16538169106 = 1 ∧ iter 199 148843521953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16538169106 ↔ P 148843521953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16538169106 ≠ iter k 148843521953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3504: u = 3235 + 3504*16384 = 57412771, B = 33069756178, arrivals 157/227. -/
theorem cell13_arrivals :
    iter 157 33069756178 = 1 ∧ iter 227 297627805601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33069756178 ↔ P 297627805601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 33069756178 = iter 226 297627805601 := by
  decide +kernel
/-- Cell 14 at j = 3504: u = 11427 + 3504*32768 = 114830499, B = 66142367506, arrivals 136/158. -/
theorem cell14_arrivals :
    iter 136 66142367506 = 1 ∧ iter 158 595281307553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66142367506 ↔ P 595281307553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 157, value 2. -/
theorem cell14_meet : iter 157 66142367506 = iter 157 595281307553 := by
  decide +kernel
/-- Cell 16 at j = 3504: u = 27811 + 3504*131072 = 459304099, B = 264559161106, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 264559161106 = 1 ∧ iter 192 2381032449953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264559161106 ↔ P 2381032449953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 131, value 729800. -/
theorem cell16_meet : iter 131 264559161106 = iter 131 2381032449953 := by
  decide +kernel
/-- Cell 17 at j = 3504: u = 224419 + 3504*262144 = 918776995, B = 529215549202, arrivals 147/112. -/
theorem cell17_arrivals :
    iter 147 529215549202 = 1 ∧ iter 112 4762939942817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529215549202 ↔ P 4762939942817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 529215549202 ≠ iter k 4762939942817 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3504: u = 93347 + 3504*524288 = 1837198499, B = 1058226335506, arrivals 194/194. -/
theorem cell18_arrivals :
    iter 194 1058226335506 = 1 ∧ iter 194 9524037019553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058226335506 ↔ P 9524037019553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 117979454. -/
theorem cell18_meet : iter 48 1058226335506 = iter 48 9524037019553 := by
  decide +kernel
/-- Cell 28 at j = 3504: u = 409824419 + 3504*452984832 = 1587668675747, B = 914497157230354, arrivals 237/183. -/
theorem cell28_arrivals :
    iter 237 914497157230354 = 1 ∧ iter 183 8230474415073185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 914497157230354 ↔ P 8230474415073185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 236, value 2. -/
theorem cell28_meet : iter 236 914497157230354 = iter 236 8230474415073185 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3504: [2, 3, 4, 6, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16150546 ≠ iter k 145354913 ∧
    iter k 32299282 ≠ iter k 290693537 ∧
    iter k 64596754 ≠ iter k 581370785 ∧
    iter k 258400018 ≠ iter k 2325600161 ∧
    iter k 16538169106 ≠ iter k 148843521953 ∧
    iter k 529215549202 ≠ iter k 4762939942817 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3504
