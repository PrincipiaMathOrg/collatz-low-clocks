set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 502.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 502, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 502 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 502.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ502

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










/-- Cell 0 at j = 502: u = 0 + 502*2 = 1004, B = 578386, arrivals 124/119. -/
theorem cell0_arrivals :
    iter 124 578386 = 1 ∧ iter 119 5205473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578386 ↔ P 5205473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 578386 ≠ iter k 5205473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 502: u = 1 + 502*4 = 2009, B = 1157266, arrivals 52/52. -/
theorem cell1_arrivals :
    iter 52 1157266 = 1 ∧ iter 52 10415393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1157266 ↔ P 10415393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 36659. -/
theorem cell1_meet : iter 24 1157266 = iter 24 10415393 := by
  decide +kernel
/-- Cell 2 at j = 502: u = 7 + 502*8 = 4023, B = 2317330, arrivals 69/210. -/
theorem cell2_arrivals :
    iter 69 2317330 = 1 ∧ iter 210 20855969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2317330 ↔ P 20855969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2317330 ≠ iter k 20855969 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 502: u = 11 + 502*16 = 8043, B = 4632850, arrivals 135/165. -/
theorem cell3_arrivals :
    iter 135 4632850 = 1 ∧ iter 165 41695649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4632850 ↔ P 41695649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 164, value 2. -/
theorem cell3_meet : iter 164 4632850 = iter 164 41695649 := by
  decide +kernel
/-- Cell 4 at j = 502: u = 19 + 502*32 = 16083, B = 9263890, arrivals 128/147. -/
theorem cell4_arrivals :
    iter 128 9263890 = 1 ∧ iter 147 83375009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9263890 ↔ P 83375009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9263890 ≠ iter k 83375009 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 502: u = 3 + 502*64 = 32131, B = 18507538, arrivals 129/156. -/
theorem cell5_arrivals :
    iter 129 18507538 = 1 ∧ iter 156 166567841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18507538 ↔ P 166567841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 18507538 ≠ iter k 166567841 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 502: u = 99 + 502*128 = 64355, B = 37068562, arrivals 214/111. -/
theorem cell6_arrivals :
    iter 214 37068562 = 1 ∧ iter 111 333617057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37068562 ↔ P 333617057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 37068562 ≠ iter k 333617057 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 502: u = 35 + 502*256 = 128547, B = 74043154, arrivals 158/150. -/
theorem cell7_arrivals :
    iter 158 74043154 = 1 ∧ iter 150 666388385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74043154 ↔ P 666388385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 157, value 2. -/
theorem cell7_meet : iter 157 74043154 = iter 157 666388385 := by
  decide +kernel
/-- Cell 8 at j = 502: u = 419 + 502*512 = 257443, B = 148287250, arrivals 94/132. -/
theorem cell8_arrivals :
    iter 94 148287250 = 1 ∧ iter 132 1334585249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148287250 ↔ P 1334585249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 131, value 2. -/
theorem cell8_meet : iter 131 148287250 = iter 131 1334585249 := by
  decide +kernel
/-- Cell 9 at j = 502: u = 675 + 502*1024 = 514723, B = 296480530, arrivals 171/339. -/
theorem cell9_arrivals :
    iter 171 296480530 = 1 ∧ iter 339 2668324769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296480530 ↔ P 2668324769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 338, value 2. -/
theorem cell9_meet : iter 338 296480530 = iter 338 2668324769 := by
  decide +kernel
/-- Cell 10 at j = 502: u = 163 + 502*2048 = 1028259, B = 592277266, arrivals 161/226. -/
theorem cell10_arrivals :
    iter 161 592277266 = 1 ∧ iter 226 5330495393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592277266 ↔ P 5330495393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 592277266 ≠ iter k 5330495393 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 502: u = 1187 + 502*4096 = 2057379, B = 1185050386, arrivals 146/146. -/
theorem cell11_arrivals :
    iter 146 1185050386 = 1 ∧ iter 146 10665453473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1185050386 ↔ P 10665453473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 96, value 10739. -/
theorem cell11_meet : iter 96 1185050386 = iter 96 10665453473 := by
  decide +kernel
/-- Cell 12 at j = 502: u = 7331 + 502*8192 = 4119715, B = 2372955922, arrivals 155/220. -/
theorem cell12_arrivals :
    iter 155 2372955922 = 1 ∧ iter 220 21356603297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2372955922 ↔ P 21356603297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2372955922 ≠ iter k 21356603297 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 502: u = 3235 + 502*16384 = 8228003, B = 4739329810, arrivals 118/202. -/
theorem cell13_arrivals :
    iter 118 4739329810 = 1 ∧ iter 202 42653968289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4739329810 ↔ P 42653968289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 201, value 2. -/
theorem cell13_meet : iter 201 4739329810 = iter 201 42653968289 := by
  decide +kernel
/-- Cell 14 at j = 502: u = 11427 + 502*32768 = 16460963, B = 9481514770, arrivals 157/241. -/
theorem cell14_arrivals :
    iter 157 9481514770 = 1 ∧ iter 241 85333632929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9481514770 ↔ P 85333632929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 240, value 2. -/
theorem cell14_meet : iter 240 9481514770 = iter 240 85333632929 := by
  decide +kernel
/-- Cell 16 at j = 502: u = 27811 + 502*131072 = 65825955, B = 37915750162, arrivals 135/121. -/
theorem cell16_arrivals :
    iter 135 37915750162 = 1 ∧ iter 121 341241751457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37915750162 ↔ P 341241751457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 134, value 2. -/
theorem cell16_meet : iter 134 37915750162 = iter 134 341241751457 := by
  decide +kernel
/-- Cell 17 at j = 502: u = 224419 + 502*262144 = 131820707, B = 75928727314, arrivals 225/225. -/
theorem cell17_arrivals :
    iter 225 75928727314 = 1 ∧ iter 225 683358545825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75928727314 ↔ P 683358545825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 159, value 47. -/
theorem cell17_meet : iter 159 75928727314 = iter 159 683358545825 := by
  decide +kernel
/-- Cell 18 at j = 502: u = 93347 + 502*524288 = 263285923, B = 151652691730, arrivals 169/180. -/
theorem cell18_arrivals :
    iter 169 151652691730 = 1 ∧ iter 180 1364874225569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151652691730 ↔ P 1364874225569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 151652691730 ≠ iter k 1364874225569 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 502: u = 409824419 + 502*452984832 = 227808210083, B = 131217529007890, arrivals 212/212. -/
theorem cell28_arrivals :
    iter 212 131217529007890 = 1 ∧ iter 212 1180957761071009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131217529007890 ↔ P 1180957761071009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 210897905384. -/
theorem cell28_meet : iter 60 131217529007890 = iter 60 1180957761071009 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 502: [0, 2, 4, 5, 6, 10, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 578386 ≠ iter k 5205473 ∧
    iter k 2317330 ≠ iter k 20855969 ∧
    iter k 9263890 ≠ iter k 83375009 ∧
    iter k 18507538 ≠ iter k 166567841 ∧
    iter k 37068562 ≠ iter k 333617057 ∧
    iter k 592277266 ≠ iter k 5330495393 ∧
    iter k 2372955922 ≠ iter k 21356603297 ∧
    iter k 151652691730 ≠ iter k 1364874225569 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ502
