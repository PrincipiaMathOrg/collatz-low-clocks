set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2228.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2228, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2228 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2228.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2228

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










/-- Cell 0 at j = 2228: u = 0 + 2228*2 = 4456, B = 2566738, arrivals 53/180. -/
theorem cell0_arrivals :
    iter 53 2566738 = 1 ∧ iter 180 23100641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2566738 ↔ P 23100641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2566738 ≠ iter k 23100641 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2228: u = 1 + 2228*4 = 8913, B = 5133970, arrivals 116/78. -/
theorem cell1_arrivals :
    iter 116 5133970 = 1 ∧ iter 78 46205729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5133970 ↔ P 46205729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 5133970 = iter 115 46205729 := by
  decide +kernel
/-- Cell 2 at j = 2228: u = 7 + 2228*8 = 17831, B = 10270738, arrivals 109/109. -/
theorem cell2_arrivals :
    iter 109 10270738 = 1 ∧ iter 109 92436641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10270738 ↔ P 92436641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 42, value 219854. -/
theorem cell2_meet : iter 42 10270738 = iter 42 92436641 := by
  decide +kernel
/-- Cell 3 at j = 2228: u = 11 + 2228*16 = 35659, B = 20539666, arrivals 172/172. -/
theorem cell3_arrivals :
    iter 172 20539666 = 1 ∧ iter 172 184856993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20539666 ↔ P 184856993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 11116484. -/
theorem cell3_meet : iter 31 20539666 = iter 31 184856993 := by
  decide +kernel
/-- Cell 4 at j = 2228: u = 19 + 2228*32 = 71315, B = 41077522, arrivals 81/81. -/
theorem cell4_arrivals :
    iter 81 41077522 = 1 ∧ iter 81 369697697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41077522 ↔ P 369697697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 68618. -/
theorem cell4_meet : iter 33 41077522 = iter 33 369697697 := by
  decide +kernel
/-- Cell 5 at j = 2228: u = 3 + 2228*64 = 142595, B = 82134802, arrivals 93/120. -/
theorem cell5_arrivals :
    iter 93 82134802 = 1 ∧ iter 120 739213217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82134802 ↔ P 739213217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 82134802 ≠ iter k 739213217 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2228: u = 99 + 2228*128 = 285283, B = 164323090, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 164323090 = 1 ∧ iter 148 1478907809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164323090 ↔ P 1478907809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 61, value 1631. -/
theorem cell6_meet : iter 61 164323090 = iter 61 1478907809 := by
  decide +kernel
/-- Cell 7 at j = 2228: u = 35 + 2228*256 = 570403, B = 328552210, arrivals 187/187. -/
theorem cell7_arrivals :
    iter 187 328552210 = 1 ∧ iter 187 2956969889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328552210 ↔ P 2956969889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32892320. -/
theorem cell7_meet : iter 16 328552210 = iter 16 2956969889 := by
  decide +kernel
/-- Cell 8 at j = 2228: u = 419 + 2228*512 = 1141155, B = 657305362, arrivals 272/177. -/
theorem cell8_arrivals :
    iter 272 657305362 = 1 ∧ iter 177 5915748257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 657305362 ↔ P 5915748257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 657305362 ≠ iter k 5915748257 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2228: u = 675 + 2228*1024 = 2282147, B = 1314516754, arrivals 189/189. -/
theorem cell9_arrivals :
    iter 189 1314516754 = 1 ∧ iter 189 11830650785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1314516754 ↔ P 11830650785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 22232594. -/
theorem cell9_meet : iter 36 1314516754 = iter 36 11830650785 := by
  decide +kernel
/-- Cell 10 at j = 2228: u = 163 + 2228*2048 = 4563107, B = 2628349714, arrivals 133/190. -/
theorem cell10_arrivals :
    iter 133 2628349714 = 1 ∧ iter 190 23655147425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2628349714 ↔ P 23655147425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2628349714 ≠ iter k 23655147425 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2228: u = 1187 + 2228*4096 = 9127075, B = 5257195282, arrivals 118/118. -/
theorem cell11_arrivals :
    iter 118 5257195282 = 1 ∧ iter 118 47314757537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5257195282 ↔ P 47314757537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 55509590. -/
theorem cell11_meet : iter 24 5257195282 = iter 24 47314757537 := by
  decide +kernel
/-- Cell 12 at j = 2228: u = 7331 + 2228*8192 = 18259107, B = 10517245714, arrivals 65/192. -/
theorem cell12_arrivals :
    iter 65 10517245714 = 1 ∧ iter 192 94655211425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10517245714 ↔ P 94655211425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10517245714 ≠ iter k 94655211425 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2228: u = 3235 + 2228*16384 = 36506787, B = 21027909394, arrivals 120/120. -/
theorem cell13_arrivals :
    iter 120 21027909394 = 1 ∧ iter 120 189251184545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21027909394 ↔ P 189251184545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 97, value 3530. -/
theorem cell13_meet : iter 97 21027909394 = iter 97 189251184545 := by
  decide +kernel
/-- Cell 14 at j = 2228: u = 11427 + 2228*32768 = 73018531, B = 42058673938, arrivals 121/121. -/
theorem cell14_arrivals :
    iter 121 42058673938 = 1 ∧ iter 121 378528065441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42058673938 ↔ P 378528065441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 104, value 497. -/
theorem cell14_meet : iter 104 42058673938 = iter 104 378528065441 := by
  decide +kernel
/-- Cell 16 at j = 2228: u = 27811 + 2228*131072 = 292056227, B = 168224386834, arrivals 215/215. -/
theorem cell16_arrivals :
    iter 215 168224386834 = 1 ∧ iter 215 1514019481505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168224386834 ↔ P 1514019481505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 49, value 28132481. -/
theorem cell16_meet : iter 49 168224386834 = iter 49 1514019481505 := by
  decide +kernel
/-- Cell 17 at j = 2228: u = 224419 + 2228*262144 = 584281251, B = 336546000658, arrivals 94/243. -/
theorem cell17_arrivals :
    iter 94 336546000658 = 1 ∧ iter 243 3028914005921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336546000658 ↔ P 3028914005921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 336546000658 ≠ iter k 3028914005921 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2228: u = 93347 + 2228*524288 = 1168207011, B = 672887238418, arrivals 171/171. -/
theorem cell18_arrivals :
    iter 171 672887238418 = 1 ∧ iter 171 6055985145761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 672887238418 ↔ P 6055985145761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 60, value 13351736. -/
theorem cell18_meet : iter 60 672887238418 = iter 60 6055985145761 := by
  decide +kernel
/-- Cell 28 at j = 2228: u = 409824419 + 2228*452984832 = 1009660030115, B = 581564177346322, arrivals 276/260. -/
theorem cell28_arrivals :
    iter 276 581564177346322 = 1 ∧ iter 260 5234077596116897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581564177346322 ↔ P 5234077596116897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 275, value 2. -/
theorem cell28_meet : iter 275 581564177346322 = iter 275 5234077596116897 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2228: [0, 5, 8, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2566738 ≠ iter k 23100641 ∧
    iter k 82134802 ≠ iter k 739213217 ∧
    iter k 657305362 ≠ iter k 5915748257 ∧
    iter k 2628349714 ≠ iter k 23655147425 ∧
    iter k 10517245714 ≠ iter k 94655211425 ∧
    iter k 336546000658 ≠ iter k 3028914005921 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2228
