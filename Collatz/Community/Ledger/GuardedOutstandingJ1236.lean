set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1236.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1236, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1236 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1236.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1236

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










/-- Cell 0 at j = 1236: u = 0 + 1236*2 = 2472, B = 1423954, arrivals 103/157. -/
theorem cell0_arrivals :
    iter 103 1423954 = 1 ∧ iter 157 12815585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1423954 ↔ P 12815585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 1423954 = iter 156 12815585 := by
  decide +kernel
/-- Cell 1 at j = 1236: u = 1 + 1236*4 = 4945, B = 2848402, arrivals 85/69. -/
theorem cell1_arrivals :
    iter 85 2848402 = 1 ∧ iter 69 25635617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2848402 ↔ P 25635617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 84, value 2. -/
theorem cell1_meet : iter 84 2848402 = iter 84 25635617 := by
  decide +kernel
/-- Cell 2 at j = 1236: u = 7 + 1236*8 = 9895, B = 5699602, arrivals 56/159. -/
theorem cell2_arrivals :
    iter 56 5699602 = 1 ∧ iter 159 51296417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5699602 ↔ P 51296417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5699602 ≠ iter k 51296417 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1236: u = 11 + 1236*16 = 19787, B = 11397394, arrivals 103/103. -/
theorem cell3_arrivals :
    iter 103 11397394 = 1 ∧ iter 103 102576545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11397394 ↔ P 102576545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 1444112. -/
theorem cell3_meet : iter 22 11397394 = iter 22 102576545 := by
  decide +kernel
/-- Cell 4 at j = 1236: u = 19 + 1236*32 = 39571, B = 22792978, arrivals 58/142. -/
theorem cell4_arrivals :
    iter 58 22792978 = 1 ∧ iter 142 205136801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22792978 ↔ P 205136801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 22792978 = iter 141 205136801 := by
  decide +kernel
/-- Cell 5 at j = 1236: u = 3 + 1236*64 = 79107, B = 45565714, arrivals 162/162. -/
theorem cell5_arrivals :
    iter 162 45565714 = 1 ∧ iter 162 410091425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45565714 ↔ P 410091425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 96, value 47. -/
theorem cell5_meet : iter 96 45565714 = iter 96 410091425 := by
  decide +kernel
/-- Cell 6 at j = 1236: u = 99 + 1236*128 = 158307, B = 91184914, arrivals 60/163. -/
theorem cell6_arrivals :
    iter 60 91184914 = 1 ∧ iter 163 820664225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91184914 ↔ P 820664225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 91184914 ≠ iter k 820664225 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1236: u = 35 + 1236*256 = 316451, B = 182275858, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 182275858 = 1 ∧ iter 164 1640482721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182275858 ↔ P 1640482721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18248168. -/
theorem cell7_meet : iter 16 182275858 = iter 16 1640482721 := by
  decide +kernel
/-- Cell 8 at j = 1236: u = 419 + 1236*512 = 633251, B = 364752658, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 364752658 = 1 ∧ iter 108 3282773921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364752658 ↔ P 3282773921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 59, value 4826. -/
theorem cell8_meet : iter 59 364752658 = iter 59 3282773921 := by
  decide +kernel
/-- Cell 9 at j = 1236: u = 675 + 1236*1024 = 1266339, B = 729411346, arrivals 193/193. -/
theorem cell9_arrivals :
    iter 193 729411346 = 1 ∧ iter 193 6564702113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 729411346 ↔ P 6564702113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 67, value 27479. -/
theorem cell9_meet : iter 67 729411346 = iter 67 6564702113 := by
  decide +kernel
/-- Cell 10 at j = 1236: u = 163 + 1236*2048 = 2531491, B = 1458138898, arrivals 78/194. -/
theorem cell10_arrivals :
    iter 78 1458138898 = 1 ∧ iter 194 13123250081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1458138898 ↔ P 13123250081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 1458138898 = iter 193 13123250081 := by
  decide +kernel
/-- Cell 11 at j = 1236: u = 1187 + 1236*4096 = 5063843, B = 2916773650, arrivals 160/79. -/
theorem cell11_arrivals :
    iter 160 2916773650 = 1 ∧ iter 79 26250962849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2916773650 ↔ P 26250962849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2916773650 ≠ iter k 26250962849 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1236: u = 7331 + 1236*8192 = 10132643, B = 5836402450, arrivals 66/164. -/
theorem cell12_arrivals :
    iter 66 5836402450 = 1 ∧ iter 164 52527622049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5836402450 ↔ P 52527622049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 5836402450 = iter 163 52527622049 := by
  decide +kernel
/-- Cell 13 at j = 1236: u = 3235 + 1236*16384 = 20253859, B = 11666222866, arrivals 235/292. -/
theorem cell13_arrivals :
    iter 235 11666222866 = 1 ∧ iter 292 104996005793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11666222866 ↔ P 104996005793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11666222866 ≠ iter k 104996005793 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1236: u = 11427 + 1236*32768 = 40512675, B = 23335300882, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 23335300882 = 1 ∧ iter 182 210017707937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23335300882 ↔ P 210017707937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 114, value 47630. -/
theorem cell14_meet : iter 114 23335300882 = iter 114 210017707937 := by
  decide +kernel
/-- Cell 16 at j = 1236: u = 27811 + 1236*131072 = 162032803, B = 93330894610, arrivals 295/295. -/
theorem cell16_arrivals :
    iter 295 93330894610 = 1 ∧ iter 295 839978051489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93330894610 ↔ P 839978051489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 109, value 6095810. -/
theorem cell16_meet : iter 109 93330894610 = iter 109 839978051489 := by
  decide +kernel
/-- Cell 17 at j = 1236: u = 224419 + 1236*262144 = 324234403, B = 186759016210, arrivals 201/201. -/
theorem cell17_arrivals :
    iter 201 186759016210 = 1 ∧ iter 201 1680831145889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186759016210 ↔ P 1680831145889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 146, value 3827. -/
theorem cell17_meet : iter 146 186759016210 = iter 146 1680831145889 := by
  decide +kernel
/-- Cell 18 at j = 1236: u = 93347 + 1236*524288 = 648113315, B = 373313269522, arrivals 175/170. -/
theorem cell18_arrivals :
    iter 175 373313269522 = 1 ∧ iter 170 3359819425697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373313269522 ↔ P 3359819425697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 373313269522 ≠ iter k 3359819425697 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1236: u = 409824419 + 1236*452984832 = 560299076771, B = 322732268220178, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 322732268220178 = 1 ∧ iter 175 2904590413981601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322732268220178 ↔ P 2904590413981601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 161, value 605. -/
theorem cell28_meet : iter 161 322732268220178 = iter 161 2904590413981601 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1236: [2, 6, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5699602 ≠ iter k 51296417 ∧
    iter k 91184914 ≠ iter k 820664225 ∧
    iter k 2916773650 ≠ iter k 26250962849 ∧
    iter k 11666222866 ≠ iter k 104996005793 ∧
    iter k 373313269522 ≠ iter k 3359819425697 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1236
