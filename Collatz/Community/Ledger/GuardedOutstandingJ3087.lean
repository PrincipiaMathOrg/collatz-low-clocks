set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3087.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3087, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3087 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3087.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3087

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










/-- Cell 0 at j = 3087: u = 0 + 3087*2 = 6174, B = 3556306, arrivals 68/98. -/
theorem cell0_arrivals :
    iter 68 3556306 = 1 ∧ iter 98 32006753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3556306 ↔ P 32006753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 97, value 2. -/
theorem cell0_meet : iter 97 3556306 = iter 97 32006753 := by
  decide +kernel
/-- Cell 1 at j = 3087: u = 1 + 3087*4 = 12349, B = 7113106, arrivals 99/145. -/
theorem cell1_arrivals :
    iter 99 7113106 = 1 ∧ iter 145 64017953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7113106 ↔ P 64017953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 7113106 = iter 144 64017953 := by
  decide +kernel
/-- Cell 2 at j = 3087: u = 7 + 3087*8 = 24703, B = 14229010, arrivals 100/100. -/
theorem cell2_arrivals :
    iter 100 14229010 = 1 ∧ iter 100 128061089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14229010 ↔ P 128061089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 35, value 1443944. -/
theorem cell2_meet : iter 35 14229010 = iter 35 128061089 := by
  decide +kernel
/-- Cell 3 at j = 3087: u = 11 + 3087*16 = 49403, B = 28456210, arrivals 101/101. -/
theorem cell3_arrivals :
    iter 101 28456210 = 1 ∧ iter 101 256105889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28456210 ↔ P 256105889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 450695. -/
theorem cell3_meet : iter 25 28456210 = iter 25 256105889 := by
  decide +kernel
/-- Cell 4 at j = 3087: u = 19 + 3087*32 = 98803, B = 56910610, arrivals 213/140. -/
theorem cell4_arrivals :
    iter 213 56910610 = 1 ∧ iter 140 512195489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56910610 ↔ P 512195489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 56910610 ≠ iter k 512195489 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3087: u = 3 + 3087*64 = 197571, B = 113800978, arrivals 73/187. -/
theorem cell5_arrivals :
    iter 73 113800978 = 1 ∧ iter 187 1024208801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113800978 ↔ P 1024208801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 113800978 = iter 186 1024208801 := by
  decide +kernel
/-- Cell 6 at j = 3087: u = 99 + 3087*128 = 395235, B = 227655442, arrivals 104/142. -/
theorem cell6_arrivals :
    iter 104 227655442 = 1 ∧ iter 142 2048898977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227655442 ↔ P 2048898977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 141, value 2. -/
theorem cell6_meet : iter 141 227655442 = iter 141 2048898977 := by
  decide +kernel
/-- Cell 7 at j = 3087: u = 35 + 3087*256 = 790307, B = 455216914, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 455216914 = 1 ∧ iter 89 4096952225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455216914 ↔ P 4096952225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 102539459. -/
theorem cell7_meet : iter 18 455216914 = iter 18 4096952225 := by
  decide +kernel
/-- Cell 8 at j = 3087: u = 419 + 3087*512 = 1580963, B = 910634770, arrivals 90/90. -/
theorem cell8_arrivals :
    iter 90 910634770 = 1 ∧ iter 90 8195712929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910634770 ↔ P 8195712929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 37, value 7700843. -/
theorem cell8_meet : iter 37 910634770 = iter 37 8195712929 := by
  decide +kernel
/-- Cell 9 at j = 3087: u = 675 + 3087*1024 = 3161763, B = 1821175570, arrivals 153/180. -/
theorem cell9_arrivals :
    iter 153 1821175570 = 1 ∧ iter 180 16390580129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1821175570 ↔ P 16390580129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1821175570 ≠ iter k 16390580129 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3087: u = 163 + 3087*2048 = 6322339, B = 3641667346, arrivals 173/192. -/
theorem cell10_arrivals :
    iter 173 3641667346 = 1 ∧ iter 192 32775006113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3641667346 ↔ P 32775006113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3641667346 ≠ iter k 32775006113 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3087: u = 1187 + 3087*4096 = 12645539, B = 7283830546, arrivals 93/155. -/
theorem cell11_arrivals :
    iter 93 7283830546 = 1 ∧ iter 155 65554474913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7283830546 ↔ P 65554474913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 7283830546 = iter 154 65554474913 := by
  decide +kernel
/-- Cell 12 at j = 3087: u = 7331 + 3087*8192 = 25296035, B = 14570516242, arrivals 164/148. -/
theorem cell12_arrivals :
    iter 164 14570516242 = 1 ∧ iter 148 131134646177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14570516242 ↔ P 131134646177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 14570516242 = iter 163 131134646177 := by
  decide +kernel
/-- Cell 13 at j = 3087: u = 3235 + 3087*16384 = 50580643, B = 29134450450, arrivals 146/130. -/
theorem cell13_arrivals :
    iter 146 29134450450 = 1 ∧ iter 130 262210054049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29134450450 ↔ P 262210054049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 2. -/
theorem cell13_meet : iter 145 29134450450 = iter 145 262210054049 := by
  decide +kernel
/-- Cell 14 at j = 3087: u = 11427 + 3087*32768 = 101166243, B = 58271756050, arrivals 131/177. -/
theorem cell14_arrivals :
    iter 131 58271756050 = 1 ∧ iter 177 524445804449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58271756050 ↔ P 524445804449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 58271756050 = iter 176 524445804449 := by
  decide +kernel
/-- Cell 16 at j = 3087: u = 27811 + 3087*131072 = 404647075, B = 233076715282, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 233076715282 = 1 ∧ iter 179 2097690437537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233076715282 ↔ P 2097690437537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 73001054. -/
theorem cell16_meet : iter 37 233076715282 = iter 37 2097690437537 := by
  decide +kernel
/-- Cell 17 at j = 3087: u = 224419 + 3087*262144 = 809462947, B = 466250657554, arrivals 245/169. -/
theorem cell17_arrivals :
    iter 245 466250657554 = 1 ∧ iter 169 4196255917985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466250657554 ↔ P 4196255917985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 244, value 2. -/
theorem cell17_meet : iter 244 466250657554 = iter 244 4196255917985 := by
  decide +kernel
/-- Cell 18 at j = 3087: u = 93347 + 3087*524288 = 1618570403, B = 932296552210, arrivals 151/184. -/
theorem cell18_arrivals :
    iter 151 932296552210 = 1 ∧ iter 184 8390668969889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 932296552210 ↔ P 8390668969889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 932296552210 ≠ iter k 8390668969889 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3087: u = 409824419 + 3087*452984832 = 1398774000803, B = 805693824462610, arrivals 159/175. -/
theorem cell28_arrivals :
    iter 159 805693824462610 = 1 ∧ iter 175 7251244420163489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805693824462610 ↔ P 7251244420163489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 174, value 2. -/
theorem cell28_meet : iter 174 805693824462610 = iter 174 7251244420163489 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3087: [4, 9, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 56910610 ≠ iter k 512195489 ∧
    iter k 1821175570 ≠ iter k 16390580129 ∧
    iter k 3641667346 ≠ iter k 32775006113 ∧
    iter k 932296552210 ≠ iter k 8390668969889 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3087
