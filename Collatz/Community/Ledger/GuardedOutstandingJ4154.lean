set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4154.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4154, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4154 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4154.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4154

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










/-- Cell 0 at j = 4154: u = 0 + 4154*2 = 8308, B = 4785490, arrivals 135/127. -/
theorem cell0_arrivals :
    iter 135 4785490 = 1 ∧ iter 127 43069409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4785490 ↔ P 43069409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 4785490 = iter 134 43069409 := by
  decide +kernel
/-- Cell 1 at j = 4154: u = 1 + 4154*4 = 16617, B = 9571474, arrivals 101/155. -/
theorem cell1_arrivals :
    iter 101 9571474 = 1 ∧ iter 155 86143265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9571474 ↔ P 86143265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 9571474 = iter 154 86143265 := by
  decide +kernel
/-- Cell 2 at j = 4154: u = 7 + 4154*8 = 33239, B = 19145746, arrivals 99/102. -/
theorem cell2_arrivals :
    iter 99 19145746 = 1 ∧ iter 102 172311713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19145746 ↔ P 172311713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19145746 ≠ iter k 172311713 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4154: u = 11 + 4154*16 = 66475, B = 38289682, arrivals 157/222. -/
theorem cell3_arrivals :
    iter 157 38289682 = 1 ∧ iter 222 344607137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38289682 ↔ P 344607137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38289682 ≠ iter k 344607137 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4154: u = 19 + 4154*32 = 132947, B = 76577554, arrivals 93/131. -/
theorem cell4_arrivals :
    iter 93 76577554 = 1 ∧ iter 131 689197985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76577554 ↔ P 689197985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 76577554 = iter 130 689197985 := by
  decide +kernel
/-- Cell 5 at j = 4154: u = 3 + 4154*64 = 265859, B = 153134866, arrivals 132/216. -/
theorem cell5_arrivals :
    iter 132 153134866 = 1 ∧ iter 216 1378213793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153134866 ↔ P 1378213793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 215, value 2. -/
theorem cell5_meet : iter 215 153134866 = iter 215 1378213793 := by
  decide +kernel
/-- Cell 6 at j = 4154: u = 99 + 4154*128 = 531811, B = 306323218, arrivals 171/179. -/
theorem cell6_arrivals :
    iter 171 306323218 = 1 ∧ iter 179 2756908961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306323218 ↔ P 2756908961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 2. -/
theorem cell6_meet : iter 178 306323218 = iter 178 2756908961 := by
  decide +kernel
/-- Cell 7 at j = 4154: u = 35 + 4154*256 = 1063459, B = 612552466, arrivals 180/180. -/
theorem cell7_arrivals :
    iter 180 612552466 = 1 ∧ iter 180 5512972193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612552466 ↔ P 5512972193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 39, value 3885068. -/
theorem cell7_meet : iter 39 612552466 = iter 39 5512972193 := by
  decide +kernel
/-- Cell 8 at j = 4154: u = 419 + 4154*512 = 2127267, B = 1225305874, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 1225305874 = 1 ∧ iter 173 11027752865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1225305874 ↔ P 11027752865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 46, value 44260607. -/
theorem cell8_meet : iter 46 1225305874 = iter 46 11027752865 := by
  decide +kernel
/-- Cell 9 at j = 4154: u = 675 + 4154*1024 = 4254371, B = 2450517778, arrivals 182/228. -/
theorem cell9_arrivals :
    iter 182 2450517778 = 1 ∧ iter 228 22054660001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2450517778 ↔ P 22054660001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 227, value 2. -/
theorem cell9_meet : iter 227 2450517778 = iter 227 22054660001 := by
  decide +kernel
/-- Cell 10 at j = 4154: u = 163 + 4154*2048 = 8507555, B = 4900351762, arrivals 202/145. -/
theorem cell10_arrivals :
    iter 202 4900351762 = 1 ∧ iter 145 44103165857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4900351762 ↔ P 44103165857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4900351762 ≠ iter k 44103165857 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4154: u = 1187 + 4154*4096 = 17015971, B = 9801199378, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 9801199378 = 1 ∧ iter 184 88210794401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9801199378 ↔ P 88210794401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 174637262. -/
theorem cell11_meet : iter 28 9801199378 = iter 28 88210794401 := by
  decide +kernel
/-- Cell 12 at j = 4154: u = 7331 + 4154*8192 = 34036899, B = 19605253906, arrivals 223/177. -/
theorem cell12_arrivals :
    iter 223 19605253906 = 1 ∧ iter 177 176447285153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19605253906 ↔ P 176447285153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 222, value 2. -/
theorem cell12_meet : iter 222 19605253906 = iter 222 176447285153 := by
  decide +kernel
/-- Cell 13 at j = 4154: u = 3235 + 4154*16384 = 68062371, B = 39203925778, arrivals 148/148. -/
theorem cell13_arrivals :
    iter 148 39203925778 = 1 ∧ iter 148 352835332001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39203925778 ↔ P 352835332001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 111, value 7904. -/
theorem cell13_meet : iter 111 39203925778 = iter 111 352835332001 := by
  decide +kernel
/-- Cell 14 at j = 4154: u = 11427 + 4154*32768 = 136129699, B = 78410706706, arrivals 149/233. -/
theorem cell14_arrivals :
    iter 149 78410706706 = 1 ∧ iter 233 705696360353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78410706706 ↔ P 705696360353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 232, value 2. -/
theorem cell14_meet : iter 232 78410706706 = iter 232 705696360353 := by
  decide +kernel
/-- Cell 16 at j = 4154: u = 27811 + 4154*131072 = 544500899, B = 313632517906, arrivals 170/189. -/
theorem cell16_arrivals :
    iter 170 313632517906 = 1 ∧ iter 189 2822692661153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313632517906 ↔ P 2822692661153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 313632517906 ≠ iter k 2822692661153 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4154: u = 224419 + 4154*262144 = 1089170595, B = 627362262802, arrivals 117/190. -/
theorem cell17_arrivals :
    iter 117 627362262802 = 1 ∧ iter 190 5646260365217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627362262802 ↔ P 5646260365217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 627362262802 ≠ iter k 5646260365217 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4154: u = 93347 + 4154*524288 = 2177985699, B = 1254519762706, arrivals 199/199. -/
theorem cell18_arrivals :
    iter 199 1254519762706 = 1 ∧ iter 199 11290677864353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1254519762706 ↔ P 11290677864353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 279727598. -/
theorem cell18_meet : iter 47 1254519762706 = iter 47 11290677864353 := by
  decide +kernel
/-- Cell 28 at j = 4154: u = 409824419 + 4154*452984832 = 1882108816547, B = 1084094678331154, arrivals 123/242. -/
theorem cell28_arrivals :
    iter 123 1084094678331154 = 1 ∧ iter 242 9756852104980385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084094678331154 ↔ P 9756852104980385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1084094678331154 ≠ iter k 9756852104980385 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 4154: [2, 3, 10, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19145746 ≠ iter k 172311713 ∧
    iter k 38289682 ≠ iter k 344607137 ∧
    iter k 4900351762 ≠ iter k 44103165857 ∧
    iter k 313632517906 ≠ iter k 2822692661153 ∧
    iter k 627362262802 ≠ iter k 5646260365217 ∧
    iter k 1084094678331154 ≠ iter k 9756852104980385 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4154
