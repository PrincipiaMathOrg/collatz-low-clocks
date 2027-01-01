set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4052.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4052, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4052 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4052.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4052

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










/-- Cell 0 at j = 4052: u = 0 + 4052*2 = 8104, B = 4667986, arrivals 81/81. -/
theorem cell0_arrivals :
    iter 81 4667986 = 1 ∧ iter 81 42011873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4667986 ↔ P 42011873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 355277. -/
theorem cell0_meet : iter 37 4667986 = iter 37 42011873 := by
  decide +kernel
/-- Cell 1 at j = 4052: u = 1 + 4052*4 = 16209, B = 9336466, arrivals 128/136. -/
theorem cell1_arrivals :
    iter 128 9336466 = 1 ∧ iter 136 84028193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9336466 ↔ P 84028193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 9336466 = iter 135 84028193 := by
  decide +kernel
/-- Cell 2 at j = 4052: u = 7 + 4052*8 = 32423, B = 18675730, arrivals 91/91. -/
theorem cell2_arrivals :
    iter 91 18675730 = 1 ∧ iter 91 168081569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18675730 ↔ P 168081569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 315866. -/
theorem cell2_meet : iter 36 18675730 = iter 36 168081569 := by
  decide +kernel
/-- Cell 3 at j = 4052: u = 11 + 4052*16 = 64843, B = 37349650, arrivals 176/176. -/
theorem cell3_arrivals :
    iter 176 37349650 = 1 ∧ iter 176 336146849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37349650 ↔ P 336146849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 5989448. -/
theorem cell3_meet : iter 28 37349650 = iter 28 336146849 := by
  decide +kernel
/-- Cell 4 at j = 4052: u = 19 + 4052*32 = 129683, B = 74697490, arrivals 131/177. -/
theorem cell4_arrivals :
    iter 131 74697490 = 1 ∧ iter 177 672277409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74697490 ↔ P 672277409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 74697490 = iter 176 672277409 := by
  decide +kernel
/-- Cell 5 at j = 4052: u = 3 + 4052*64 = 259331, B = 149374738, arrivals 124/170. -/
theorem cell5_arrivals :
    iter 124 149374738 = 1 ∧ iter 170 1344372641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149374738 ↔ P 1344372641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 149374738 = iter 169 1344372641 := by
  decide +kernel
/-- Cell 6 at j = 4052: u = 99 + 4052*128 = 518755, B = 298802962, arrivals 133/320. -/
theorem cell6_arrivals :
    iter 133 298802962 = 1 ∧ iter 320 2689226657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298802962 ↔ P 2689226657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 298802962 ≠ iter k 2689226657 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4052: u = 35 + 4052*256 = 1037347, B = 597511954, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 597511954 = 1 ∧ iter 134 5377607585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597511954 ↔ P 5377607585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59818664. -/
theorem cell7_meet : iter 16 597511954 = iter 16 5377607585 := by
  decide +kernel
/-- Cell 8 at j = 4052: u = 419 + 4052*512 = 2075043, B = 1195224850, arrivals 127/143. -/
theorem cell8_arrivals :
    iter 127 1195224850 = 1 ∧ iter 143 10757023649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1195224850 ↔ P 10757023649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 142, value 2. -/
theorem cell8_meet : iter 142 1195224850 = iter 142 10757023649 := by
  decide +kernel
/-- Cell 9 at j = 4052: u = 675 + 4052*1024 = 4149923, B = 2390355730, arrivals 136/196. -/
theorem cell9_arrivals :
    iter 136 2390355730 = 1 ∧ iter 196 21513201569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2390355730 ↔ P 21513201569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 195, value 2. -/
theorem cell9_meet : iter 195 2390355730 = iter 195 21513201569 := by
  decide +kernel
/-- Cell 10 at j = 4052: u = 163 + 4052*2048 = 8298659, B = 4780027666, arrivals 99/194. -/
theorem cell10_arrivals :
    iter 99 4780027666 = 1 ∧ iter 194 43020248993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4780027666 ↔ P 43020248993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4780027666 ≠ iter k 43020248993 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4052: u = 1187 + 4052*4096 = 16598179, B = 9560551186, arrivals 146/138. -/
theorem cell11_arrivals :
    iter 146 9560551186 = 1 ∧ iter 138 86044960673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9560551186 ↔ P 86044960673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 145, value 2. -/
theorem cell11_meet : iter 145 9560551186 = iter 145 86044960673 := by
  decide +kernel
/-- Cell 12 at j = 4052: u = 7331 + 4052*8192 = 33201315, B = 19123957522, arrivals 101/223. -/
theorem cell12_arrivals :
    iter 101 19123957522 = 1 ∧ iter 223 172115617697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19123957522 ↔ P 172115617697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 222, value 2. -/
theorem cell12_meet : iter 222 19123957522 = iter 222 172115617697 := by
  decide +kernel
/-- Cell 13 at j = 4052: u = 3235 + 4052*16384 = 66391203, B = 38241333010, arrivals 197/205. -/
theorem cell13_arrivals :
    iter 197 38241333010 = 1 ∧ iter 205 344171997089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38241333010 ↔ P 344171997089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 38241333010 = iter 204 344171997089 := by
  decide +kernel
/-- Cell 14 at j = 4052: u = 11427 + 4052*32768 = 132787363, B = 76485521170, arrivals 187/141. -/
theorem cell14_arrivals :
    iter 187 76485521170 = 1 ∧ iter 141 688369690529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76485521170 ↔ P 688369690529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 2. -/
theorem cell14_meet : iter 186 76485521170 = iter 186 688369690529 := by
  decide +kernel
/-- Cell 16 at j = 4052: u = 27811 + 4052*131072 = 531131555, B = 305931775762, arrivals 143/189. -/
theorem cell16_arrivals :
    iter 143 305931775762 = 1 ∧ iter 189 2753385981857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305931775762 ↔ P 2753385981857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 188, value 2. -/
theorem cell16_meet : iter 188 305931775762 = iter 188 2753385981857 := by
  decide +kernel
/-- Cell 17 at j = 4052: u = 224419 + 4052*262144 = 1062431907, B = 611960778514, arrivals 106/190. -/
theorem cell17_arrivals :
    iter 106 611960778514 = 1 ∧ iter 190 5507647006625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611960778514 ↔ P 5507647006625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 189, value 2. -/
theorem cell17_meet : iter 189 611960778514 = iter 189 5507647006625 := by
  decide +kernel
/-- Cell 18 at j = 4052: u = 93347 + 4052*524288 = 2124508323, B = 1223716794130, arrivals 99/221. -/
theorem cell18_arrivals :
    iter 99 1223716794130 = 1 ∧ iter 221 11013451147169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1223716794130 ↔ P 11013451147169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 1223716794130 = iter 220 11013451147169 := by
  decide +kernel
/-- Cell 28 at j = 4052: u = 409824419 + 4052*452984832 = 1835904363683, B = 1057480913481490, arrivals 253/253. -/
theorem cell28_arrivals :
    iter 253 1057480913481490 = 1 ∧ iter 253 9517328221333409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057480913481490 ↔ P 9517328221333409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 265266781193. -/
theorem cell28_meet : iter 50 1057480913481490 = iter 50 9517328221333409 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 4052: [6, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 298802962 ≠ iter k 2689226657 ∧
    iter k 4780027666 ≠ iter k 43020248993 :=
  ⟨cell6_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ4052
