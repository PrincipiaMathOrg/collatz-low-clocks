set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2137.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2137, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2137 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2137.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2137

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










/-- Cell 0 at j = 2137: u = 0 + 2137*2 = 4274, B = 2461906, arrivals 115/96. -/
theorem cell0_arrivals :
    iter 115 2461906 = 1 ∧ iter 96 22157153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2461906 ↔ P 22157153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2461906 ≠ iter k 22157153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2137: u = 1 + 2137*4 = 8549, B = 4924306, arrivals 135/135. -/
theorem cell1_arrivals :
    iter 135 4924306 = 1 ∧ iter 135 44318753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4924306 ↔ P 44318753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 69, value 47. -/
theorem cell1_meet : iter 69 4924306 = iter 69 44318753 := by
  decide +kernel
/-- Cell 2 at j = 2137: u = 7 + 2137*8 = 17103, B = 9851410, arrivals 109/109. -/
theorem cell2_arrivals :
    iter 109 9851410 = 1 ∧ iter 109 88662689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9851410 ↔ P 88662689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 39, value 20828. -/
theorem cell2_meet : iter 39 9851410 = iter 39 88662689 := by
  decide +kernel
/-- Cell 3 at j = 2137: u = 11 + 2137*16 = 34203, B = 19701010, arrivals 202/202. -/
theorem cell3_arrivals :
    iter 202 19701010 = 1 ∧ iter 202 177309089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19701010 ↔ P 177309089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 4212380. -/
theorem cell3_meet : iter 26 19701010 = iter 26 177309089 := by
  decide +kernel
/-- Cell 4 at j = 2137: u = 19 + 2137*32 = 68403, B = 39400210, arrivals 138/146. -/
theorem cell4_arrivals :
    iter 138 39400210 = 1 ∧ iter 146 354601889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39400210 ↔ P 354601889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 39400210 = iter 145 354601889 := by
  decide +kernel
/-- Cell 5 at j = 2137: u = 3 + 2137*64 = 136771, B = 78780178, arrivals 177/158. -/
theorem cell5_arrivals :
    iter 177 78780178 = 1 ∧ iter 158 709021601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78780178 ↔ P 709021601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 78780178 ≠ iter k 709021601 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2137: u = 99 + 2137*128 = 273635, B = 157613842, arrivals 116/140. -/
theorem cell6_arrivals :
    iter 116 157613842 = 1 ∧ iter 140 1418524577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157613842 ↔ P 1418524577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 139, value 2. -/
theorem cell6_meet : iter 139 157613842 = iter 139 1418524577 := by
  decide +kernel
/-- Cell 7 at j = 2137: u = 35 + 2137*256 = 547107, B = 315133714, arrivals 206/206. -/
theorem cell7_arrivals :
    iter 206 315133714 = 1 ∧ iter 206 2836203425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315133714 ↔ P 2836203425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 47323433. -/
theorem cell7_meet : iter 17 315133714 = iter 17 2836203425 := by
  decide +kernel
/-- Cell 8 at j = 2137: u = 419 + 2137*512 = 1094563, B = 630468370, arrivals 150/142. -/
theorem cell8_arrivals :
    iter 150 630468370 = 1 ∧ iter 142 5674215329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630468370 ↔ P 5674215329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 149, value 2. -/
theorem cell8_meet : iter 149 630468370 = iter 149 5674215329 := by
  decide +kernel
/-- Cell 9 at j = 2137: u = 675 + 2137*1024 = 2188963, B = 1260842770, arrivals 151/143. -/
theorem cell9_arrivals :
    iter 151 1260842770 = 1 ∧ iter 143 11347584929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1260842770 ↔ P 11347584929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 150, value 2. -/
theorem cell9_meet : iter 150 1260842770 = iter 150 11347584929 := by
  decide +kernel
/-- Cell 10 at j = 2137: u = 163 + 2137*2048 = 4376739, B = 2521001746, arrivals 120/163. -/
theorem cell10_arrivals :
    iter 120 2521001746 = 1 ∧ iter 163 22689015713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2521001746 ↔ P 22689015713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2521001746 ≠ iter k 22689015713 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2137: u = 1187 + 2137*4096 = 8754339, B = 5042499346, arrivals 164/164. -/
theorem cell11_arrivals :
    iter 164 5042499346 = 1 ∧ iter 164 45382494113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5042499346 ↔ P 45382494113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 179693984. -/
theorem cell11_meet : iter 27 5042499346 = iter 27 45382494113 := by
  decide +kernel
/-- Cell 12 at j = 2137: u = 7331 + 2137*8192 = 17513635, B = 10087853842, arrivals 146/122. -/
theorem cell12_arrivals :
    iter 146 10087853842 = 1 ∧ iter 122 90790684577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10087853842 ↔ P 90790684577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 145, value 2. -/
theorem cell12_meet : iter 145 10087853842 = iter 145 90790684577 := by
  decide +kernel
/-- Cell 13 at j = 2137: u = 3235 + 2137*16384 = 35015843, B = 20169125650, arrivals 212/128. -/
theorem cell13_arrivals :
    iter 212 20169125650 = 1 ∧ iter 128 181522130849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20169125650 ↔ P 181522130849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 211, value 2. -/
theorem cell13_meet : iter 211 20169125650 = iter 211 181522130849 := by
  decide +kernel
/-- Cell 14 at j = 2137: u = 11427 + 2137*32768 = 70036643, B = 40341106450, arrivals 156/224. -/
theorem cell14_arrivals :
    iter 156 40341106450 = 1 ∧ iter 224 363069958049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40341106450 ↔ P 363069958049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 223, value 2. -/
theorem cell14_meet : iter 223 40341106450 = iter 223 363069958049 := by
  decide +kernel
/-- Cell 16 at j = 2137: u = 27811 + 2137*131072 = 280128675, B = 161354116882, arrivals 142/169. -/
theorem cell16_arrivals :
    iter 142 161354116882 = 1 ∧ iter 169 1452187051937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161354116882 ↔ P 1452187051937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 161354116882 ≠ iter k 1452187051937 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2137: u = 224419 + 2137*262144 = 560426147, B = 322805460754, arrivals 170/197. -/
theorem cell17_arrivals :
    iter 170 322805460754 = 1 ∧ iter 197 2905249146785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322805460754 ↔ P 2905249146785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 322805460754 ≠ iter k 2905249146785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2137: u = 93347 + 2137*524288 = 1120496803, B = 645406158610, arrivals 217/163. -/
theorem cell18_arrivals :
    iter 217 645406158610 = 1 ∧ iter 163 5808655427489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 645406158610 ↔ P 5808655427489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 216, value 2. -/
theorem cell18_meet : iter 216 645406158610 = iter 216 5808655427489 := by
  decide +kernel
/-- Cell 28 at j = 2137: u = 409824419 + 2137*452984832 = 968438410403, B = 557820524392210, arrivals 168/168. -/
theorem cell28_arrivals :
    iter 168 557820524392210 = 1 ∧ iter 168 5020384719529889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557820524392210 ↔ P 5020384719529889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 116475200444. -/
theorem cell28_meet : iter 36 557820524392210 = iter 36 5020384719529889 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2137: [0, 5, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2461906 ≠ iter k 22157153 ∧
    iter k 78780178 ≠ iter k 709021601 ∧
    iter k 2521001746 ≠ iter k 22689015713 ∧
    iter k 161354116882 ≠ iter k 1452187051937 ∧
    iter k 322805460754 ≠ iter k 2905249146785 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2137
