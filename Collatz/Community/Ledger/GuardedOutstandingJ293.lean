set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 293.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 293, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 293 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 293.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ293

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










/-- Cell 0 at j = 293: u = 0 + 293*2 = 586, B = 337618, arrivals 58/58. -/
theorem cell0_arrivals :
    iter 58 337618 = 1 ∧ iter 58 3038561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337618 ↔ P 3038561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 51, value 128. -/
theorem cell0_meet : iter 51 337618 = iter 51 3038561 := by
  decide +kernel
/-- Cell 1 at j = 293: u = 1 + 293*4 = 1173, B = 675730, arrivals 75/148. -/
theorem cell1_arrivals :
    iter 75 675730 = 1 ∧ iter 148 6081569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675730 ↔ P 6081569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 675730 ≠ iter k 6081569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 293: u = 7 + 293*8 = 2351, B = 1354258, arrivals 160/149. -/
theorem cell2_arrivals :
    iter 160 1354258 = 1 ∧ iter 149 12188321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1354258 ↔ P 12188321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1354258 ≠ iter k 12188321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 293: u = 11 + 293*16 = 4699, B = 2706706, arrivals 150/112. -/
theorem cell3_arrivals :
    iter 150 2706706 = 1 ∧ iter 112 24360353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2706706 ↔ P 24360353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 2706706 = iter 149 24360353 := by
  decide +kernel
/-- Cell 4 at j = 293: u = 19 + 293*32 = 9395, B = 5411602, arrivals 94/94. -/
theorem cell4_arrivals :
    iter 94 5411602 = 1 ∧ iter 94 48704417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5411602 ↔ P 48704417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 549164. -/
theorem cell4_meet : iter 35 5411602 = iter 35 48704417 := by
  decide +kernel
/-- Cell 5 at j = 293: u = 3 + 293*64 = 18755, B = 10802962, arrivals 114/125. -/
theorem cell5_arrivals :
    iter 114 10802962 = 1 ∧ iter 125 97226657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10802962 ↔ P 97226657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 10802962 ≠ iter k 97226657 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 293: u = 99 + 293*128 = 37603, B = 21659410, arrivals 199/199. -/
theorem cell6_arrivals :
    iter 199 21659410 = 1 ∧ iter 199 194934689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21659410 ↔ P 194934689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 4116548. -/
theorem cell6_meet : iter 23 21659410 = iter 23 194934689 := by
  decide +kernel
/-- Cell 7 at j = 293: u = 35 + 293*256 = 75043, B = 43224850, arrivals 97/154. -/
theorem cell7_arrivals :
    iter 97 43224850 = 1 ∧ iter 154 389023649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43224850 ↔ P 389023649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 43224850 ≠ iter k 389023649 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 293: u = 419 + 293*512 = 150435, B = 86650642, arrivals 66/66. -/
theorem cell8_arrivals :
    iter 66 86650642 = 1 ∧ iter 66 779855777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86650642 ↔ P 779855777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 2744777. -/
theorem cell8_meet : iter 24 86650642 = iter 24 779855777 := by
  decide +kernel
/-- Cell 9 at j = 293: u = 675 + 293*1024 = 300707, B = 173207314, arrivals 118/151. -/
theorem cell9_arrivals :
    iter 118 173207314 = 1 ∧ iter 151 1558865825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173207314 ↔ P 1558865825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 173207314 ≠ iter k 1558865825 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 293: u = 163 + 293*2048 = 600227, B = 345730834, arrivals 100/100. -/
theorem cell10_arrivals :
    iter 100 345730834 = 1 ∧ iter 100 3111577505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345730834 ↔ P 3111577505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 66, value 26048. -/
theorem cell10_meet : iter 66 345730834 = iter 66 3111577505 := by
  decide +kernel
/-- Cell 11 at j = 293: u = 1187 + 293*4096 = 1201315, B = 691957522, arrivals 158/139. -/
theorem cell11_arrivals :
    iter 158 691957522 = 1 ∧ iter 139 6227617697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691957522 ↔ P 6227617697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 691957522 ≠ iter k 6227617697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 293: u = 7331 + 293*8192 = 2407587, B = 1386770194, arrivals 159/178. -/
theorem cell12_arrivals :
    iter 159 1386770194 = 1 ∧ iter 178 12480931745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1386770194 ↔ P 12480931745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1386770194 ≠ iter k 12480931745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 293: u = 3235 + 293*16384 = 4803747, B = 2766958354, arrivals 122/122. -/
theorem cell13_arrivals :
    iter 122 2766958354 = 1 ∧ iter 122 24902625185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2766958354 ↔ P 24902625185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 106, value 74. -/
theorem cell13_meet : iter 106 2766958354 = iter 106 24902625185 := by
  decide +kernel
/-- Cell 14 at j = 293: u = 11427 + 293*32768 = 9612451, B = 5536771858, arrivals 123/123. -/
theorem cell14_arrivals :
    iter 123 5536771858 = 1 ∧ iter 123 49830946721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5536771858 ↔ P 49830946721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 39, value 11705519. -/
theorem cell14_meet : iter 39 5536771858 = iter 39 49830946721 := by
  decide +kernel
/-- Cell 16 at j = 293: u = 27811 + 293*131072 = 38431907, B = 22136778514, arrivals 74/174. -/
theorem cell16_arrivals :
    iter 74 22136778514 = 1 ∧ iter 174 199231006625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22136778514 ↔ P 199231006625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 22136778514 = iter 173 199231006625 := by
  decide +kernel
/-- Cell 17 at j = 293: u = 224419 + 293*262144 = 77032611, B = 44370784018, arrivals 183/145. -/
theorem cell17_arrivals :
    iter 183 44370784018 = 1 ∧ iter 145 399337056161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44370784018 ↔ P 399337056161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 44370784018 = iter 182 399337056161 := by
  decide +kernel
/-- Cell 18 at j = 293: u = 93347 + 293*524288 = 153709731, B = 88536805138, arrivals 184/249. -/
theorem cell18_arrivals :
    iter 184 88536805138 = 1 ∧ iter 249 796831246241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88536805138 ↔ P 796831246241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 88536805138 ≠ iter k 796831246241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 293: u = 409824419 + 293*452984832 = 133134380195, B = 76685402992402, arrivals 170/235. -/
theorem cell28_arrivals :
    iter 170 76685402992402 = 1 ∧ iter 235 690168626931617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76685402992402 ↔ P 690168626931617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 76685402992402 ≠ iter k 690168626931617 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 293: [1, 2, 5, 7, 9, 11, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 675730 ≠ iter k 6081569 ∧
    iter k 1354258 ≠ iter k 12188321 ∧
    iter k 10802962 ≠ iter k 97226657 ∧
    iter k 43224850 ≠ iter k 389023649 ∧
    iter k 173207314 ≠ iter k 1558865825 ∧
    iter k 691957522 ≠ iter k 6227617697 ∧
    iter k 1386770194 ≠ iter k 12480931745 ∧
    iter k 88536805138 ≠ iter k 796831246241 ∧
    iter k 76685402992402 ≠ iter k 690168626931617 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ293
