set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2733.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2733, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2733 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2733.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2733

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










/-- Cell 0 at j = 2733: u = 0 + 2733*2 = 5466, B = 3148498, arrivals 71/71. -/
theorem cell0_arrivals :
    iter 71 3148498 = 1 ∧ iter 71 28336481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3148498 ↔ P 28336481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 21, value 88652. -/
theorem cell0_meet : iter 21 3148498 = iter 21 28336481 := by
  decide +kernel
/-- Cell 1 at j = 2733: u = 1 + 2733*4 = 10933, B = 6297490, arrivals 175/91. -/
theorem cell1_arrivals :
    iter 175 6297490 = 1 ∧ iter 91 56677409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6297490 ↔ P 56677409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 174, value 2. -/
theorem cell1_meet : iter 174 6297490 = iter 174 56677409 := by
  decide +kernel
/-- Cell 2 at j = 2733: u = 7 + 2733*8 = 21871, B = 12597778, arrivals 73/130. -/
theorem cell2_arrivals :
    iter 73 12597778 = 1 ∧ iter 130 113380001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12597778 ↔ P 113380001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12597778 ≠ iter k 113380001 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2733: u = 11 + 2733*16 = 43739, B = 25193746, arrivals 104/177. -/
theorem cell3_arrivals :
    iter 104 25193746 = 1 ∧ iter 177 226743713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25193746 ↔ P 226743713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25193746 ≠ iter k 226743713 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2733: u = 19 + 2733*32 = 87475, B = 50385682, arrivals 105/105. -/
theorem cell4_arrivals :
    iter 105 50385682 = 1 ∧ iter 105 453471137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50385682 ↔ P 453471137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 59, value 668. -/
theorem cell4_meet : iter 59 50385682 = iter 59 453471137 := by
  decide +kernel
/-- Cell 5 at j = 2733: u = 3 + 2733*64 = 174915, B = 100751122, arrivals 160/179. -/
theorem cell5_arrivals :
    iter 160 100751122 = 1 ∧ iter 179 906760097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100751122 ↔ P 906760097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 100751122 ≠ iter k 906760097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2733: u = 99 + 2733*128 = 349923, B = 201555730, arrivals 180/180. -/
theorem cell6_arrivals :
    iter 180 201555730 = 1 ∧ iter 180 1814001569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201555730 ↔ P 1814001569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 136667. -/
theorem cell6_meet : iter 66 201555730 = iter 66 1814001569 := by
  decide +kernel
/-- Cell 7 at j = 2733: u = 35 + 2733*256 = 699683, B = 403017490, arrivals 238/181. -/
theorem cell7_arrivals :
    iter 238 403017490 = 1 ∧ iter 181 3627157409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403017490 ↔ P 3627157409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 403017490 ≠ iter k 3627157409 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2733: u = 419 + 2733*512 = 1399715, B = 806235922, arrivals 182/128. -/
theorem cell8_arrivals :
    iter 182 806235922 = 1 ∧ iter 128 7256123297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806235922 ↔ P 7256123297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 181, value 2. -/
theorem cell8_meet : iter 181 806235922 = iter 181 7256123297 := by
  decide +kernel
/-- Cell 9 at j = 2733: u = 675 + 2733*1024 = 2799267, B = 1612377874, arrivals 126/110. -/
theorem cell9_arrivals :
    iter 126 1612377874 = 1 ∧ iter 110 14511400865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1612377874 ↔ P 14511400865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 2. -/
theorem cell9_meet : iter 125 1612377874 = iter 125 14511400865 := by
  decide +kernel
/-- Cell 10 at j = 2733: u = 163 + 2733*2048 = 5597347, B = 3224071954, arrivals 81/287. -/
theorem cell10_arrivals :
    iter 81 3224071954 = 1 ∧ iter 287 29016647585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3224071954 ↔ P 29016647585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 286, value 2. -/
theorem cell10_meet : iter 286 3224071954 = iter 286 29016647585 := by
  decide +kernel
/-- Cell 11 at j = 2733: u = 1187 + 2733*4096 = 11195555, B = 6448639762, arrivals 101/231. -/
theorem cell11_arrivals :
    iter 101 6448639762 = 1 ∧ iter 231 58037757857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6448639762 ↔ P 58037757857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 230, value 2. -/
theorem cell11_meet : iter 230 6448639762 = iter 230 58037757857 := by
  decide +kernel
/-- Cell 12 at j = 2733: u = 7331 + 2733*8192 = 22396067, B = 12900134674, arrivals 205/181. -/
theorem cell12_arrivals :
    iter 205 12900134674 = 1 ∧ iter 181 116101212065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12900134674 ↔ P 116101212065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 204, value 2. -/
theorem cell12_meet : iter 204 12900134674 = iter 204 116101212065 := by
  decide +kernel
/-- Cell 13 at j = 2733: u = 3235 + 2733*16384 = 44780707, B = 25793687314, arrivals 206/263. -/
theorem cell13_arrivals :
    iter 206 25793687314 = 1 ∧ iter 263 232143185825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25793687314 ↔ P 232143185825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25793687314 ≠ iter k 232143185825 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2733: u = 11427 + 2733*32768 = 89566371, B = 51590229778, arrivals 169/169. -/
theorem cell14_arrivals :
    iter 169 51590229778 = 1 ∧ iter 169 464312068001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51590229778 ↔ P 464312068001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 77647781. -/
theorem cell14_meet : iter 49 51590229778 = iter 49 464312068001 := by
  decide +kernel
/-- Cell 16 at j = 2733: u = 27811 + 2733*131072 = 358247587, B = 206350610194, arrivals 190/247. -/
theorem cell16_arrivals :
    iter 190 206350610194 = 1 ∧ iter 247 1857155491745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206350610194 ↔ P 1857155491745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 206350610194 ≠ iter k 1857155491745 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2733: u = 224419 + 2733*262144 = 716663971, B = 412798447378, arrivals 191/137. -/
theorem cell17_arrivals :
    iter 191 412798447378 = 1 ∧ iter 137 3715186026401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412798447378 ↔ P 3715186026401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 412798447378 = iter 190 3715186026401 := by
  decide +kernel
/-- Cell 18 at j = 2733: u = 93347 + 2733*524288 = 1432972451, B = 825392131858, arrivals 211/211. -/
theorem cell18_arrivals :
    iter 211 825392131858 = 1 ∧ iter 211 7428529186721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825392131858 ↔ P 7428529186721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 70, value 11659592. -/
theorem cell18_meet : iter 70 825392131858 = iter 70 7428529186721 := by
  decide +kernel
/-- Cell 28 at j = 2733: u = 409824419 + 2733*452984832 = 1238417370275, B = 713328405278482, arrivals 365/192. -/
theorem cell28_arrivals :
    iter 365 713328405278482 = 1 ∧ iter 192 6419955647506337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713328405278482 ↔ P 6419955647506337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 713328405278482 ≠ iter k 6419955647506337 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2733: [2, 3, 5, 7, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12597778 ≠ iter k 113380001 ∧
    iter k 25193746 ≠ iter k 226743713 ∧
    iter k 100751122 ≠ iter k 906760097 ∧
    iter k 403017490 ≠ iter k 3627157409 ∧
    iter k 25793687314 ≠ iter k 232143185825 ∧
    iter k 206350610194 ≠ iter k 1857155491745 ∧
    iter k 713328405278482 ≠ iter k 6419955647506337 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2733
