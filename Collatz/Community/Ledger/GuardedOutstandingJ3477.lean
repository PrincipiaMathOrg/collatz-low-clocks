set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3477.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3477, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3477 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3477.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3477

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










/-- Cell 0 at j = 3477: u = 0 + 3477*2 = 6954, B = 4005586, arrivals 111/122. -/
theorem cell0_arrivals :
    iter 111 4005586 = 1 ∧ iter 122 36050273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4005586 ↔ P 36050273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4005586 ≠ iter k 36050273 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3477: u = 1 + 3477*4 = 13909, B = 8011666, arrivals 80/169. -/
theorem cell1_arrivals :
    iter 80 8011666 = 1 ∧ iter 169 72104993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8011666 ↔ P 72104993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8011666 ≠ iter k 72104993 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3477: u = 7 + 3477*8 = 27823, B = 16026130, arrivals 143/208. -/
theorem cell2_arrivals :
    iter 143 16026130 = 1 ∧ iter 208 144235169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16026130 ↔ P 144235169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16026130 ≠ iter k 144235169 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3477: u = 11 + 3477*16 = 55643, B = 32050450, arrivals 98/82. -/
theorem cell3_arrivals :
    iter 98 32050450 = 1 ∧ iter 82 288454049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32050450 ↔ P 288454049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 97, value 2. -/
theorem cell3_meet : iter 97 32050450 = iter 97 288454049 := by
  decide +kernel
/-- Cell 4 at j = 3477: u = 19 + 3477*32 = 111283, B = 64099090, arrivals 210/172. -/
theorem cell4_arrivals :
    iter 210 64099090 = 1 ∧ iter 172 576891809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64099090 ↔ P 576891809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 209, value 2. -/
theorem cell4_meet : iter 209 64099090 = iter 209 576891809 := by
  decide +kernel
/-- Cell 5 at j = 3477: u = 3 + 3477*64 = 222531, B = 128177938, arrivals 138/173. -/
theorem cell5_arrivals :
    iter 138 128177938 = 1 ∧ iter 173 1153601441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128177938 ↔ P 1153601441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 128177938 ≠ iter k 1153601441 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3477: u = 99 + 3477*128 = 445155, B = 256409362, arrivals 139/85. -/
theorem cell6_arrivals :
    iter 139 256409362 = 1 ∧ iter 85 2307684257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256409362 ↔ P 2307684257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 256409362 = iter 138 2307684257 := by
  decide +kernel
/-- Cell 7 at j = 3477: u = 35 + 3477*256 = 890147, B = 512724754, arrivals 278/75. -/
theorem cell7_arrivals :
    iter 278 512724754 = 1 ∧ iter 75 4614522785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512724754 ↔ P 4614522785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 512724754 ≠ iter k 4614522785 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3477: u = 419 + 3477*512 = 1780643, B = 1025650450, arrivals 222/222. -/
theorem cell8_arrivals :
    iter 222 1025650450 = 1 ∧ iter 222 9230854049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025650450 ↔ P 9230854049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 43318487. -/
theorem cell8_meet : iter 22 1025650450 = iter 22 9230854049 := by
  decide +kernel
/-- Cell 9 at j = 3477: u = 675 + 3477*1024 = 3561123, B = 2051206930, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 2051206930 = 1 ∧ iter 104 18460862369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2051206930 ↔ P 18460862369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 361379. -/
theorem cell9_meet : iter 41 2051206930 = iter 41 18460862369 := by
  decide +kernel
/-- Cell 10 at j = 3477: u = 163 + 3477*2048 = 7121059, B = 4101730066, arrivals 186/189. -/
theorem cell10_arrivals :
    iter 186 4101730066 = 1 ∧ iter 189 36915570593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4101730066 ↔ P 36915570593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4101730066 ≠ iter k 36915570593 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3477: u = 1187 + 3477*4096 = 14242979, B = 8203955986, arrivals 255/198. -/
theorem cell11_arrivals :
    iter 255 8203955986 = 1 ∧ iter 198 73835603873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8203955986 ↔ P 73835603873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8203955986 ≠ iter k 73835603873 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3477: u = 7331 + 3477*8192 = 28490915, B = 16410767122, arrivals 153/218. -/
theorem cell12_arrivals :
    iter 153 16410767122 = 1 ∧ iter 218 147696904097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16410767122 ↔ P 147696904097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16410767122 ≠ iter k 147696904097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3477: u = 3235 + 3477*16384 = 56970403, B = 32814952210, arrivals 200/200. -/
theorem cell13_arrivals :
    iter 200 32814952210 = 1 ∧ iter 200 295334569889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32814952210 ↔ P 295334569889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 77, value 2640053. -/
theorem cell13_meet : iter 77 32814952210 = iter 77 295334569889 := by
  decide +kernel
/-- Cell 14 at j = 3477: u = 11427 + 3477*32768 = 113945763, B = 65632759570, arrivals 144/209. -/
theorem cell14_arrivals :
    iter 144 65632759570 = 1 ∧ iter 209 590694836129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65632759570 ↔ P 590694836129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65632759570 ≠ iter k 590694836129 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3477: u = 27811 + 3477*131072 = 455765155, B = 262520729362, arrivals 127/146. -/
theorem cell16_arrivals :
    iter 127 262520729362 = 1 ∧ iter 146 2362686564257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262520729362 ↔ P 2362686564257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 262520729362 ≠ iter k 2362686564257 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3477: u = 224419 + 3477*262144 = 911699107, B = 525138685714, arrivals 280/147. -/
theorem cell17_arrivals :
    iter 280 525138685714 = 1 ∧ iter 147 4726248171425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525138685714 ↔ P 4726248171425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 525138685714 ≠ iter k 4726248171425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3477: u = 93347 + 3477*524288 = 1823042723, B = 1050072608530, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 1050072608530 = 1 ∧ iter 148 9450653476769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050072608530 ↔ P 9450653476769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 97, value 6527. -/
theorem cell18_meet : iter 97 1050072608530 = iter 97 9450653476769 := by
  decide +kernel
/-- Cell 28 at j = 3477: u = 409824419 + 3477*452984832 = 1575438085283, B = 907452337123090, arrivals 153/416. -/
theorem cell28_arrivals :
    iter 153 907452337123090 = 1 ∧ iter 416 8167071034107809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907452337123090 ↔ P 8167071034107809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 907452337123090 ≠ iter k 8167071034107809 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 3477: [0, 1, 2, 5, 7, 10, 11, 12, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4005586 ≠ iter k 36050273 ∧
    iter k 8011666 ≠ iter k 72104993 ∧
    iter k 16026130 ≠ iter k 144235169 ∧
    iter k 128177938 ≠ iter k 1153601441 ∧
    iter k 512724754 ≠ iter k 4614522785 ∧
    iter k 4101730066 ≠ iter k 36915570593 ∧
    iter k 8203955986 ≠ iter k 73835603873 ∧
    iter k 16410767122 ≠ iter k 147696904097 ∧
    iter k 65632759570 ≠ iter k 590694836129 ∧
    iter k 262520729362 ≠ iter k 2362686564257 ∧
    iter k 525138685714 ≠ iter k 4726248171425 ∧
    iter k 907452337123090 ≠ iter k 8167071034107809 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3477
