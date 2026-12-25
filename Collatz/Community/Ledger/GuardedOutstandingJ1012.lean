set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1012.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1012, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1012 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1012.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1012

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










/-- Cell 0 at j = 1012: u = 0 + 1012*2 = 2024, B = 1165906, arrivals 101/87. -/
theorem cell0_arrivals :
    iter 101 1165906 = 1 ∧ iter 87 10493153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1165906 ↔ P 10493153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 1165906 = iter 100 10493153 := by
  decide +kernel
/-- Cell 1 at j = 1012: u = 1 + 1012*4 = 4049, B = 2332306, arrivals 118/99. -/
theorem cell1_arrivals :
    iter 118 2332306 = 1 ∧ iter 99 20990753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2332306 ↔ P 20990753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2332306 ≠ iter k 20990753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1012: u = 7 + 1012*8 = 8103, B = 4667410, arrivals 89/89. -/
theorem cell2_arrivals :
    iter 89 4667410 = 1 ∧ iter 89 42006689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4667410 ↔ P 42006689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 38, value 177617. -/
theorem cell2_meet : iter 38 4667410 = iter 38 42006689 := by
  decide +kernel
/-- Cell 3 at j = 1012: u = 11 + 1012*16 = 16203, B = 9333010, arrivals 136/136. -/
theorem cell3_arrivals :
    iter 136 9333010 = 1 ∧ iter 136 83997089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9333010 ↔ P 83997089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 72, value 648749. -/
theorem cell3_meet : iter 72 9333010 = iter 72 83997089 := by
  decide +kernel
/-- Cell 4 at j = 1012: u = 19 + 1012*32 = 32403, B = 18664210, arrivals 186/105. -/
theorem cell4_arrivals :
    iter 186 18664210 = 1 ∧ iter 105 167977889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18664210 ↔ P 167977889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18664210 ≠ iter k 167977889 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1012: u = 3 + 1012*64 = 64771, B = 37308178, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 37308178 = 1 ∧ iter 111 335773601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37308178 ↔ P 335773601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 72, value 10673. -/
theorem cell5_meet : iter 72 37308178 = iter 72 335773601 := by
  decide +kernel
/-- Cell 6 at j = 1012: u = 99 + 1012*128 = 129635, B = 74669842, arrivals 131/112. -/
theorem cell6_arrivals :
    iter 131 74669842 = 1 ∧ iter 112 672028577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74669842 ↔ P 672028577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 74669842 ≠ iter k 672028577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1012: u = 35 + 1012*256 = 259107, B = 149245714, arrivals 86/86. -/
theorem cell7_arrivals :
    iter 86 149245714 = 1 ∧ iter 86 1343211425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149245714 ↔ P 1343211425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14941424. -/
theorem cell7_meet : iter 16 149245714 = iter 16 1343211425 := by
  decide +kernel
/-- Cell 8 at j = 1012: u = 419 + 1012*512 = 518563, B = 298692370, arrivals 179/109. -/
theorem cell8_arrivals :
    iter 179 298692370 = 1 ∧ iter 109 2688231329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298692370 ↔ P 2688231329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 178, value 2. -/
theorem cell8_meet : iter 178 298692370 = iter 178 2688231329 := by
  decide +kernel
/-- Cell 9 at j = 1012: u = 675 + 1012*1024 = 1036963, B = 597290770, arrivals 110/283. -/
theorem cell9_arrivals :
    iter 110 597290770 = 1 ∧ iter 283 5375616929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597290770 ↔ P 5375616929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 597290770 ≠ iter k 5375616929 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1012: u = 163 + 1012*2048 = 2072739, B = 1193897746, arrivals 181/181. -/
theorem cell10_arrivals :
    iter 181 1193897746 = 1 ∧ iter 181 10745079713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1193897746 ↔ P 10745079713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 57, value 568559. -/
theorem cell10_meet : iter 57 1193897746 = iter 57 10745079713 := by
  decide +kernel
/-- Cell 11 at j = 1012: u = 1187 + 1012*4096 = 4146339, B = 2388291346, arrivals 90/90. -/
theorem cell11_arrivals :
    iter 90 2388291346 = 1 ∧ iter 90 21494622113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2388291346 ↔ P 21494622113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 25217453. -/
theorem cell11_meet : iter 24 2388291346 = iter 24 21494622113 := by
  decide +kernel
/-- Cell 12 at j = 1012: u = 7331 + 1012*8192 = 8297635, B = 4779437842, arrivals 137/99. -/
theorem cell12_arrivals :
    iter 137 4779437842 = 1 ∧ iter 99 43014940577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4779437842 ↔ P 43014940577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 136, value 2. -/
theorem cell12_meet : iter 136 4779437842 = iter 136 43014940577 := by
  decide +kernel
/-- Cell 13 at j = 1012: u = 3235 + 1012*16384 = 16583843, B = 9552293650, arrivals 184/184. -/
theorem cell13_arrivals :
    iter 184 9552293650 = 1 ∧ iter 184 85970642849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9552293650 ↔ P 85970642849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 72, value 2732474. -/
theorem cell13_meet : iter 72 9552293650 = iter 72 85970642849 := by
  decide +kernel
/-- Cell 14 at j = 1012: u = 11427 + 1012*32768 = 33172643, B = 19107442450, arrivals 120/199. -/
theorem cell14_arrivals :
    iter 120 19107442450 = 1 ∧ iter 199 171966982049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19107442450 ↔ P 171966982049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19107442450 ≠ iter k 171966982049 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1012: u = 27811 + 1012*131072 = 132672675, B = 76419460882, arrivals 225/225. -/
theorem cell16_arrivals :
    iter 225 76419460882 = 1 ∧ iter 225 687775147937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76419460882 ↔ P 687775147937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 57508967. -/
theorem cell16_meet : iter 50 76419460882 = iter 50 687775147937 := by
  decide +kernel
/-- Cell 17 at j = 1012: u = 224419 + 1012*262144 = 265514147, B = 152936148754, arrivals 202/118. -/
theorem cell17_arrivals :
    iter 202 152936148754 = 1 ∧ iter 118 1376425338785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152936148754 ↔ P 1376425338785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 152936148754 = iter 201 1376425338785 := by
  decide +kernel
/-- Cell 18 at j = 1012: u = 93347 + 1012*524288 = 530672803, B = 305667534610, arrivals 200/200. -/
theorem cell18_arrivals :
    iter 200 305667534610 = 1 ∧ iter 200 2751007811489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305667534610 ↔ P 2751007811489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 133, value 2603. -/
theorem cell18_meet : iter 133 305667534610 = iter 133 2751007811489 := by
  decide +kernel
/-- Cell 28 at j = 1012: u = 409824419 + 1012*452984832 = 458830474403, B = 264286353256210, arrivals 167/167. -/
theorem cell28_arrivals :
    iter 167 264286353256210 = 1 ∧ iter 167 2378577179305889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264286353256210 ↔ P 2378577179305889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 176788414424. -/
theorem cell28_meet : iter 47 264286353256210 = iter 47 2378577179305889 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1012: [1, 4, 6, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2332306 ≠ iter k 20990753 ∧
    iter k 18664210 ≠ iter k 167977889 ∧
    iter k 74669842 ≠ iter k 672028577 ∧
    iter k 597290770 ≠ iter k 5375616929 ∧
    iter k 19107442450 ≠ iter k 171966982049 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1012
