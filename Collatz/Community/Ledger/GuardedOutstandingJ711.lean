set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 711.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 711, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 711 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 711.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ711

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










/-- Cell 0 at j = 711: u = 0 + 711*2 = 1422, B = 819154, arrivals 96/110. -/
theorem cell0_arrivals :
    iter 96 819154 = 1 ∧ iter 110 7372385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819154 ↔ P 7372385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 819154 = iter 109 7372385 := by
  decide +kernel
/-- Cell 1 at j = 711: u = 1 + 711*4 = 2845, B = 1638802, arrivals 116/97. -/
theorem cell1_arrivals :
    iter 116 1638802 = 1 ∧ iter 97 14749217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1638802 ↔ P 14749217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1638802 ≠ iter k 14749217 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 711: u = 7 + 711*8 = 5695, B = 3280402, arrivals 136/112. -/
theorem cell2_arrivals :
    iter 136 3280402 = 1 ∧ iter 112 29523617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3280402 ↔ P 29523617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 3280402 = iter 135 29523617 := by
  decide +kernel
/-- Cell 3 at j = 711: u = 11 + 711*16 = 11387, B = 6558994, arrivals 137/164. -/
theorem cell3_arrivals :
    iter 137 6558994 = 1 ∧ iter 164 59030945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6558994 ↔ P 59030945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6558994 ≠ iter k 59030945 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 711: u = 19 + 711*32 = 22771, B = 13116178, arrivals 184/138. -/
theorem cell4_arrivals :
    iter 184 13116178 = 1 ∧ iter 138 118045601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13116178 ↔ P 118045601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 183, value 2. -/
theorem cell4_meet : iter 183 13116178 = iter 183 118045601 := by
  decide +kernel
/-- Cell 5 at j = 711: u = 3 + 711*64 = 45507, B = 26212114, arrivals 101/101. -/
theorem cell5_arrivals :
    iter 101 26212114 = 1 ∧ iter 101 235909025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26212114 ↔ P 235909025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 4981826. -/
theorem cell5_meet : iter 23 26212114 = iter 23 235909025 := by
  decide +kernel
/-- Cell 6 at j = 711: u = 99 + 711*128 = 91107, B = 52477714, arrivals 102/140. -/
theorem cell6_arrivals :
    iter 102 52477714 = 1 ∧ iter 140 472299425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52477714 ↔ P 472299425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 139, value 2. -/
theorem cell6_meet : iter 139 52477714 = iter 139 472299425 := by
  decide +kernel
/-- Cell 7 at j = 711: u = 35 + 711*256 = 182051, B = 104861458, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 104861458 = 1 ∧ iter 103 943753121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104861458 ↔ P 943753121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 59, value 12485. -/
theorem cell7_meet : iter 59 104861458 = iter 59 943753121 := by
  decide +kernel
/-- Cell 8 at j = 711: u = 419 + 711*512 = 364451, B = 209923858, arrivals 142/142. -/
theorem cell8_arrivals :
    iter 142 209923858 = 1 ∧ iter 142 1889314721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209923858 ↔ P 1889314721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 58, value 5555. -/
theorem cell8_meet : iter 58 209923858 = iter 58 1889314721 := by
  decide +kernel
/-- Cell 9 at j = 711: u = 675 + 711*1024 = 728739, B = 419753746, arrivals 124/181. -/
theorem cell9_arrivals :
    iter 124 419753746 = 1 ∧ iter 181 3777783713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419753746 ↔ P 3777783713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 419753746 ≠ iter k 3777783713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 711: u = 163 + 711*2048 = 1456291, B = 838823698, arrivals 117/120. -/
theorem cell10_arrivals :
    iter 117 838823698 = 1 ∧ iter 120 7549413281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838823698 ↔ P 7549413281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 838823698 ≠ iter k 7549413281 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 711: u = 1187 + 711*4096 = 2913443, B = 1678143250, arrivals 145/121. -/
theorem cell11_arrivals :
    iter 145 1678143250 = 1 ∧ iter 121 15103289249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1678143250 ↔ P 15103289249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 144, value 2. -/
theorem cell11_meet : iter 144 1678143250 = iter 144 15103289249 := by
  decide +kernel
/-- Cell 12 at j = 711: u = 7331 + 711*8192 = 5831843, B = 3359141650, arrivals 100/154. -/
theorem cell12_arrivals :
    iter 100 3359141650 = 1 ∧ iter 154 30232274849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3359141650 ↔ P 30232274849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 3359141650 = iter 153 30232274849 := by
  decide +kernel
/-- Cell 13 at j = 711: u = 3235 + 711*16384 = 11652259, B = 6711701266, arrivals 193/155. -/
theorem cell13_arrivals :
    iter 193 6711701266 = 1 ∧ iter 155 60405311393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6711701266 ↔ P 60405311393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 6711701266 = iter 192 60405311393 := by
  decide +kernel
/-- Cell 14 at j = 711: u = 11427 + 711*32768 = 23309475, B = 13426257682, arrivals 124/110. -/
theorem cell14_arrivals :
    iter 124 13426257682 = 1 ∧ iter 110 120836319137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13426257682 ↔ P 120836319137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 123, value 2. -/
theorem cell14_meet : iter 123 13426257682 = iter 123 120836319137 := by
  decide +kernel
/-- Cell 16 at j = 711: u = 27811 + 711*131072 = 93220003, B = 53694721810, arrivals 126/126. -/
theorem cell16_arrivals :
    iter 126 53694721810 = 1 ∧ iter 126 483252496289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53694721810 ↔ P 483252496289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 179386832. -/
theorem cell16_meet : iter 32 53694721810 = iter 32 483252496289 := by
  decide +kernel
/-- Cell 17 at j = 711: u = 224419 + 711*262144 = 186608803, B = 107486670610, arrivals 151/200. -/
theorem cell17_arrivals :
    iter 151 107486670610 = 1 ∧ iter 200 967380035489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107486670610 ↔ P 967380035489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 107486670610 ≠ iter k 967380035489 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 711: u = 93347 + 711*524288 = 372862115, B = 214768578322, arrivals 209/209. -/
theorem cell18_arrivals :
    iter 209 214768578322 = 1 ∧ iter 209 1932917204897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214768578322 ↔ P 1932917204897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 70, value 3033848. -/
theorem cell18_meet : iter 70 214768578322 = iter 70 1932917204897 := by
  decide +kernel
/-- Cell 28 at j = 711: u = 409824419 + 711*452984832 = 322482039971, B = 185749655023378, arrivals 195/165. -/
theorem cell28_arrivals :
    iter 195 185749655023378 = 1 ∧ iter 165 1671746895210401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185749655023378 ↔ P 1671746895210401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 194, value 2. -/
theorem cell28_meet : iter 194 185749655023378 = iter 194 1671746895210401 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 711: [1, 3, 9, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1638802 ≠ iter k 14749217 ∧
    iter k 6558994 ≠ iter k 59030945 ∧
    iter k 419753746 ≠ iter k 3777783713 ∧
    iter k 838823698 ≠ iter k 7549413281 ∧
    iter k 107486670610 ≠ iter k 967380035489 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ711
