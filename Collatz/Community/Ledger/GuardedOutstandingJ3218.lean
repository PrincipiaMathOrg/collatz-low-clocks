set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3218.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3218, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3218 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3218.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3218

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










/-- Cell 0 at j = 3218: u = 0 + 3218*2 = 6436, B = 3707218, arrivals 106/106. -/
theorem cell0_arrivals :
    iter 106 3707218 = 1 ∧ iter 106 33364961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3707218 ↔ P 33364961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 20, value 626300. -/
theorem cell0_meet : iter 20 3707218 = iter 20 33364961 := by
  decide +kernel
/-- Cell 1 at j = 3218: u = 1 + 3218*4 = 12873, B = 7414930, arrivals 123/123. -/
theorem cell1_arrivals :
    iter 123 7414930 = 1 ∧ iter 123 66734369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7414930 ↔ P 66734369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 56, value 21188. -/
theorem cell1_meet : iter 56 7414930 = iter 56 66734369 := by
  decide +kernel
/-- Cell 2 at j = 3218: u = 7 + 3218*8 = 25751, B = 14832658, arrivals 62/127. -/
theorem cell2_arrivals :
    iter 62 14832658 = 1 ∧ iter 127 133493921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14832658 ↔ P 133493921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14832658 ≠ iter k 133493921 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3218: u = 11 + 3218*16 = 51499, B = 29663506, arrivals 220/220. -/
theorem cell3_arrivals :
    iter 220 29663506 = 1 ∧ iter 220 266971553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29663506 ↔ P 266971553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 66, value 14662721. -/
theorem cell3_meet : iter 66 29663506 = iter 66 266971553 := by
  decide +kernel
/-- Cell 4 at j = 3218: u = 19 + 3218*32 = 102995, B = 59325202, arrivals 99/167. -/
theorem cell4_arrivals :
    iter 99 59325202 = 1 ∧ iter 167 533926817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59325202 ↔ P 533926817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 59325202 = iter 166 533926817 := by
  decide +kernel
/-- Cell 5 at j = 3218: u = 3 + 3218*64 = 205955, B = 118630162, arrivals 130/111. -/
theorem cell5_arrivals :
    iter 130 118630162 = 1 ∧ iter 111 1067671457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118630162 ↔ P 1067671457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 118630162 ≠ iter k 1067671457 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3218: u = 99 + 3218*128 = 412003, B = 237313810, arrivals 101/139. -/
theorem cell6_arrivals :
    iter 101 237313810 = 1 ∧ iter 139 2135824289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237313810 ↔ P 2135824289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 237313810 = iter 138 2135824289 := by
  decide +kernel
/-- Cell 7 at j = 3218: u = 35 + 3218*256 = 823843, B = 474533650, arrivals 140/113. -/
theorem cell7_arrivals :
    iter 140 474533650 = 1 ∧ iter 113 4270802849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474533650 ↔ P 4270802849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 474533650 ≠ iter k 4270802849 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3218: u = 419 + 3218*512 = 1648035, B = 949268242, arrivals 187/187. -/
theorem cell8_arrivals :
    iter 187 949268242 = 1 ∧ iter 187 8543414177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 949268242 ↔ P 8543414177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 160369895. -/
theorem cell8_meet : iter 20 949268242 = iter 20 8543414177 := by
  decide +kernel
/-- Cell 9 at j = 3218: u = 675 + 3218*1024 = 3295907, B = 1898442514, arrivals 226/226. -/
theorem cell9_arrivals :
    iter 226 1898442514 = 1 ∧ iter 226 17085982625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1898442514 ↔ P 17085982625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 60135734. -/
theorem cell9_meet : iter 24 1898442514 = iter 24 17085982625 := by
  decide +kernel
/-- Cell 10 at j = 3218: u = 163 + 3218*2048 = 6590627, B = 3796201234, arrivals 135/116. -/
theorem cell10_arrivals :
    iter 135 3796201234 = 1 ∧ iter 116 34165811105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3796201234 ↔ P 34165811105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3796201234 ≠ iter k 34165811105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3218: u = 1187 + 3218*4096 = 13182115, B = 7592898322, arrivals 136/228. -/
theorem cell11_arrivals :
    iter 136 7592898322 = 1 ∧ iter 228 68336084897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7592898322 ↔ P 68336084897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 227, value 2. -/
theorem cell11_meet : iter 227 7592898322 = iter 227 68336084897 := by
  decide +kernel
/-- Cell 12 at j = 3218: u = 7331 + 3218*8192 = 26369187, B = 15188651794, arrivals 210/191. -/
theorem cell12_arrivals :
    iter 210 15188651794 = 1 ∧ iter 191 136697866145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15188651794 ↔ P 136697866145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15188651794 ≠ iter k 136697866145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3218: u = 3235 + 3218*16384 = 52726947, B = 30370721554, arrivals 249/249. -/
theorem cell13_arrivals :
    iter 249 30370721554 = 1 ∧ iter 249 273336493985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30370721554 ↔ P 273336493985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 42, value 216701993. -/
theorem cell13_meet : iter 42 30370721554 = iter 42 273336493985 := by
  decide +kernel
/-- Cell 14 at j = 3218: u = 11427 + 3218*32768 = 105458851, B = 60744298258, arrivals 93/147. -/
theorem cell14_arrivals :
    iter 93 60744298258 = 1 ∧ iter 147 546698684321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60744298258 ↔ P 546698684321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 2. -/
theorem cell14_meet : iter 146 60744298258 = iter 146 546698684321 := by
  decide +kernel
/-- Cell 16 at j = 3218: u = 27811 + 3218*131072 = 421817507, B = 242966884114, arrivals 222/141. -/
theorem cell16_arrivals :
    iter 222 242966884114 = 1 ∧ iter 141 2186701957025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242966884114 ↔ P 2186701957025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 242966884114 ≠ iter k 2186701957025 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3218: u = 224419 + 3218*262144 = 843803811, B = 486030995218, arrivals 112/234. -/
theorem cell17_arrivals :
    iter 112 486030995218 = 1 ∧ iter 234 4374278956961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486030995218 ↔ P 4374278956961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 233, value 2. -/
theorem cell17_meet : iter 233 486030995218 = iter 233 4374278956961 := by
  decide +kernel
/-- Cell 18 at j = 3218: u = 93347 + 3218*524288 = 1687252131, B = 971857227538, arrivals 235/197. -/
theorem cell18_arrivals :
    iter 235 971857227538 = 1 ∧ iter 197 8746715047841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 971857227538 ↔ P 8746715047841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 234, value 2. -/
theorem cell18_meet : iter 234 971857227538 = iter 234 8746715047841 := by
  decide +kernel
/-- Cell 28 at j = 3218: u = 409824419 + 3218*452984832 = 1458115013795, B = 839874247946002, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 839874247946002 = 1 ∧ iter 240 7558868231514017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 839874247946002 ↔ P 7558868231514017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 73983867842. -/
theorem cell28_meet : iter 42 839874247946002 = iter 42 7558868231514017 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3218: [2, 5, 7, 10, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14832658 ≠ iter k 133493921 ∧
    iter k 118630162 ≠ iter k 1067671457 ∧
    iter k 474533650 ≠ iter k 4270802849 ∧
    iter k 3796201234 ≠ iter k 34165811105 ∧
    iter k 15188651794 ≠ iter k 136697866145 ∧
    iter k 242966884114 ≠ iter k 2186701957025 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3218
