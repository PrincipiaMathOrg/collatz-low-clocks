set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1530.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1530, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1530 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1530.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1530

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










/-- Cell 0 at j = 1530: u = 0 + 1530*2 = 3060, B = 1762642, arrivals 70/189. -/
theorem cell0_arrivals :
    iter 70 1762642 = 1 ∧ iter 189 15863777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1762642 ↔ P 15863777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1762642 ≠ iter k 15863777 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1530: u = 1 + 1530*4 = 6121, B = 3525778, arrivals 98/125. -/
theorem cell1_arrivals :
    iter 98 3525778 = 1 ∧ iter 125 31732001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3525778 ↔ P 31732001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3525778 ≠ iter k 31732001 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1530: u = 7 + 1530*8 = 12247, B = 7054354, arrivals 88/137. -/
theorem cell2_arrivals :
    iter 88 7054354 = 1 ∧ iter 137 63489185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7054354 ↔ P 63489185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7054354 ≠ iter k 63489185 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1530: u = 11 + 1530*16 = 24491, B = 14106898, arrivals 211/211. -/
theorem cell3_arrivals :
    iter 211 14106898 = 1 ∧ iter 211 126962081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14106898 ↔ P 126962081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 53021. -/
theorem cell3_meet : iter 35 14106898 = iter 35 126962081 := by
  decide +kernel
/-- Cell 4 at j = 1530: u = 19 + 1530*32 = 48979, B = 28211986, arrivals 147/109. -/
theorem cell4_arrivals :
    iter 147 28211986 = 1 ∧ iter 109 253907873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28211986 ↔ P 253907873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 146, value 2. -/
theorem cell4_meet : iter 146 28211986 = iter 146 253907873 := by
  decide +kernel
/-- Cell 5 at j = 1530: u = 3 + 1530*64 = 97923, B = 56403730, arrivals 148/121. -/
theorem cell5_arrivals :
    iter 148 56403730 = 1 ∧ iter 121 507633569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56403730 ↔ P 507633569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 56403730 ≠ iter k 507633569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1530: u = 99 + 1530*128 = 195939, B = 112860946, arrivals 122/122. -/
theorem cell6_arrivals :
    iter 122 112860946 = 1 ∧ iter 122 1015748513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112860946 ↔ P 1015748513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 48, value 3057581. -/
theorem cell6_meet : iter 48 112860946 = iter 48 1015748513 := by
  decide +kernel
/-- Cell 7 at j = 1530: u = 35 + 1530*256 = 391715, B = 225627922, arrivals 120/120. -/
theorem cell7_arrivals :
    iter 120 225627922 = 1 ∧ iter 120 2030651297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225627922 ↔ P 2030651297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 37, value 1908038. -/
theorem cell7_meet : iter 37 225627922 = iter 37 2030651297 := by
  decide +kernel
/-- Cell 8 at j = 1530: u = 419 + 1530*512 = 783779, B = 451456786, arrivals 216/216. -/
theorem cell8_arrivals :
    iter 216 451456786 = 1 ∧ iter 216 4063111073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451456786 ↔ P 4063111073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 171606053. -/
theorem cell8_meet : iter 22 451456786 = iter 22 4063111073 := by
  decide +kernel
/-- Cell 9 at j = 1530: u = 675 + 1530*1024 = 1567395, B = 902819602, arrivals 125/179. -/
theorem cell9_arrivals :
    iter 125 902819602 = 1 ∧ iter 179 8125376417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 902819602 ↔ P 8125376417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 178, value 2. -/
theorem cell9_meet : iter 178 902819602 = iter 178 8125376417 := by
  decide +kernel
/-- Cell 10 at j = 1530: u = 163 + 1530*2048 = 3133603, B = 1804955410, arrivals 142/191. -/
theorem cell10_arrivals :
    iter 142 1804955410 = 1 ∧ iter 191 16244598689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1804955410 ↔ P 16244598689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1804955410 ≠ iter k 16244598689 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1530: u = 1187 + 1530*4096 = 6268067, B = 3610406674, arrivals 200/143. -/
theorem cell11_arrivals :
    iter 200 3610406674 = 1 ∧ iter 143 32493660065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3610406674 ↔ P 32493660065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3610406674 ≠ iter k 32493660065 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1530: u = 7331 + 1530*8192 = 12541091, B = 7223668498, arrivals 155/201. -/
theorem cell12_arrivals :
    iter 155 7223668498 = 1 ∧ iter 201 65013016481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7223668498 ↔ P 65013016481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 200, value 2. -/
theorem cell12_meet : iter 200 7223668498 = iter 200 65013016481 := by
  decide +kernel
/-- Cell 13 at j = 1530: u = 3235 + 1530*16384 = 25070755, B = 14440754962, arrivals 202/129. -/
theorem cell13_arrivals :
    iter 202 14440754962 = 1 ∧ iter 129 129966794657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14440754962 ↔ P 129966794657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14440754962 ≠ iter k 129966794657 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1530: u = 11427 + 1530*32768 = 50146467, B = 28884365074, arrivals 157/130. -/
theorem cell14_arrivals :
    iter 157 28884365074 = 1 ∧ iter 130 259959285665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28884365074 ↔ P 259959285665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28884365074 ≠ iter k 259959285665 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1530: u = 27811 + 1530*131072 = 200567971, B = 115527151378, arrivals 205/159. -/
theorem cell16_arrivals :
    iter 205 115527151378 = 1 ∧ iter 159 1039744362401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115527151378 ↔ P 1039744362401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 204, value 2. -/
theorem cell16_meet : iter 204 115527151378 = iter 204 1039744362401 := by
  decide +kernel
/-- Cell 17 at j = 1530: u = 224419 + 1530*262144 = 401304739, B = 231151529746, arrivals 103/133. -/
theorem cell17_arrivals :
    iter 103 231151529746 = 1 ∧ iter 133 2080363767713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231151529746 ↔ P 2080363767713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 132, value 2. -/
theorem cell17_meet : iter 132 231151529746 = iter 132 2080363767713 := by
  decide +kernel
/-- Cell 18 at j = 1530: u = 93347 + 1530*524288 = 802253987, B = 462098296594, arrivals 150/134. -/
theorem cell18_arrivals :
    iter 150 462098296594 = 1 ∧ iter 134 4158884669345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462098296594 ↔ P 4158884669345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 149, value 2. -/
theorem cell18_meet : iter 149 462098296594 = iter 149 4158884669345 := by
  decide +kernel
/-- Cell 28 at j = 1530: u = 409824419 + 1530*452984832 = 693476617379, B = 399442531610386, arrivals 258/258. -/
theorem cell28_arrivals :
    iter 258 399442531610386 = 1 ∧ iter 258 3594982784493473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399442531610386 ↔ P 3594982784493473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 218, value 7013. -/
theorem cell28_meet : iter 218 399442531610386 = iter 218 3594982784493473 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1530: [0, 1, 2, 5, 10, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1762642 ≠ iter k 15863777 ∧
    iter k 3525778 ≠ iter k 31732001 ∧
    iter k 7054354 ≠ iter k 63489185 ∧
    iter k 56403730 ≠ iter k 507633569 ∧
    iter k 1804955410 ≠ iter k 16244598689 ∧
    iter k 3610406674 ≠ iter k 32493660065 ∧
    iter k 14440754962 ≠ iter k 129966794657 ∧
    iter k 28884365074 ≠ iter k 259959285665 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1530
