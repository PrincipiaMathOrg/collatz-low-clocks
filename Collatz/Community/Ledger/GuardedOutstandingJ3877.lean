set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3877.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3877, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3877 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3877.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3877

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










/-- Cell 0 at j = 3877: u = 0 + 3877*2 = 7754, B = 4466386, arrivals 127/81. -/
theorem cell0_arrivals :
    iter 127 4466386 = 1 ∧ iter 81 40197473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4466386 ↔ P 40197473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 4466386 = iter 126 40197473 := by
  decide +kernel
/-- Cell 1 at j = 3877: u = 1 + 3877*4 = 15509, B = 8933266, arrivals 120/166. -/
theorem cell1_arrivals :
    iter 120 8933266 = 1 ∧ iter 166 80399393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8933266 ↔ P 80399393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 8933266 = iter 165 80399393 := by
  decide +kernel
/-- Cell 2 at j = 3877: u = 7 + 3877*8 = 31023, B = 17869330, arrivals 83/186. -/
theorem cell2_arrivals :
    iter 83 17869330 = 1 ∧ iter 186 160823969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17869330 ↔ P 160823969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17869330 ≠ iter k 160823969 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3877: u = 11 + 3877*16 = 62043, B = 35736850, arrivals 84/187. -/
theorem cell3_arrivals :
    iter 84 35736850 = 1 ∧ iter 187 321631649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35736850 ↔ P 321631649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35736850 ≠ iter k 321631649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3877: u = 19 + 3877*32 = 124083, B = 71471890, arrivals 196/142. -/
theorem cell4_arrivals :
    iter 196 71471890 = 1 ∧ iter 142 643247009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71471890 ↔ P 643247009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 195, value 2. -/
theorem cell4_meet : iter 195 71471890 = iter 195 643247009 := by
  decide +kernel
/-- Cell 5 at j = 3877: u = 3 + 3877*64 = 248131, B = 142923538, arrivals 132/113. -/
theorem cell5_arrivals :
    iter 132 142923538 = 1 ∧ iter 113 1286311841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142923538 ↔ P 1286311841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 142923538 ≠ iter k 1286311841 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3877: u = 99 + 3877*128 = 496355, B = 285900562, arrivals 190/190. -/
theorem cell6_arrivals :
    iter 190 285900562 = 1 ∧ iter 190 2573105057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285900562 ↔ P 2573105057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 70, value 109046. -/
theorem cell6_meet : iter 70 285900562 = iter 70 2573105057 := by
  decide +kernel
/-- Cell 7 at j = 3877: u = 35 + 3877*256 = 992547, B = 571707154, arrivals 183/88. -/
theorem cell7_arrivals :
    iter 183 571707154 = 1 ∧ iter 88 5145364385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571707154 ↔ P 5145364385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 571707154 ≠ iter k 5145364385 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3877: u = 419 + 3877*512 = 1985443, B = 1143615250, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 1143615250 = 1 ∧ iter 89 10292537249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1143615250 ↔ P 10292537249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 36225560. -/
theorem cell8_meet : iter 24 1143615250 = iter 24 10292537249 := by
  decide +kernel
/-- Cell 9 at j = 3877: u = 675 + 3877*1024 = 3970723, B = 2287136530, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 2287136530 = 1 ∧ iter 139 20584228769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2287136530 ↔ P 20584228769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 53, value 215147. -/
theorem cell9_meet : iter 53 2287136530 = iter 53 20584228769 := by
  decide +kernel
/-- Cell 10 at j = 3877: u = 163 + 3877*2048 = 7940259, B = 4573589266, arrivals 129/194. -/
theorem cell10_arrivals :
    iter 129 4573589266 = 1 ∧ iter 194 41162303393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4573589266 ↔ P 41162303393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4573589266 ≠ iter k 41162303393 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3877: u = 1187 + 3877*4096 = 15881379, B = 9147674386, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 9147674386 = 1 ∧ iter 176 82329069473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9147674386 ↔ P 82329069473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 82608275. -/
theorem cell11_meet : iter 48 9147674386 = iter 48 82329069473 := by
  decide +kernel
/-- Cell 12 at j = 3877: u = 7331 + 3877*8192 = 31767715, B = 18298203922, arrivals 93/177. -/
theorem cell12_arrivals :
    iter 93 18298203922 = 1 ∧ iter 177 164683835297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18298203922 ↔ P 164683835297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 18298203922 = iter 176 164683835297 := by
  decide +kernel
/-- Cell 13 at j = 3877: u = 3235 + 3877*16384 = 63524003, B = 36589825810, arrivals 197/216. -/
theorem cell13_arrivals :
    iter 197 36589825810 = 1 ∧ iter 216 329308432289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36589825810 ↔ P 329308432289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36589825810 ≠ iter k 329308432289 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3877: u = 11427 + 3877*32768 = 127052963, B = 73182506770, arrivals 274/198. -/
theorem cell14_arrivals :
    iter 274 73182506770 = 1 ∧ iter 198 658642560929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73182506770 ↔ P 658642560929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 273, value 2. -/
theorem cell14_meet : iter 273 73182506770 = iter 273 658642560929 := by
  decide +kernel
/-- Cell 16 at j = 3877: u = 27811 + 3877*131072 = 508193955, B = 292719718162, arrivals 124/219. -/
theorem cell16_arrivals :
    iter 124 292719718162 = 1 ∧ iter 219 2634477463457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292719718162 ↔ P 2634477463457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 292719718162 ≠ iter k 2634477463457 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3877: u = 224419 + 3877*262144 = 1016556707, B = 585536663314, arrivals 201/128. -/
theorem cell17_arrivals :
    iter 201 585536663314 = 1 ∧ iter 128 5269829969825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585536663314 ↔ P 5269829969825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 585536663314 ≠ iter k 5269829969825 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3877: u = 93347 + 3877*524288 = 2032757923, B = 1170868563730, arrivals 129/194. -/
theorem cell18_arrivals :
    iter 129 1170868563730 = 1 ∧ iter 194 10537817073569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1170868563730 ↔ P 10537817073569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1170868563730 ≠ iter k 10537817073569 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3877: u = 409824419 + 3877*452984832 = 1756632018083, B = 1011820042415890, arrivals 272/226. -/
theorem cell28_arrivals :
    iter 272 1011820042415890 = 1 ∧ iter 226 9106380381743009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1011820042415890 ↔ P 9106380381743009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 271, value 2. -/
theorem cell28_meet : iter 271 1011820042415890 = iter 271 9106380381743009 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3877: [2, 3, 5, 7, 10, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17869330 ≠ iter k 160823969 ∧
    iter k 35736850 ≠ iter k 321631649 ∧
    iter k 142923538 ≠ iter k 1286311841 ∧
    iter k 571707154 ≠ iter k 5145364385 ∧
    iter k 4573589266 ≠ iter k 41162303393 ∧
    iter k 36589825810 ≠ iter k 329308432289 ∧
    iter k 292719718162 ≠ iter k 2634477463457 ∧
    iter k 585536663314 ≠ iter k 5269829969825 ∧
    iter k 1170868563730 ≠ iter k 10537817073569 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3877
