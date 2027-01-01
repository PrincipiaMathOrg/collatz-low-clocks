set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2916.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2916, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2916 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2916.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2916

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










/-- Cell 0 at j = 2916: u = 0 + 2916*2 = 5832, B = 3359314, arrivals 98/163. -/
theorem cell0_arrivals :
    iter 98 3359314 = 1 ∧ iter 163 30233825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3359314 ↔ P 30233825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3359314 ≠ iter k 30233825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2916: u = 1 + 2916*4 = 11665, B = 6719122, arrivals 137/159. -/
theorem cell1_arrivals :
    iter 137 6719122 = 1 ∧ iter 159 60472097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6719122 ↔ P 60472097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 158, value 2. -/
theorem cell1_meet : iter 158 6719122 = iter 158 60472097 := by
  decide +kernel
/-- Cell 2 at j = 2916: u = 7 + 2916*8 = 23335, B = 13441042, arrivals 81/138. -/
theorem cell2_arrivals :
    iter 81 13441042 = 1 ∧ iter 138 120969377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13441042 ↔ P 120969377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13441042 ≠ iter k 120969377 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2916: u = 11 + 2916*16 = 46667, B = 26880274, arrivals 109/101. -/
theorem cell3_arrivals :
    iter 109 26880274 = 1 ∧ iter 101 241922465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26880274 ↔ P 241922465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 108, value 2. -/
theorem cell3_meet : iter 108 26880274 = iter 108 241922465 := by
  decide +kernel
/-- Cell 4 at j = 2916: u = 19 + 2916*32 = 93331, B = 53758738, arrivals 110/140. -/
theorem cell4_arrivals :
    iter 110 53758738 = 1 ∧ iter 140 483828641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53758738 ↔ P 483828641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 53758738 = iter 139 483828641 := by
  decide +kernel
/-- Cell 5 at j = 2916: u = 3 + 2916*64 = 186627, B = 107497234, arrivals 179/179. -/
theorem cell5_arrivals :
    iter 179 107497234 = 1 ∧ iter 179 967475105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107497234 ↔ P 967475105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 862895. -/
theorem cell5_meet : iter 45 107497234 = iter 45 967475105 := by
  decide +kernel
/-- Cell 6 at j = 2916: u = 99 + 2916*128 = 373347, B = 215047954, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 215047954 = 1 ∧ iter 112 1935431585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215047954 ↔ P 1935431585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 42, value 4603250. -/
theorem cell6_meet : iter 42 215047954 = iter 42 1935431585 := by
  decide +kernel
/-- Cell 7 at j = 2916: u = 35 + 2916*256 = 746531, B = 430001938, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 430001938 = 1 ∧ iter 105 3870017441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430001938 ↔ P 3870017441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43048748. -/
theorem cell7_meet : iter 16 430001938 = iter 16 3870017441 := by
  decide +kernel
/-- Cell 8 at j = 2916: u = 419 + 2916*512 = 1493411, B = 860204818, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 860204818 = 1 ∧ iter 171 7741843361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 860204818 ↔ P 7741843361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 13624076. -/
theorem cell8_meet : iter 25 860204818 = iter 25 7741843361 := by
  decide +kernel
/-- Cell 9 at j = 2916: u = 675 + 2916*1024 = 2986659, B = 1720315666, arrivals 191/118. -/
theorem cell9_arrivals :
    iter 191 1720315666 = 1 ∧ iter 118 15482840993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1720315666 ↔ P 15482840993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1720315666 ≠ iter k 15482840993 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2916: u = 163 + 2916*2048 = 5972131, B = 3439947538, arrivals 89/192. -/
theorem cell10_arrivals :
    iter 89 3439947538 = 1 ∧ iter 192 30959527841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3439947538 ↔ P 30959527841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3439947538 ≠ iter k 30959527841 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2916: u = 1187 + 2916*4096 = 11945123, B = 6880390930, arrivals 155/120. -/
theorem cell11_arrivals :
    iter 155 6880390930 = 1 ∧ iter 120 61923518369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6880390930 ↔ P 61923518369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6880390930 ≠ iter k 61923518369 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2916: u = 7331 + 2916*8192 = 23895203, B = 13763637010, arrivals 91/194. -/
theorem cell12_arrivals :
    iter 91 13763637010 = 1 ∧ iter 194 123872733089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13763637010 ↔ P 123872733089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13763637010 ≠ iter k 123872733089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2916: u = 3235 + 2916*16384 = 47778979, B = 27520691986, arrivals 122/149. -/
theorem cell13_arrivals :
    iter 122 27520691986 = 1 ∧ iter 149 247686227873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27520691986 ↔ P 247686227873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27520691986 ≠ iter k 247686227873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2916: u = 11427 + 2916*32768 = 95562915, B = 55044239122, arrivals 177/299. -/
theorem cell14_arrivals :
    iter 177 55044239122 = 1 ∧ iter 299 495398152097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55044239122 ↔ P 495398152097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 298, value 2. -/
theorem cell14_meet : iter 298 55044239122 = iter 298 495398152097 := by
  decide +kernel
/-- Cell 16 at j = 2916: u = 27811 + 2916*131072 = 382233763, B = 220166647570, arrivals 190/190. -/
theorem cell16_arrivals :
    iter 190 220166647570 = 1 ∧ iter 190 1981499828129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220166647570 ↔ P 1981499828129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 165684971. -/
theorem cell16_meet : iter 50 220166647570 = iter 50 1981499828129 := by
  decide +kernel
/-- Cell 17 at j = 2916: u = 224419 + 2916*262144 = 764636323, B = 440430522130, arrivals 123/199. -/
theorem cell17_arrivals :
    iter 123 440430522130 = 1 ∧ iter 199 3963874699169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440430522130 ↔ P 3963874699169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 440430522130 = iter 198 3963874699169 := by
  decide +kernel
/-- Cell 18 at j = 2916: u = 93347 + 2916*524288 = 1528917155, B = 880656281362, arrivals 116/124. -/
theorem cell18_arrivals :
    iter 116 880656281362 = 1 ∧ iter 124 7925906532257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880656281362 ↔ P 7925906532257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 123, value 2. -/
theorem cell18_meet : iter 123 880656281362 = iter 123 7925906532257 := by
  decide +kernel
/-- Cell 28 at j = 2916: u = 409824419 + 2916*452984832 = 1321313594531, B = 761076630449938, arrivals 205/262. -/
theorem cell28_arrivals :
    iter 205 761076630449938 = 1 ∧ iter 262 6849689674049441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761076630449938 ↔ P 6849689674049441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 761076630449938 ≠ iter k 6849689674049441 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2916: [0, 2, 9, 10, 11, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3359314 ≠ iter k 30233825 ∧
    iter k 13441042 ≠ iter k 120969377 ∧
    iter k 1720315666 ≠ iter k 15482840993 ∧
    iter k 3439947538 ≠ iter k 30959527841 ∧
    iter k 6880390930 ≠ iter k 61923518369 ∧
    iter k 13763637010 ≠ iter k 123872733089 ∧
    iter k 27520691986 ≠ iter k 247686227873 ∧
    iter k 761076630449938 ≠ iter k 6849689674049441 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2916
