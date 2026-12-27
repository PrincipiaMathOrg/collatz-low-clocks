set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3354.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3354, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3354 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3354.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3354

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










/-- Cell 0 at j = 3354: u = 0 + 3354*2 = 6708, B = 3863890, arrivals 122/160. -/
theorem cell0_arrivals :
    iter 122 3863890 = 1 ∧ iter 160 34775009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3863890 ↔ P 34775009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3863890 = iter 159 34775009 := by
  decide +kernel
/-- Cell 1 at j = 3354: u = 1 + 3354*4 = 13417, B = 7728274, arrivals 123/85. -/
theorem cell1_arrivals :
    iter 123 7728274 = 1 ∧ iter 85 69554465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7728274 ↔ P 69554465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 7728274 = iter 122 69554465 := by
  decide +kernel
/-- Cell 2 at j = 3354: u = 7 + 3354*8 = 26839, B = 15459346, arrivals 86/124. -/
theorem cell2_arrivals :
    iter 86 15459346 = 1 ∧ iter 124 139134113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15459346 ↔ P 139134113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 15459346 = iter 123 139134113 := by
  decide +kernel
/-- Cell 3 at j = 3354: u = 11 + 3354*16 = 53675, B = 30916882, arrivals 87/87. -/
theorem cell3_arrivals :
    iter 87 30916882 = 1 ∧ iter 87 278251937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30916882 ↔ P 278251937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 8814008. -/
theorem cell3_meet : iter 24 30916882 = iter 24 278251937 := by
  decide +kernel
/-- Cell 4 at j = 3354: u = 19 + 3354*32 = 107347, B = 61831954, arrivals 126/88. -/
theorem cell4_arrivals :
    iter 126 61831954 = 1 ∧ iter 88 556487585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61831954 ↔ P 556487585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 61831954 = iter 125 556487585 := by
  decide +kernel
/-- Cell 5 at j = 3354: u = 3 + 3354*64 = 214659, B = 123643666, arrivals 173/165. -/
theorem cell5_arrivals :
    iter 173 123643666 = 1 ∧ iter 165 1112792993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123643666 ↔ P 1112792993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 123643666 = iter 172 1112792993 := by
  decide +kernel
/-- Cell 6 at j = 3354: u = 99 + 3354*128 = 429411, B = 247340818, arrivals 128/315. -/
theorem cell6_arrivals :
    iter 128 247340818 = 1 ∧ iter 315 2226067361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247340818 ↔ P 2226067361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 247340818 ≠ iter k 2226067361 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3354: u = 35 + 3354*256 = 858659, B = 494587666, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 494587666 = 1 ∧ iter 167 4451288993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494587666 ↔ P 4451288993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 51, value 558299. -/
theorem cell7_meet : iter 51 494587666 = iter 51 4451288993 := by
  decide +kernel
/-- Cell 8 at j = 3354: u = 419 + 3354*512 = 1717667, B = 989376274, arrivals 160/130. -/
theorem cell8_arrivals :
    iter 160 989376274 = 1 ∧ iter 130 8904386465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989376274 ↔ P 8904386465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 989376274 = iter 159 8904386465 := by
  decide +kernel
/-- Cell 9 at j = 3354: u = 675 + 3354*1024 = 3435171, B = 1978658578, arrivals 150/131. -/
theorem cell9_arrivals :
    iter 150 1978658578 = 1 ∧ iter 131 17807927201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1978658578 ↔ P 17807927201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1978658578 ≠ iter k 17807927201 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3354: u = 163 + 3354*2048 = 6869155, B = 3956633362, arrivals 170/170. -/
theorem cell10_arrivals :
    iter 170 3956633362 = 1 ∧ iter 170 35609700257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3956633362 ↔ P 35609700257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 101, value 125. -/
theorem cell10_meet : iter 101 3956633362 = iter 101 35609700257 := by
  decide +kernel
/-- Cell 11 at j = 3354: u = 1187 + 3354*4096 = 13739171, B = 7913762578, arrivals 228/190. -/
theorem cell11_arrivals :
    iter 228 7913762578 = 1 ∧ iter 190 71223863201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7913762578 ↔ P 71223863201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 227, value 2. -/
theorem cell11_meet : iter 227 7913762578 = iter 227 71223863201 := by
  decide +kernel
/-- Cell 12 at j = 3354: u = 7331 + 3354*8192 = 27483299, B = 15830380306, arrivals 96/210. -/
theorem cell12_arrivals :
    iter 96 15830380306 = 1 ∧ iter 210 142473422753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15830380306 ↔ P 142473422753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 209, value 2. -/
theorem cell12_meet : iter 209 15830380306 = iter 209 142473422753 := by
  decide +kernel
/-- Cell 13 at j = 3354: u = 3235 + 3354*16384 = 54955171, B = 31654178578, arrivals 135/162. -/
theorem cell13_arrivals :
    iter 135 31654178578 = 1 ∧ iter 162 284887607201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31654178578 ↔ P 284887607201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31654178578 ≠ iter k 284887607201 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3354: u = 11427 + 3354*32768 = 109915299, B = 63311212306, arrivals 220/239. -/
theorem cell14_arrivals :
    iter 220 63311212306 = 1 ∧ iter 239 569800910753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63311212306 ↔ P 569800910753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63311212306 ≠ iter k 569800910753 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3354: u = 27811 + 3354*131072 = 439643299, B = 253234540306, arrivals 241/241. -/
theorem cell16_arrivals :
    iter 241 253234540306 = 1 ∧ iter 241 2279110862753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253234540306 ↔ P 2279110862753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 301147652. -/
theorem cell16_meet : iter 43 253234540306 = iter 43 2279110862753 := by
  decide +kernel
/-- Cell 17 at j = 3354: u = 224419 + 3354*262144 = 879455395, B = 506566307602, arrivals 139/242. -/
theorem cell17_arrivals :
    iter 139 506566307602 = 1 ∧ iter 242 4559096768417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506566307602 ↔ P 4559096768417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 506566307602 ≠ iter k 4559096768417 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3354: u = 93347 + 3354*524288 = 1758555299, B = 1012927852306, arrivals 140/140. -/
theorem cell18_arrivals :
    iter 140 1012927852306 = 1 ∧ iter 140 9116350670753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012927852306 ↔ P 9116350670753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 84, value 212222. -/
theorem cell18_meet : iter 84 1012927852306 = iter 84 9116350670753 := by
  decide +kernel
/-- Cell 28 at j = 3354: u = 409824419 + 3354*452984832 = 1519720950947, B = 875359267745554, arrivals 194/191. -/
theorem cell28_arrivals :
    iter 194 875359267745554 = 1 ∧ iter 191 7878233409709985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 875359267745554 ↔ P 7878233409709985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 875359267745554 ≠ iter k 7878233409709985 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3354: [6, 9, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 247340818 ≠ iter k 2226067361 ∧
    iter k 1978658578 ≠ iter k 17807927201 ∧
    iter k 31654178578 ≠ iter k 284887607201 ∧
    iter k 63311212306 ≠ iter k 569800910753 ∧
    iter k 506566307602 ≠ iter k 4559096768417 ∧
    iter k 875359267745554 ≠ iter k 7878233409709985 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3354
