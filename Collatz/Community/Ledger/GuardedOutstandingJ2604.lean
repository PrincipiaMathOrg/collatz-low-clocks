set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2604.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2604, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2604 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2604.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2604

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










/-- Cell 0 at j = 2604: u = 0 + 2604*2 = 5208, B = 2999890, arrivals 166/109. -/
theorem cell0_arrivals :
    iter 166 2999890 = 1 ∧ iter 109 26999009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2999890 ↔ P 26999009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2999890 ≠ iter k 26999009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2604: u = 1 + 2604*4 = 10417, B = 6000274, arrivals 78/167. -/
theorem cell1_arrivals :
    iter 78 6000274 = 1 ∧ iter 167 54002465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6000274 ↔ P 54002465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6000274 ≠ iter k 54002465 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2604: u = 7 + 2604*8 = 20839, B = 12003346, arrivals 79/168. -/
theorem cell2_arrivals :
    iter 79 12003346 = 1 ∧ iter 168 108030113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12003346 ↔ P 108030113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12003346 ≠ iter k 108030113 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2604: u = 11 + 2604*16 = 41675, B = 24004882, arrivals 169/85. -/
theorem cell3_arrivals :
    iter 169 24004882 = 1 ∧ iter 85 216043937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24004882 ↔ P 216043937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 168, value 2. -/
theorem cell3_meet : iter 168 24004882 = iter 168 216043937 := by
  decide +kernel
/-- Cell 4 at j = 2604: u = 19 + 2604*32 = 83347, B = 48007954, arrivals 170/86. -/
theorem cell4_arrivals :
    iter 170 48007954 = 1 ∧ iter 86 432071585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48007954 ↔ P 432071585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 169, value 2. -/
theorem cell4_meet : iter 169 48007954 = iter 169 432071585 := by
  decide +kernel
/-- Cell 5 at j = 2604: u = 3 + 2604*64 = 166659, B = 95995666, arrivals 171/171. -/
theorem cell5_arrivals :
    iter 171 95995666 = 1 ∧ iter 171 863960993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95995666 ↔ P 863960993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 1282835. -/
theorem cell5_meet : iter 30 95995666 = iter 30 863960993 := by
  decide +kernel
/-- Cell 6 at j = 2604: u = 99 + 2604*128 = 333411, B = 192044818, arrivals 183/183. -/
theorem cell6_arrivals :
    iter 183 192044818 = 1 ∧ iter 183 1728403361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192044818 ↔ P 1728403361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 16222079. -/
theorem cell6_meet : iter 21 192044818 = iter 21 1728403361 := by
  decide +kernel
/-- Cell 7 at j = 2604: u = 35 + 2604*256 = 666659, B = 383995666, arrivals 200/200. -/
theorem cell7_arrivals :
    iter 200 383995666 = 1 ∧ iter 200 3455960993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383995666 ↔ P 3455960993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38442926. -/
theorem cell7_meet : iter 16 383995666 = iter 16 3455960993 := by
  decide +kernel
/-- Cell 8 at j = 2604: u = 419 + 2604*512 = 1333667, B = 768192274, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 768192274 = 1 ∧ iter 174 6913730465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768192274 ↔ P 6913730465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 62, value 102890. -/
theorem cell8_meet : iter 62 768192274 = iter 62 6913730465 := by
  decide +kernel
/-- Cell 9 at j = 2604: u = 675 + 2604*1024 = 2667171, B = 1536290578, arrivals 240/240. -/
theorem cell9_arrivals :
    iter 240 1536290578 = 1 ∧ iter 240 13826615201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1536290578 ↔ P 13826615201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 1463222. -/
theorem cell9_meet : iter 56 1536290578 = iter 56 13826615201 := by
  decide +kernel
/-- Cell 10 at j = 2604: u = 163 + 2604*2048 = 5333155, B = 3071897362, arrivals 176/176. -/
theorem cell10_arrivals :
    iter 176 3071897362 = 1 ∧ iter 176 27647076257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3071897362 ↔ P 27647076257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 88, value 3260. -/
theorem cell10_meet : iter 88 3071897362 = iter 88 27647076257 := by
  decide +kernel
/-- Cell 11 at j = 2604: u = 1187 + 2604*4096 = 10667171, B = 6144290578, arrivals 177/104. -/
theorem cell11_arrivals :
    iter 177 6144290578 = 1 ∧ iter 104 55298615201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6144290578 ↔ P 55298615201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6144290578 ≠ iter k 55298615201 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2604: u = 7331 + 2604*8192 = 21339299, B = 12291436306, arrivals 151/140. -/
theorem cell12_arrivals :
    iter 151 12291436306 = 1 ∧ iter 140 110622926753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12291436306 ↔ P 110622926753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12291436306 ≠ iter k 110622926753 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2604: u = 3235 + 2604*16384 = 42667171, B = 24576290578, arrivals 122/160. -/
theorem cell13_arrivals :
    iter 122 24576290578 = 1 ∧ iter 160 221186615201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24576290578 ↔ P 221186615201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 2. -/
theorem cell13_meet : iter 159 24576290578 = iter 159 221186615201 := by
  decide +kernel
/-- Cell 14 at j = 2604: u = 11427 + 2604*32768 = 85339299, B = 49155436306, arrivals 161/161. -/
theorem cell14_arrivals :
    iter 161 49155436306 = 1 ∧ iter 161 442398926753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49155436306 ↔ P 442398926753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 184749401. -/
theorem cell14_meet : iter 35 49155436306 = iter 35 442398926753 := by
  decide +kernel
/-- Cell 16 at j = 2604: u = 27811 + 2604*131072 = 341339299, B = 196611436306, arrivals 293/182. -/
theorem cell16_arrivals :
    iter 293 196611436306 = 1 ∧ iter 182 1769502926753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196611436306 ↔ P 1769502926753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 196611436306 ≠ iter k 1769502926753 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2604: u = 224419 + 2604*262144 = 682847395, B = 393320099602, arrivals 156/175. -/
theorem cell17_arrivals :
    iter 156 393320099602 = 1 ∧ iter 175 3539880896417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393320099602 ↔ P 3539880896417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 393320099602 ≠ iter k 3539880896417 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2604: u = 93347 + 2604*524288 = 1365339299, B = 786435436306, arrivals 184/165. -/
theorem cell18_arrivals :
    iter 184 786435436306 = 1 ∧ iter 165 7077918926753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786435436306 ↔ P 7077918926753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 786435436306 ≠ iter k 7077918926753 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2604: u = 409824419 + 2604*452984832 = 1179982326947, B = 679669820321554, arrivals 184/151. -/
theorem cell28_arrivals :
    iter 184 679669820321554 = 1 ∧ iter 151 6117028382893985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 679669820321554 ↔ P 6117028382893985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 679669820321554 ≠ iter k 6117028382893985 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2604: [0, 1, 2, 11, 12, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2999890 ≠ iter k 26999009 ∧
    iter k 6000274 ≠ iter k 54002465 ∧
    iter k 12003346 ≠ iter k 108030113 ∧
    iter k 6144290578 ≠ iter k 55298615201 ∧
    iter k 12291436306 ≠ iter k 110622926753 ∧
    iter k 196611436306 ≠ iter k 1769502926753 ∧
    iter k 393320099602 ≠ iter k 3539880896417 ∧
    iter k 786435436306 ≠ iter k 7077918926753 ∧
    iter k 679669820321554 ≠ iter k 6117028382893985 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2604
