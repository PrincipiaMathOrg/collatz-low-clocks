set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 893.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 893, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 893 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 893.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ893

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










/-- Cell 0 at j = 893: u = 0 + 893*2 = 1786, B = 1028818, arrivals 71/147. -/
theorem cell0_arrivals :
    iter 71 1028818 = 1 ∧ iter 147 9259361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028818 ↔ P 9259361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 1028818 = iter 146 9259361 := by
  decide +kernel
/-- Cell 1 at j = 893: u = 1 + 893*4 = 3573, B = 2058130, arrivals 129/175. -/
theorem cell1_arrivals :
    iter 129 2058130 = 1 ∧ iter 175 18523169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2058130 ↔ P 18523169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 174, value 2. -/
theorem cell1_meet : iter 174 2058130 = iter 174 18523169 := by
  decide +kernel
/-- Cell 2 at j = 893: u = 7 + 893*8 = 7151, B = 4119058, arrivals 130/195. -/
theorem cell2_arrivals :
    iter 130 4119058 = 1 ∧ iter 195 37071521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4119058 ↔ P 37071521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4119058 ≠ iter k 37071521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 893: u = 11 + 893*16 = 14299, B = 8236306, arrivals 131/169. -/
theorem cell3_arrivals :
    iter 131 8236306 = 1 ∧ iter 169 74126753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8236306 ↔ P 74126753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 168, value 2. -/
theorem cell3_meet : iter 168 8236306 = iter 168 74126753 := by
  decide +kernel
/-- Cell 4 at j = 893: u = 19 + 893*32 = 28595, B = 16470802, arrivals 151/159. -/
theorem cell4_arrivals :
    iter 151 16470802 = 1 ∧ iter 159 148237217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16470802 ↔ P 148237217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 16470802 = iter 158 148237217 := by
  decide +kernel
/-- Cell 5 at j = 893: u = 3 + 893*64 = 57155, B = 32921362, arrivals 141/171. -/
theorem cell5_arrivals :
    iter 141 32921362 = 1 ∧ iter 171 296292257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32921362 ↔ P 296292257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 170, value 2. -/
theorem cell5_meet : iter 170 32921362 = iter 170 296292257 := by
  decide +kernel
/-- Cell 6 at j = 893: u = 99 + 893*128 = 114403, B = 65896210, arrivals 172/145. -/
theorem cell6_arrivals :
    iter 172 65896210 = 1 ∧ iter 145 593065889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65896210 ↔ P 593065889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 65896210 ≠ iter k 593065889 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 893: u = 35 + 893*256 = 228643, B = 131698450, arrivals 81/97. -/
theorem cell7_arrivals :
    iter 81 131698450 = 1 ∧ iter 97 1185286049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131698450 ↔ P 1185286049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 96, value 2. -/
theorem cell7_meet : iter 96 131698450 = iter 96 1185286049 := by
  decide +kernel
/-- Cell 8 at j = 893: u = 419 + 893*512 = 457635, B = 263597842, arrivals 117/155. -/
theorem cell8_arrivals :
    iter 117 263597842 = 1 ∧ iter 155 2372380577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263597842 ↔ P 2372380577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 154, value 2. -/
theorem cell8_meet : iter 154 263597842 = iter 154 2372380577 := by
  decide +kernel
/-- Cell 9 at j = 893: u = 675 + 893*1024 = 915107, B = 527101714, arrivals 99/110. -/
theorem cell9_arrivals :
    iter 99 527101714 = 1 ∧ iter 110 4743915425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527101714 ↔ P 4743915425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 527101714 ≠ iter k 4743915425 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 893: u = 163 + 893*2048 = 1829027, B = 1053519634, arrivals 157/119. -/
theorem cell10_arrivals :
    iter 157 1053519634 = 1 ∧ iter 119 9481676705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053519634 ↔ P 9481676705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 156, value 2. -/
theorem cell10_meet : iter 156 1053519634 = iter 156 9481676705 := by
  decide +kernel
/-- Cell 11 at j = 893: u = 1187 + 893*4096 = 3658915, B = 2107535122, arrivals 158/158. -/
theorem cell11_arrivals :
    iter 158 2107535122 = 1 ∧ iter 158 18967816097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2107535122 ↔ P 18967816097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 427740203. -/
theorem cell11_meet : iter 34 2107535122 = iter 34 18967816097 := by
  decide +kernel
/-- Cell 12 at j = 893: u = 7331 + 893*8192 = 7322787, B = 4217925394, arrivals 140/251. -/
theorem cell12_arrivals :
    iter 140 4217925394 = 1 ∧ iter 251 37961328545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4217925394 ↔ P 37961328545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4217925394 ≠ iter k 37961328545 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 893: u = 3235 + 893*16384 = 14634147, B = 8429268754, arrivals 198/198. -/
theorem cell13_arrivals :
    iter 198 8429268754 = 1 ∧ iter 198 75863418785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8429268754 ↔ P 75863418785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 98, value 515558. -/
theorem cell13_meet : iter 98 8429268754 = iter 98 75863418785 := by
  decide +kernel
/-- Cell 14 at j = 893: u = 11427 + 893*32768 = 29273251, B = 16861392658, arrivals 291/104. -/
theorem cell14_arrivals :
    iter 291 16861392658 = 1 ∧ iter 104 151752533921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16861392658 ↔ P 151752533921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16861392658 ≠ iter k 151752533921 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 893: u = 27811 + 893*131072 = 117075107, B = 67435261714, arrivals 125/228. -/
theorem cell16_arrivals :
    iter 125 67435261714 = 1 ∧ iter 228 606917355425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67435261714 ↔ P 606917355425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 67435261714 ≠ iter k 606917355425 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 893: u = 224419 + 893*262144 = 234319011, B = 134967750418, arrivals 153/140. -/
theorem cell17_arrivals :
    iter 153 134967750418 = 1 ∧ iter 140 1214709753761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134967750418 ↔ P 1214709753761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 134967750418 ≠ iter k 1214709753761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 893: u = 93347 + 893*524288 = 468282531, B = 269730737938, arrivals 154/203. -/
theorem cell18_arrivals :
    iter 154 269730737938 = 1 ∧ iter 203 2427576641441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269730737938 ↔ P 2427576641441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 269730737938 ≠ iter k 2427576641441 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 893: u = 409824419 + 893*452984832 = 404925279395, B = 233236960931602, arrivals 178/178. -/
theorem cell28_arrivals :
    iter 178 233236960931602 = 1 ∧ iter 178 2099132648384417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233236960931602 ↔ P 2099132648384417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 62, value 3470995334. -/
theorem cell28_meet : iter 62 233236960931602 = iter 62 2099132648384417 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 893: [2, 6, 9, 12, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4119058 ≠ iter k 37071521 ∧
    iter k 65896210 ≠ iter k 593065889 ∧
    iter k 527101714 ≠ iter k 4743915425 ∧
    iter k 4217925394 ≠ iter k 37961328545 ∧
    iter k 16861392658 ≠ iter k 151752533921 ∧
    iter k 67435261714 ≠ iter k 606917355425 ∧
    iter k 134967750418 ≠ iter k 1214709753761 ∧
    iter k 269730737938 ≠ iter k 2427576641441 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ893
