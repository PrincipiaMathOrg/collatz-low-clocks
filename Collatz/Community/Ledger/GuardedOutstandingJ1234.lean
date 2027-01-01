set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1234.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1234, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1234 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1234.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1234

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










/-- Cell 0 at j = 1234: u = 0 + 1234*2 = 2468, B = 1421650, arrivals 73/100. -/
theorem cell0_arrivals :
    iter 73 1421650 = 1 ∧ iter 100 12794849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1421650 ↔ P 12794849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1421650 ≠ iter k 12794849 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1234: u = 1 + 1234*4 = 4937, B = 2843794, arrivals 139/153. -/
theorem cell1_arrivals :
    iter 139 2843794 = 1 ∧ iter 153 25594145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2843794 ↔ P 25594145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 2843794 = iter 152 25594145 := by
  decide +kernel
/-- Cell 2 at j = 1234: u = 7 + 1234*8 = 9879, B = 5690386, arrivals 70/140. -/
theorem cell2_arrivals :
    iter 70 5690386 = 1 ∧ iter 140 51213473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5690386 ↔ P 51213473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 5690386 = iter 139 51213473 := by
  decide +kernel
/-- Cell 3 at j = 1234: u = 11 + 1234*16 = 19755, B = 11378962, arrivals 87/187. -/
theorem cell3_arrivals :
    iter 87 11378962 = 1 ∧ iter 187 102410657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11378962 ↔ P 102410657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 186, value 2. -/
theorem cell3_meet : iter 186 11378962 = iter 186 102410657 := by
  decide +kernel
/-- Cell 4 at j = 1234: u = 19 + 1234*32 = 39507, B = 22756114, arrivals 161/245. -/
theorem cell4_arrivals :
    iter 161 22756114 = 1 ∧ iter 245 204805025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22756114 ↔ P 204805025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 244, value 2. -/
theorem cell4_meet : iter 244 22756114 = iter 244 204805025 := by
  decide +kernel
/-- Cell 5 at j = 1234: u = 3 + 1234*64 = 78979, B = 45491986, arrivals 173/173. -/
theorem cell5_arrivals :
    iter 173 45491986 = 1 ∧ iter 173 409427873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45491986 ↔ P 409427873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 50, value 924338. -/
theorem cell5_meet : iter 50 45491986 = iter 50 409427873 := by
  decide +kernel
/-- Cell 6 at j = 1234: u = 99 + 1234*128 = 158051, B = 91037458, arrivals 182/182. -/
theorem cell6_arrivals :
    iter 182 91037458 = 1 ∧ iter 182 819337121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91037458 ↔ P 819337121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 48, value 7399046. -/
theorem cell6_meet : iter 48 91037458 = iter 48 819337121 := by
  decide +kernel
/-- Cell 7 at j = 1234: u = 35 + 1234*256 = 315939, B = 181980946, arrivals 107/75. -/
theorem cell7_arrivals :
    iter 107 181980946 = 1 ∧ iter 75 1637828513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181980946 ↔ P 1637828513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 106, value 2. -/
theorem cell7_meet : iter 106 181980946 = iter 106 1637828513 := by
  decide +kernel
/-- Cell 8 at j = 1234: u = 419 + 1234*512 = 632227, B = 364162834, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 364162834 = 1 ∧ iter 138 3277465505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364162834 ↔ P 3277465505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 61521869. -/
theorem cell8_meet : iter 20 364162834 = iter 20 3277465505 := by
  decide +kernel
/-- Cell 9 at j = 1234: u = 675 + 1234*1024 = 1264291, B = 728231698, arrivals 147/250. -/
theorem cell9_arrivals :
    iter 147 728231698 = 1 ∧ iter 250 6554085281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 728231698 ↔ P 6554085281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 728231698 ≠ iter k 6554085281 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1234: u = 163 + 1234*2048 = 2527395, B = 1455779602, arrivals 148/129. -/
theorem cell10_arrivals :
    iter 148 1455779602 = 1 ∧ iter 129 13102016417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1455779602 ↔ P 13102016417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1455779602 ≠ iter k 13102016417 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1234: u = 1187 + 1234*4096 = 5055651, B = 2912055058, arrivals 160/252. -/
theorem cell11_arrivals :
    iter 160 2912055058 = 1 ∧ iter 252 26208495521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2912055058 ↔ P 26208495521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 251, value 2. -/
theorem cell11_meet : iter 251 2912055058 = iter 251 26208495521 := by
  decide +kernel
/-- Cell 12 at j = 1234: u = 7331 + 1234*8192 = 10116259, B = 5826965266, arrivals 115/115. -/
theorem cell12_arrivals :
    iter 115 5826965266 = 1 ∧ iter 115 52442687393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5826965266 ↔ P 52442687393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 42, value 4619636. -/
theorem cell12_meet : iter 42 5826965266 = iter 42 52442687393 := by
  decide +kernel
/-- Cell 13 at j = 1234: u = 3235 + 1234*16384 = 20221091, B = 11647348498, arrivals 116/200. -/
theorem cell13_arrivals :
    iter 116 11647348498 = 1 ∧ iter 200 104826136481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11647348498 ↔ P 104826136481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 11647348498 = iter 199 104826136481 := by
  decide +kernel
/-- Cell 14 at j = 1234: u = 11427 + 1234*32768 = 40447139, B = 23297552146, arrivals 163/163. -/
theorem cell14_arrivals :
    iter 163 23297552146 = 1 ∧ iter 163 209677969313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23297552146 ↔ P 209677969313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 74, value 4998269. -/
theorem cell14_meet : iter 74 23297552146 = iter 74 209677969313 := by
  decide +kernel
/-- Cell 16 at j = 1234: u = 27811 + 1234*131072 = 161770659, B = 93179899666, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 93179899666 = 1 ∧ iter 119 838619096993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93179899666 ↔ P 838619096993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 13851245. -/
theorem cell16_meet : iter 46 93179899666 = iter 46 838619096993 := by
  decide +kernel
/-- Cell 17 at j = 1234: u = 224419 + 1234*262144 = 323710115, B = 186457026322, arrivals 155/155. -/
theorem cell17_arrivals :
    iter 155 186457026322 = 1 ∧ iter 155 1678113236897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186457026322 ↔ P 1678113236897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 53, value 5846543. -/
theorem cell17_meet : iter 53 186457026322 = iter 53 1678113236897 := by
  decide +kernel
/-- Cell 18 at j = 1234: u = 93347 + 1234*524288 = 647064739, B = 372709289746, arrivals 186/202. -/
theorem cell18_arrivals :
    iter 186 372709289746 = 1 ∧ iter 202 3354383607713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372709289746 ↔ P 3354383607713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 372709289746 = iter 201 3354383607713 := by
  decide +kernel
/-- Cell 28 at j = 1234: u = 409824419 + 1234*452984832 = 559393107107, B = 322210429693714, arrivals 264/302. -/
theorem cell28_arrivals :
    iter 264 322210429693714 = 1 ∧ iter 302 2899893867243425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322210429693714 ↔ P 2899893867243425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 301, value 2. -/
theorem cell28_meet : iter 301 322210429693714 = iter 301 2899893867243425 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1234: [0, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1421650 ≠ iter k 12794849 ∧
    iter k 728231698 ≠ iter k 6554085281 ∧
    iter k 1455779602 ≠ iter k 13102016417 :=
  ⟨cell0_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ1234
