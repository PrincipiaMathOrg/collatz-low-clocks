set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1268.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1268, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1268 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1268.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1268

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










/-- Cell 0 at j = 1268: u = 0 + 1268*2 = 2536, B = 1460818, arrivals 146/100. -/
theorem cell0_arrivals :
    iter 146 1460818 = 1 ∧ iter 100 13147361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1460818 ↔ P 13147361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 1460818 = iter 145 13147361 := by
  decide +kernel
/-- Cell 1 at j = 1268: u = 1 + 1268*4 = 5073, B = 2922130, arrivals 120/74. -/
theorem cell1_arrivals :
    iter 120 2922130 = 1 ∧ iter 74 26299169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2922130 ↔ P 26299169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 2922130 = iter 119 26299169 := by
  decide +kernel
/-- Cell 2 at j = 1268: u = 7 + 1268*8 = 10151, B = 5847058, arrivals 67/102. -/
theorem cell2_arrivals :
    iter 67 5847058 = 1 ∧ iter 102 52623521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5847058 ↔ P 52623521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5847058 ≠ iter k 52623521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1268: u = 11 + 1268*16 = 20299, B = 11692306, arrivals 133/133. -/
theorem cell3_arrivals :
    iter 133 11692306 = 1 ∧ iter 133 105230753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11692306 ↔ P 105230753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 45, value 2534105. -/
theorem cell3_meet : iter 45 11692306 = iter 45 105230753 := by
  decide +kernel
/-- Cell 4 at j = 1268: u = 19 + 1268*32 = 40595, B = 23382802, arrivals 207/123. -/
theorem cell4_arrivals :
    iter 207 23382802 = 1 ∧ iter 123 210445217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23382802 ↔ P 210445217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 206, value 2. -/
theorem cell4_meet : iter 206 23382802 = iter 206 210445217 := by
  decide +kernel
/-- Cell 5 at j = 1268: u = 3 + 1268*64 = 81155, B = 46745362, arrivals 105/70. -/
theorem cell5_arrivals :
    iter 105 46745362 = 1 ∧ iter 70 420708257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46745362 ↔ P 420708257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 46745362 ≠ iter k 420708257 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1268: u = 99 + 1268*128 = 162403, B = 93544210, arrivals 136/120. -/
theorem cell6_arrivals :
    iter 136 93544210 = 1 ∧ iter 120 841897889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93544210 ↔ P 841897889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 93544210 = iter 135 841897889 := by
  decide +kernel
/-- Cell 7 at j = 1268: u = 35 + 1268*256 = 324643, B = 186994450, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 186994450 = 1 ∧ iter 118 1682950049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186994450 ↔ P 1682950049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18720560. -/
theorem cell7_meet : iter 16 186994450 = iter 16 1682950049 := by
  decide +kernel
/-- Cell 8 at j = 1268: u = 419 + 1268*512 = 649635, B = 374189842, arrivals 211/119. -/
theorem cell8_arrivals :
    iter 211 374189842 = 1 ∧ iter 119 3367708577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374189842 ↔ P 3367708577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 210, value 2. -/
theorem cell8_meet : iter 210 374189842 = iter 210 3367708577 := by
  decide +kernel
/-- Cell 9 at j = 1268: u = 675 + 1268*1024 = 1299107, B = 748285714, arrivals 239/204. -/
theorem cell9_arrivals :
    iter 239 748285714 = 1 ∧ iter 204 6734571425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 748285714 ↔ P 6734571425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 748285714 ≠ iter k 6734571425 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1268: u = 163 + 1268*2048 = 2597027, B = 1495887634, arrivals 110/148. -/
theorem cell10_arrivals :
    iter 110 1495887634 = 1 ∧ iter 148 13462988705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1495887634 ↔ P 13462988705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 1495887634 = iter 147 13462988705 := by
  decide +kernel
/-- Cell 11 at j = 1268: u = 1187 + 1268*4096 = 5194915, B = 2992271122, arrivals 179/179. -/
theorem cell11_arrivals :
    iter 179 2992271122 = 1 ∧ iter 179 26930440097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2992271122 ↔ P 26930440097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 31594745. -/
theorem cell11_meet : iter 24 2992271122 = iter 24 26930440097 := by
  decide +kernel
/-- Cell 12 at j = 1268: u = 7331 + 1268*8192 = 10394787, B = 5987397394, arrivals 77/158. -/
theorem cell12_arrivals :
    iter 77 5987397394 = 1 ∧ iter 158 53886576545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5987397394 ↔ P 53886576545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5987397394 ≠ iter k 53886576545 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1268: u = 3235 + 1268*16384 = 20778147, B = 11968212754, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 11968212754 = 1 ∧ iter 181 107713914785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11968212754 ↔ P 107713914785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 61, value 86560994. -/
theorem cell13_meet : iter 61 11968212754 = iter 61 107713914785 := by
  decide +kernel
/-- Cell 14 at j = 1268: u = 11427 + 1268*32768 = 41561251, B = 23939280658, arrivals 217/117. -/
theorem cell14_arrivals :
    iter 217 23939280658 = 1 ∧ iter 117 215453525921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23939280658 ↔ P 215453525921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 216, value 2. -/
theorem cell14_meet : iter 216 23939280658 = iter 216 215453525921 := by
  decide +kernel
/-- Cell 16 at j = 1268: u = 27811 + 1268*131072 = 166227107, B = 95746813714, arrivals 154/184. -/
theorem cell16_arrivals :
    iter 154 95746813714 = 1 ∧ iter 184 861721323425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95746813714 ↔ P 861721323425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 95746813714 = iter 183 861721323425 := by
  decide +kernel
/-- Cell 17 at j = 1268: u = 224419 + 1268*262144 = 332623011, B = 191590854418, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 191590854418 = 1 ∧ iter 174 1724317689761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191590854418 ↔ P 1724317689761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 63, value 158402. -/
theorem cell17_meet : iter 63 191590854418 = iter 63 1724317689761 := by
  decide +kernel
/-- Cell 18 at j = 1268: u = 93347 + 1268*524288 = 664890531, B = 382976945938, arrivals 118/118. -/
theorem cell18_arrivals :
    iter 118 382976945938 = 1 ∧ iter 118 3446792513441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382976945938 ↔ P 3446792513441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 70, value 66791. -/
theorem cell18_meet : iter 70 382976945938 = iter 70 3446792513441 := by
  decide +kernel
/-- Cell 28 at j = 1268: u = 409824419 + 1268*452984832 = 574794591395, B = 331081684643602, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 331081684643602 = 1 ∧ iter 188 2979735161792417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331081684643602 ↔ P 2979735161792417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 332204474531. -/
theorem cell28_meet : iter 48 331081684643602 = iter 48 2979735161792417 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1268: [2, 5, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5847058 ≠ iter k 52623521 ∧
    iter k 46745362 ≠ iter k 420708257 ∧
    iter k 748285714 ≠ iter k 6734571425 ∧
    iter k 5987397394 ≠ iter k 53886576545 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1268
