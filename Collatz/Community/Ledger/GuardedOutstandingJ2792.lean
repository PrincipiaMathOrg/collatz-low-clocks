set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2792.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2792, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2792 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2792.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2792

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










/-- Cell 0 at j = 2792: u = 0 + 2792*2 = 5584, B = 3216466, arrivals 90/98. -/
theorem cell0_arrivals :
    iter 90 3216466 = 1 ∧ iter 98 28948193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3216466 ↔ P 28948193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 97, value 2. -/
theorem cell0_meet : iter 97 3216466 = iter 97 28948193 := by
  decide +kernel
/-- Cell 1 at j = 2792: u = 1 + 2792*4 = 11169, B = 6433426, arrivals 99/99. -/
theorem cell1_arrivals :
    iter 99 6433426 = 1 ∧ iter 99 57900833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6433426 ↔ P 57900833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 2153. -/
theorem cell1_meet : iter 48 6433426 = iter 48 57900833 := by
  decide +kernel
/-- Cell 2 at j = 2792: u = 7 + 2792*8 = 22343, B = 12869650, arrivals 157/157. -/
theorem cell2_arrivals :
    iter 157 12869650 = 1 ∧ iter 157 115826849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12869650 ↔ P 115826849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 80, value 389. -/
theorem cell2_meet : iter 80 12869650 = iter 80 115826849 := by
  decide +kernel
/-- Cell 3 at j = 2792: u = 11 + 2792*16 = 44683, B = 25737490, arrivals 101/158. -/
theorem cell3_arrivals :
    iter 101 25737490 = 1 ∧ iter 158 231637409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25737490 ↔ P 231637409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25737490 ≠ iter k 231637409 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2792: u = 19 + 2792*32 = 89363, B = 51473170, arrivals 140/140. -/
theorem cell4_arrivals :
    iter 140 51473170 = 1 ∧ iter 140 463258529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51473170 ↔ P 463258529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 1958789. -/
theorem cell4_meet : iter 38 51473170 = iter 38 463258529 := by
  decide +kernel
/-- Cell 5 at j = 2792: u = 3 + 2792*64 = 178691, B = 102926098, arrivals 103/103. -/
theorem cell5_arrivals :
    iter 103 102926098 = 1 ∧ iter 103 926334881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102926098 ↔ P 926334881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 61, value 9191. -/
theorem cell5_meet : iter 61 102926098 = iter 61 926334881 := by
  decide +kernel
/-- Cell 6 at j = 2792: u = 99 + 2792*128 = 357475, B = 205905682, arrivals 72/161. -/
theorem cell6_arrivals :
    iter 72 205905682 = 1 ∧ iter 161 1853151137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205905682 ↔ P 1853151137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 205905682 ≠ iter k 1853151137 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2792: u = 35 + 2792*256 = 714787, B = 411717394, arrivals 78/78. -/
theorem cell7_arrivals :
    iter 78 411717394 = 1 ∧ iter 78 3705456545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411717394 ↔ P 3705456545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41218229. -/
theorem cell7_meet : iter 16 411717394 = iter 16 3705456545 := by
  decide +kernel
/-- Cell 8 at j = 2792: u = 419 + 2792*512 = 1429923, B = 823635730, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 823635730 = 1 ∧ iter 125 7412721569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823635730 ↔ P 7412721569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 61842431. -/
theorem cell8_meet : iter 18 823635730 = iter 18 7412721569 := by
  decide +kernel
/-- Cell 9 at j = 2792: u = 675 + 2792*1024 = 2859683, B = 1647177490, arrivals 194/194. -/
theorem cell9_arrivals :
    iter 194 1647177490 = 1 ∧ iter 194 14824597409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1647177490 ↔ P 14824597409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 52176575. -/
theorem cell9_meet : iter 24 1647177490 = iter 24 14824597409 := by
  decide +kernel
/-- Cell 10 at j = 2792: u = 163 + 2792*2048 = 5718179, B = 3293671186, arrivals 100/184. -/
theorem cell10_arrivals :
    iter 100 3293671186 = 1 ∧ iter 184 29643040673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3293671186 ↔ P 29643040673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 3293671186 = iter 183 29643040673 := by
  decide +kernel
/-- Cell 11 at j = 2792: u = 1187 + 2792*4096 = 11437219, B = 6587838226, arrivals 166/101. -/
theorem cell11_arrivals :
    iter 166 6587838226 = 1 ∧ iter 101 59290544033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6587838226 ↔ P 59290544033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6587838226 ≠ iter k 59290544033 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2792: u = 7331 + 2792*8192 = 22879395, B = 13178531602, arrivals 178/178. -/
theorem cell12_arrivals :
    iter 178 13178531602 = 1 ∧ iter 178 118606784417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13178531602 ↔ P 118606784417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 1154. -/
theorem cell12_meet : iter 155 13178531602 = iter 155 118606784417 := by
  decide +kernel
/-- Cell 13 at j = 2792: u = 3235 + 2792*16384 = 45747363, B = 26350481170, arrivals 252/252. -/
theorem cell13_arrivals :
    iter 252 26350481170 = 1 ∧ iter 252 237154330529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26350481170 ↔ P 237154330529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 87, value 4527704. -/
theorem cell13_meet : iter 87 26350481170 = iter 87 237154330529 := by
  decide +kernel
/-- Cell 14 at j = 2792: u = 11427 + 2792*32768 = 91499683, B = 52703817490, arrivals 112/180. -/
theorem cell14_arrivals :
    iter 112 52703817490 = 1 ∧ iter 180 474334357409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52703817490 ↔ P 474334357409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 179, value 2. -/
theorem cell14_meet : iter 179 52703817490 = iter 179 474334357409 := by
  decide +kernel
/-- Cell 16 at j = 2792: u = 27811 + 2792*131072 = 365980835, B = 210804961042, arrivals 133/182. -/
theorem cell16_arrivals :
    iter 133 210804961042 = 1 ∧ iter 182 1897244649377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210804961042 ↔ P 1897244649377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 210804961042 ≠ iter k 1897244649377 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2792: u = 224419 + 2792*262144 = 732130467, B = 421707149074, arrivals 183/183. -/
theorem cell17_arrivals :
    iter 183 421707149074 = 1 ∧ iter 183 3795364341665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421707149074 ↔ P 3795364341665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 65, value 190626779. -/
theorem cell17_meet : iter 65 421707149074 = iter 65 3795364341665 := by
  decide +kernel
/-- Cell 18 at j = 2792: u = 93347 + 2792*524288 = 1463905443, B = 843209535250, arrivals 184/154. -/
theorem cell18_arrivals :
    iter 184 843209535250 = 1 ∧ iter 154 7588885817249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843209535250 ↔ P 7588885817249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 843209535250 = iter 183 7588885817249 := by
  decide +kernel
/-- Cell 28 at j = 2792: u = 409824419 + 2792*452984832 = 1265143475363, B = 728722641809170, arrivals 270/159. -/
theorem cell28_arrivals :
    iter 270 728722641809170 = 1 ∧ iter 159 6558503776282529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 728722641809170 ↔ P 6558503776282529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 728722641809170 ≠ iter k 6558503776282529 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2792: [3, 6, 11, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 25737490 ≠ iter k 231637409 ∧
    iter k 205905682 ≠ iter k 1853151137 ∧
    iter k 6587838226 ≠ iter k 59290544033 ∧
    iter k 210804961042 ≠ iter k 1897244649377 ∧
    iter k 728722641809170 ≠ iter k 6558503776282529 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2792
