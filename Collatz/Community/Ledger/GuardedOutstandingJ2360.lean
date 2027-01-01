set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2360.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2360, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2360 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2360.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2360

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










/-- Cell 0 at j = 2360: u = 0 + 2360*2 = 4720, B = 2718802, arrivals 104/104. -/
theorem cell0_arrivals :
    iter 104 2718802 = 1 ∧ iter 104 24469217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2718802 ↔ P 24469217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 172244. -/
theorem cell0_meet : iter 23 2718802 = iter 23 24469217 := by
  decide +kernel
/-- Cell 1 at j = 2360: u = 1 + 2360*4 = 9441, B = 5438098, arrivals 94/75. -/
theorem cell1_arrivals :
    iter 94 5438098 = 1 ∧ iter 75 48942881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5438098 ↔ P 48942881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5438098 ≠ iter k 48942881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2360: u = 7 + 2360*8 = 18887, B = 10878994, arrivals 106/133. -/
theorem cell2_arrivals :
    iter 106 10878994 = 1 ∧ iter 133 97910945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10878994 ↔ P 97910945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10878994 ≠ iter k 97910945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2360: u = 11 + 2360*16 = 37771, B = 21756178, arrivals 172/96. -/
theorem cell3_arrivals :
    iter 172 21756178 = 1 ∧ iter 96 195805601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21756178 ↔ P 195805601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 171, value 2. -/
theorem cell3_meet : iter 171 21756178 = iter 171 195805601 := by
  decide +kernel
/-- Cell 4 at j = 2360: u = 19 + 2360*32 = 75539, B = 43510546, arrivals 135/162. -/
theorem cell4_arrivals :
    iter 135 43510546 = 1 ∧ iter 162 391594913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43510546 ↔ P 391594913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43510546 ≠ iter k 391594913 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2360: u = 3 + 2360*64 = 151043, B = 87000850, arrivals 163/136. -/
theorem cell5_arrivals :
    iter 163 87000850 = 1 ∧ iter 136 783007649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87000850 ↔ P 783007649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 87000850 ≠ iter k 783007649 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2360: u = 99 + 2360*128 = 302179, B = 174055186, arrivals 221/194. -/
theorem cell6_arrivals :
    iter 221 174055186 = 1 ∧ iter 194 1566496673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174055186 ↔ P 1566496673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 174055186 ≠ iter k 1566496673 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2360: u = 35 + 2360*256 = 604195, B = 348016402, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 348016402 = 1 ∧ iter 138 3132147617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348016402 ↔ P 3132147617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34840937. -/
theorem cell7_meet : iter 16 348016402 = iter 16 3132147617 := by
  decide +kernel
/-- Cell 8 at j = 2360: u = 419 + 2360*512 = 1208739, B = 696233746, arrivals 139/139. -/
theorem cell8_arrivals :
    iter 139 696233746 = 1 ∧ iter 139 6266103713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 696233746 ↔ P 6266103713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 52276493. -/
theorem cell8_meet : iter 18 696233746 = iter 18 6266103713 := by
  decide +kernel
/-- Cell 9 at j = 2360: u = 675 + 2360*1024 = 2417315, B = 1392373522, arrivals 102/243. -/
theorem cell9_arrivals :
    iter 102 1392373522 = 1 ∧ iter 243 12531361697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1392373522 ↔ P 12531361697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1392373522 ≠ iter k 12531361697 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2360: u = 163 + 2360*2048 = 4833443, B = 2784063250, arrivals 160/168. -/
theorem cell10_arrivals :
    iter 160 2784063250 = 1 ∧ iter 168 25056569249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2784063250 ↔ P 25056569249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 2784063250 = iter 167 25056569249 := by
  decide +kernel
/-- Cell 11 at j = 2360: u = 1187 + 2360*4096 = 9667747, B = 5568622354, arrivals 169/283. -/
theorem cell11_arrivals :
    iter 169 5568622354 = 1 ∧ iter 283 50117601185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5568622354 ↔ P 50117601185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 282, value 2. -/
theorem cell11_meet : iter 282 5568622354 = iter 282 50117601185 := by
  decide +kernel
/-- Cell 12 at j = 2360: u = 7331 + 2360*8192 = 19340451, B = 11140099858, arrivals 162/200. -/
theorem cell12_arrivals :
    iter 162 11140099858 = 1 ∧ iter 200 100260898721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11140099858 ↔ P 100260898721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 199, value 2. -/
theorem cell12_meet : iter 199 11140099858 = iter 199 100260898721 := by
  decide +kernel
/-- Cell 13 at j = 2360: u = 3235 + 2360*16384 = 38669475, B = 22273617682, arrivals 171/255. -/
theorem cell13_arrivals :
    iter 171 22273617682 = 1 ∧ iter 255 200462559137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22273617682 ↔ P 200462559137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 254, value 2. -/
theorem cell13_meet : iter 254 22273617682 = iter 254 200462559137 := by
  decide +kernel
/-- Cell 14 at j = 2360: u = 11427 + 2360*32768 = 77343907, B = 44550090514, arrivals 164/172. -/
theorem cell14_arrivals :
    iter 164 44550090514 = 1 ∧ iter 172 400950814625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44550090514 ↔ P 400950814625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 171, value 2. -/
theorem cell14_meet : iter 171 44550090514 = iter 171 400950814625 := by
  decide +kernel
/-- Cell 16 at j = 2360: u = 27811 + 2360*131072 = 309357731, B = 178190053138, arrivals 174/174. -/
theorem cell16_arrivals :
    iter 174 178190053138 = 1 ∧ iter 174 1603710478241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178190053138 ↔ P 1603710478241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 90, value 3827216. -/
theorem cell16_meet : iter 90 178190053138 = iter 90 1603710478241 := by
  decide +kernel
/-- Cell 17 at j = 2360: u = 224419 + 2360*262144 = 618884259, B = 356477333266, arrivals 148/159. -/
theorem cell17_arrivals :
    iter 148 356477333266 = 1 ∧ iter 159 3208295999393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356477333266 ↔ P 3208295999393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 356477333266 ≠ iter k 3208295999393 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2360: u = 93347 + 2360*524288 = 1237413027, B = 712749903634, arrivals 111/168. -/
theorem cell18_arrivals :
    iter 111 712749903634 = 1 ∧ iter 168 6414749132705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 712749903634 ↔ P 6414749132705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 712749903634 ≠ iter k 6414749132705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2360: u = 409824419 + 2360*452984832 = 1069454027939, B = 616005520092946, arrivals 211/211. -/
theorem cell28_arrivals :
    iter 211 616005520092946 = 1 ∧ iter 211 5544049680836513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616005520092946 ↔ P 5544049680836513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 81395169158. -/
theorem cell28_meet : iter 43 616005520092946 = iter 43 5544049680836513 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2360: [1, 2, 4, 5, 6, 9, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5438098 ≠ iter k 48942881 ∧
    iter k 10878994 ≠ iter k 97910945 ∧
    iter k 43510546 ≠ iter k 391594913 ∧
    iter k 87000850 ≠ iter k 783007649 ∧
    iter k 174055186 ≠ iter k 1566496673 ∧
    iter k 1392373522 ≠ iter k 12531361697 ∧
    iter k 356477333266 ≠ iter k 3208295999393 ∧
    iter k 712749903634 ≠ iter k 6414749132705 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2360
