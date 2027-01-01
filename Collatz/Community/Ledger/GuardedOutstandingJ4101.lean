set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4101.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4101, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4101 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4101.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4101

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










/-- Cell 0 at j = 4101: u = 0 + 4101*2 = 8202, B = 4724434, arrivals 70/146. -/
theorem cell0_arrivals :
    iter 70 4724434 = 1 ∧ iter 146 42519905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4724434 ↔ P 42519905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4724434 = iter 145 42519905 := by
  decide +kernel
/-- Cell 1 at j = 4101: u = 1 + 4101*4 = 16405, B = 9449362, arrivals 155/147. -/
theorem cell1_arrivals :
    iter 155 9449362 = 1 ∧ iter 147 85044257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9449362 ↔ P 85044257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 9449362 = iter 154 85044257 := by
  decide +kernel
/-- Cell 2 at j = 4101: u = 7 + 4101*8 = 32815, B = 18901522, arrivals 91/194. -/
theorem cell2_arrivals :
    iter 91 18901522 = 1 ∧ iter 194 170113697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18901522 ↔ P 170113697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18901522 ≠ iter k 170113697 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4101: u = 11 + 4101*16 = 65627, B = 37801234, arrivals 149/149. -/
theorem cell3_arrivals :
    iter 149 37801234 = 1 ∧ iter 149 340211105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37801234 ↔ P 340211105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 89, value 182. -/
theorem cell3_meet : iter 89 37801234 = iter 89 340211105 := by
  decide +kernel
/-- Cell 4 at j = 4101: u = 19 + 4101*32 = 131251, B = 75600658, arrivals 177/150. -/
theorem cell4_arrivals :
    iter 177 75600658 = 1 ∧ iter 150 680405921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75600658 ↔ P 680405921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75600658 ≠ iter k 680405921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4101: u = 3 + 4101*64 = 262467, B = 151181074, arrivals 151/216. -/
theorem cell5_arrivals :
    iter 151 151181074 = 1 ∧ iter 216 1360629665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151181074 ↔ P 1360629665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 151181074 ≠ iter k 1360629665 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4101: u = 99 + 4101*128 = 525027, B = 302415634, arrivals 122/122. -/
theorem cell6_arrivals :
    iter 122 302415634 = 1 ∧ iter 122 2721740705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302415634 ↔ P 2721740705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 47, value 1820648. -/
theorem cell6_meet : iter 47 302415634 = iter 47 2721740705 := by
  decide +kernel
/-- Cell 7 at j = 4101: u = 35 + 4101*256 = 1049891, B = 604737298, arrivals 218/218. -/
theorem cell7_arrivals :
    iter 218 604737298 = 1 ∧ iter 218 5442635681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604737298 ↔ P 5442635681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 129, value 2225. -/
theorem cell7_meet : iter 129 604737298 = iter 129 5442635681 := by
  decide +kernel
/-- Cell 8 at j = 4101: u = 419 + 4101*512 = 2100131, B = 1209675538, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1209675538 = 1 ∧ iter 154 10887079841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1209675538 ↔ P 10887079841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 94, value 182. -/
theorem cell8_meet : iter 94 1209675538 = iter 94 10887079841 := by
  decide +kernel
/-- Cell 9 at j = 4101: u = 675 + 4101*1024 = 4200099, B = 2419257106, arrivals 155/220. -/
theorem cell9_arrivals :
    iter 155 2419257106 = 1 ∧ iter 220 21773313953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2419257106 ↔ P 21773313953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2419257106 ≠ iter k 21773313953 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4101: u = 163 + 4101*2048 = 8399011, B = 4837830418, arrivals 183/221. -/
theorem cell10_arrivals :
    iter 183 4837830418 = 1 ∧ iter 221 43540473761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4837830418 ↔ P 43540473761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 220, value 2. -/
theorem cell10_meet : iter 220 4837830418 = iter 220 43540473761 := by
  decide +kernel
/-- Cell 11 at j = 4101: u = 1187 + 4101*4096 = 16798883, B = 9676156690, arrivals 157/184. -/
theorem cell11_arrivals :
    iter 157 9676156690 = 1 ∧ iter 184 87085410209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9676156690 ↔ P 87085410209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9676156690 ≠ iter k 87085410209 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4101: u = 7331 + 4101*8192 = 33602723, B = 19355168530, arrivals 101/204. -/
theorem cell12_arrivals :
    iter 101 19355168530 = 1 ∧ iter 204 174196516769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19355168530 ↔ P 174196516769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19355168530 ≠ iter k 174196516769 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4101: u = 3235 + 4101*16384 = 67194019, B = 38703755026, arrivals 224/205. -/
theorem cell13_arrivals :
    iter 224 38703755026 = 1 ∧ iter 205 348333795233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38703755026 ↔ P 348333795233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38703755026 ≠ iter k 348333795233 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4101: u = 11427 + 4101*32768 = 134392995, B = 77410365202, arrivals 214/206. -/
theorem cell14_arrivals :
    iter 214 77410365202 = 1 ∧ iter 206 696693286817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77410365202 ↔ P 696693286817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 213, value 2. -/
theorem cell14_meet : iter 213 77410365202 = iter 213 696693286817 := by
  decide +kernel
/-- Cell 16 at j = 4101: u = 27811 + 4101*131072 = 537554083, B = 309631151890, arrivals 132/292. -/
theorem cell16_arrivals :
    iter 132 309631151890 = 1 ∧ iter 292 2786680367009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309631151890 ↔ P 2786680367009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 291, value 2. -/
theorem cell16_meet : iter 291 309631151890 = iter 291 2786680367009 := by
  decide +kernel
/-- Cell 17 at j = 4101: u = 224419 + 4101*262144 = 1075276963, B = 619359530770, arrivals 163/247. -/
theorem cell17_arrivals :
    iter 163 619359530770 = 1 ∧ iter 247 5574235776929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619359530770 ↔ P 5574235776929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 246, value 2. -/
theorem cell17_meet : iter 246 619359530770 = iter 246 5574235776929 := by
  decide +kernel
/-- Cell 18 at j = 4101: u = 93347 + 4101*524288 = 2150198435, B = 1238514298642, arrivals 218/137. -/
theorem cell18_arrivals :
    iter 218 1238514298642 = 1 ∧ iter 137 11146628687777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1238514298642 ↔ P 11146628687777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1238514298642 ≠ iter k 11146628687777 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4101: u = 409824419 + 4101*452984832 = 1858100620451, B = 1070265957379858, arrivals 234/234. -/
theorem cell28_arrivals :
    iter 234 1070265957379858 = 1 ∧ iter 234 9632393616418721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070265957379858 ↔ P 9632393616418721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 94278893942. -/
theorem cell28_meet : iter 42 1070265957379858 = iter 42 9632393616418721 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4101: [2, 4, 5, 9, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18901522 ≠ iter k 170113697 ∧
    iter k 75600658 ≠ iter k 680405921 ∧
    iter k 151181074 ≠ iter k 1360629665 ∧
    iter k 2419257106 ≠ iter k 21773313953 ∧
    iter k 9676156690 ≠ iter k 87085410209 ∧
    iter k 19355168530 ≠ iter k 174196516769 ∧
    iter k 38703755026 ≠ iter k 348333795233 ∧
    iter k 1238514298642 ≠ iter k 11146628687777 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4101
