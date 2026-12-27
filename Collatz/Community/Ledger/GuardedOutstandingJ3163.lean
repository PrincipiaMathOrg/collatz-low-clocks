set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3163.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3163, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3163 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3163.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3163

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










/-- Cell 0 at j = 3163: u = 0 + 3163*2 = 6326, B = 3643858, arrivals 125/171. -/
theorem cell0_arrivals :
    iter 125 3643858 = 1 ∧ iter 171 32794721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3643858 ↔ P 32794721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 3643858 = iter 170 32794721 := by
  decide +kernel
/-- Cell 1 at j = 3163: u = 1 + 3163*4 = 12653, B = 7288210, arrivals 145/172. -/
theorem cell1_arrivals :
    iter 145 7288210 = 1 ∧ iter 172 65593889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7288210 ↔ P 65593889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7288210 ≠ iter k 65593889 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3163: u = 7 + 3163*8 = 25311, B = 14579218, arrivals 219/135. -/
theorem cell2_arrivals :
    iter 219 14579218 = 1 ∧ iter 135 131212961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14579218 ↔ P 131212961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 218, value 2. -/
theorem cell2_meet : iter 218 14579218 = iter 218 131212961 := by
  decide +kernel
/-- Cell 3 at j = 3163: u = 11 + 3163*16 = 50619, B = 29156626, arrivals 128/220. -/
theorem cell3_arrivals :
    iter 128 29156626 = 1 ∧ iter 220 262409633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29156626 ↔ P 262409633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 219, value 2. -/
theorem cell3_meet : iter 219 29156626 = iter 219 262409633 := by
  decide +kernel
/-- Cell 4 at j = 3163: u = 19 + 3163*32 = 101235, B = 58311442, arrivals 156/148. -/
theorem cell4_arrivals :
    iter 156 58311442 = 1 ∧ iter 148 524802977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58311442 ↔ P 524802977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 58311442 = iter 155 524802977 := by
  decide +kernel
/-- Cell 5 at j = 3163: u = 3 + 3163*64 = 202435, B = 116602642, arrivals 176/176. -/
theorem cell5_arrivals :
    iter 176 116602642 = 1 ∧ iter 176 1049423777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116602642 ↔ P 1049423777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 57, value 1499267. -/
theorem cell5_meet : iter 57 116602642 = iter 57 1049423777 := by
  decide +kernel
/-- Cell 6 at j = 3163: u = 99 + 3163*128 = 404963, B = 233258770, arrivals 223/223. -/
theorem cell6_arrivals :
    iter 223 233258770 = 1 ∧ iter 223 2099328929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233258770 ↔ P 2099328929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 47. -/
theorem cell6_meet : iter 157 233258770 = iter 157 2099328929 := by
  decide +kernel
/-- Cell 7 at j = 3163: u = 35 + 3163*256 = 809763, B = 466423570, arrivals 178/86. -/
theorem cell7_arrivals :
    iter 178 466423570 = 1 ∧ iter 86 4197812129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466423570 ↔ P 4197812129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 177, value 2. -/
theorem cell7_meet : iter 177 466423570 = iter 177 4197812129 := by
  decide +kernel
/-- Cell 8 at j = 3163: u = 419 + 3163*512 = 1619875, B = 933048082, arrivals 133/152. -/
theorem cell8_arrivals :
    iter 133 933048082 = 1 ∧ iter 152 8397432737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933048082 ↔ P 8397432737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 933048082 ≠ iter k 8397432737 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3163: u = 675 + 3163*1024 = 3239587, B = 1866002194, arrivals 134/226. -/
theorem cell9_arrivals :
    iter 134 1866002194 = 1 ∧ iter 226 16794019745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1866002194 ↔ P 16794019745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 225, value 2. -/
theorem cell9_meet : iter 225 1866002194 = iter 225 16794019745 := by
  decide +kernel
/-- Cell 10 at j = 3163: u = 163 + 3163*2048 = 6477987, B = 3731320594, arrivals 89/138. -/
theorem cell10_arrivals :
    iter 89 3731320594 = 1 ∧ iter 138 33581885345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3731320594 ↔ P 33581885345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3731320594 ≠ iter k 33581885345 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3163: u = 1187 + 3163*4096 = 12956835, B = 7463137042, arrivals 155/155. -/
theorem cell11_arrivals :
    iter 155 7463137042 = 1 ∧ iter 155 67168233377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7463137042 ↔ P 67168233377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 49866671. -/
theorem cell11_meet : iter 31 7463137042 = iter 31 67168233377 := by
  decide +kernel
/-- Cell 12 at j = 3163: u = 7331 + 3163*8192 = 25918627, B = 14929129234, arrivals 164/332. -/
theorem cell12_arrivals :
    iter 164 14929129234 = 1 ∧ iter 332 134362163105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14929129234 ↔ P 134362163105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 331, value 2. -/
theorem cell12_meet : iter 331 14929129234 = iter 331 134362163105 := by
  decide +kernel
/-- Cell 13 at j = 3163: u = 3235 + 3163*16384 = 51825827, B = 29851676434, arrivals 157/211. -/
theorem cell13_arrivals :
    iter 157 29851676434 = 1 ∧ iter 211 268665087905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29851676434 ↔ P 268665087905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 210, value 2. -/
theorem cell13_meet : iter 210 29851676434 = iter 210 268665087905 := by
  decide +kernel
/-- Cell 14 at j = 3163: u = 11427 + 3163*32768 = 103656611, B = 59706208018, arrivals 166/250. -/
theorem cell14_arrivals :
    iter 166 59706208018 = 1 ∧ iter 250 537355872161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59706208018 ↔ P 537355872161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 249, value 2. -/
theorem cell14_meet : iter 249 59706208018 = iter 249 537355872161 := by
  decide +kernel
/-- Cell 16 at j = 3163: u = 27811 + 3163*131072 = 414608547, B = 238814523154, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 238814523154 = 1 ∧ iter 160 2149330708385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238814523154 ↔ P 2149330708385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 472798307. -/
theorem cell16_meet : iter 28 238814523154 = iter 28 2149330708385 := by
  decide +kernel
/-- Cell 17 at j = 3163: u = 224419 + 3163*262144 = 829385891, B = 477726273298, arrivals 169/229. -/
theorem cell17_arrivals :
    iter 169 477726273298 = 1 ∧ iter 229 4299536459681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477726273298 ↔ P 4299536459681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 228, value 2. -/
theorem cell17_meet : iter 228 477726273298 = iter 228 4299536459681 := by
  decide +kernel
/-- Cell 18 at j = 3163: u = 93347 + 3163*524288 = 1658416291, B = 955247783698, arrivals 189/143. -/
theorem cell18_arrivals :
    iter 189 955247783698 = 1 ∧ iter 143 8597230053281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955247783698 ↔ P 8597230053281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 955247783698 = iter 188 8597230053281 := by
  decide +kernel
/-- Cell 28 at j = 3163: u = 409824419 + 3163*452984832 = 1433200848035, B = 825523688468242, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 825523688468242 = 1 ∧ iter 221 7429713196214177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825523688468242 ↔ P 7429713196214177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 69, value 23322897281. -/
theorem cell28_meet : iter 69 825523688468242 = iter 69 7429713196214177 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3163: [1, 8, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7288210 ≠ iter k 65593889 ∧
    iter k 933048082 ≠ iter k 8397432737 ∧
    iter k 3731320594 ≠ iter k 33581885345 :=
  ⟨cell1_never_meet k, cell8_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3163
