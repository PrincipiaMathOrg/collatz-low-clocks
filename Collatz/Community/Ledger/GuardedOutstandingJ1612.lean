set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1612.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1612, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1612 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1612.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1612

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










/-- Cell 0 at j = 1612: u = 0 + 1612*2 = 3224, B = 1857106, arrivals 132/178. -/
theorem cell0_arrivals :
    iter 132 1857106 = 1 ∧ iter 178 16713953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1857106 ↔ P 16713953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 177, value 2. -/
theorem cell0_meet : iter 177 1857106 = iter 177 16713953 := by
  decide +kernel
/-- Cell 1 at j = 1612: u = 1 + 1612*4 = 6449, B = 3714706, arrivals 152/106. -/
theorem cell1_arrivals :
    iter 152 3714706 = 1 ∧ iter 106 33432353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3714706 ↔ P 33432353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 151, value 2. -/
theorem cell1_meet : iter 151 3714706 = iter 151 33432353 := by
  decide +kernel
/-- Cell 2 at j = 1612: u = 7 + 1612*8 = 12903, B = 7432210, arrivals 218/96. -/
theorem cell2_arrivals :
    iter 218 7432210 = 1 ∧ iter 96 66889889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7432210 ↔ P 66889889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 217, value 2. -/
theorem cell2_meet : iter 217 7432210 = iter 217 66889889 := by
  decide +kernel
/-- Cell 3 at j = 1612: u = 11 + 1612*16 = 25803, B = 14862610, arrivals 111/127. -/
theorem cell3_arrivals :
    iter 111 14862610 = 1 ∧ iter 127 133763489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14862610 ↔ P 133763489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 126, value 2. -/
theorem cell3_meet : iter 126 14862610 = iter 126 133763489 := by
  decide +kernel
/-- Cell 4 at j = 1612: u = 19 + 1612*32 = 51603, B = 29723410, arrivals 82/98. -/
theorem cell4_arrivals :
    iter 82 29723410 = 1 ∧ iter 98 267510689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29723410 ↔ P 267510689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 97, value 2. -/
theorem cell4_meet : iter 97 29723410 = iter 97 267510689 := by
  decide +kernel
/-- Cell 5 at j = 1612: u = 3 + 1612*64 = 103171, B = 59426578, arrivals 183/137. -/
theorem cell5_arrivals :
    iter 183 59426578 = 1 ∧ iter 137 534839201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59426578 ↔ P 534839201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 182, value 2. -/
theorem cell5_meet : iter 182 59426578 = iter 182 534839201 := by
  decide +kernel
/-- Cell 6 at j = 1612: u = 99 + 1612*128 = 206435, B = 118906642, arrivals 222/100. -/
theorem cell6_arrivals :
    iter 222 118906642 = 1 ∧ iter 100 1070159777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118906642 ↔ P 1070159777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 221, value 2. -/
theorem cell6_meet : iter 221 118906642 = iter 221 1070159777 := by
  decide +kernel
/-- Cell 7 at j = 1612: u = 35 + 1612*256 = 412707, B = 237719314, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 237719314 = 1 ∧ iter 101 2139473825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237719314 ↔ P 2139473825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23798774. -/
theorem cell7_meet : iter 16 237719314 = iter 16 2139473825 := by
  decide +kernel
/-- Cell 8 at j = 1612: u = 419 + 1612*512 = 825763, B = 475639570, arrivals 116/140. -/
theorem cell8_arrivals :
    iter 116 475639570 = 1 ∧ iter 140 4280756129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475639570 ↔ P 4280756129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 139, value 2. -/
theorem cell8_meet : iter 139 475639570 = iter 139 4280756129 := by
  decide +kernel
/-- Cell 9 at j = 1612: u = 675 + 1612*1024 = 1651363, B = 951185170, arrivals 103/103. -/
theorem cell9_arrivals :
    iter 103 951185170 = 1 ∧ iter 103 8560666529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951185170 ↔ P 8560666529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 47, value 636275. -/
theorem cell9_meet : iter 47 951185170 = iter 47 8560666529 := by
  decide +kernel
/-- Cell 10 at j = 1612: u = 163 + 1612*2048 = 3301539, B = 1901686546, arrivals 115/104. -/
theorem cell10_arrivals :
    iter 115 1901686546 = 1 ∧ iter 104 17115178913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1901686546 ↔ P 17115178913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1901686546 ≠ iter k 17115178913 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1612: u = 1187 + 1612*4096 = 6603939, B = 3803868946, arrivals 116/162. -/
theorem cell11_arrivals :
    iter 116 3803868946 = 1 ∧ iter 162 34234820513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3803868946 ↔ P 34234820513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 161, value 2. -/
theorem cell11_meet : iter 161 3803868946 = iter 161 34234820513 := by
  decide +kernel
/-- Cell 12 at j = 1612: u = 7331 + 1612*8192 = 13212835, B = 7610593042, arrivals 136/136. -/
theorem cell12_arrivals :
    iter 136 7610593042 = 1 ∧ iter 136 68495337377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7610593042 ↔ P 68495337377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 69, value 645050. -/
theorem cell12_meet : iter 69 7610593042 = iter 69 68495337377 := by
  decide +kernel
/-- Cell 13 at j = 1612: u = 3235 + 1612*16384 = 26414243, B = 15214604050, arrivals 134/194. -/
theorem cell13_arrivals :
    iter 134 15214604050 = 1 ∧ iter 194 136931436449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15214604050 ↔ P 136931436449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 193, value 2. -/
theorem cell13_meet : iter 193 15214604050 = iter 193 136931436449 := by
  decide +kernel
/-- Cell 14 at j = 1612: u = 11427 + 1612*32768 = 52833443, B = 30432063250, arrivals 192/211. -/
theorem cell14_arrivals :
    iter 192 30432063250 = 1 ∧ iter 211 273888569249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30432063250 ↔ P 273888569249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30432063250 ≠ iter k 273888569249 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1612: u = 27811 + 1612*131072 = 211315875, B = 121717944082, arrivals 213/213. -/
theorem cell16_arrivals :
    iter 213 121717944082 = 1 ∧ iter 213 1095461496737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121717944082 ↔ P 1095461496737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 72373763. -/
theorem cell16_meet : iter 44 121717944082 = iter 44 1095461496737 := by
  decide +kernel
/-- Cell 17 at j = 1612: u = 224419 + 1612*262144 = 422800547, B = 243533115154, arrivals 149/125. -/
theorem cell17_arrivals :
    iter 149 243533115154 = 1 ∧ iter 125 2191798036385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243533115154 ↔ P 2191798036385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 148, value 2. -/
theorem cell17_meet : iter 148 243533115154 = iter 148 2191798036385 := by
  decide +kernel
/-- Cell 18 at j = 1612: u = 93347 + 1612*524288 = 845245603, B = 486861467410, arrivals 142/150. -/
theorem cell18_arrivals :
    iter 142 486861467410 = 1 ∧ iter 150 4381753206689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486861467410 ↔ P 4381753206689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 149, value 2. -/
theorem cell18_meet : iter 149 486861467410 = iter 149 4381753206689 := by
  decide +kernel
/-- Cell 28 at j = 1612: u = 409824419 + 1612*452984832 = 730621373603, B = 420837911195410, arrivals 277/266. -/
theorem cell28_arrivals :
    iter 277 420837911195410 = 1 ∧ iter 266 3787541200758689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420837911195410 ↔ P 3787541200758689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 420837911195410 ≠ iter k 3787541200758689 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 1612: [10, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1901686546 ≠ iter k 17115178913 ∧
    iter k 30432063250 ≠ iter k 273888569249 ∧
    iter k 420837911195410 ≠ iter k 3787541200758689 :=
  ⟨cell10_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1612
