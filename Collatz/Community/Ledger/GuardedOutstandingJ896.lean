set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 896.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 896, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 896 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 896.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ896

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










/-- Cell 0 at j = 896: u = 0 + 896*2 = 1792, B = 1032274, arrivals 101/128. -/
theorem cell0_arrivals :
    iter 101 1032274 = 1 ∧ iter 128 9290465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1032274 ↔ P 9290465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1032274 ≠ iter k 9290465 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 896: u = 1 + 896*4 = 3585, B = 2065042, arrivals 75/121. -/
theorem cell1_arrivals :
    iter 75 2065042 = 1 ∧ iter 121 18585377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2065042 ↔ P 18585377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 2065042 = iter 120 18585377 := by
  decide +kernel
/-- Cell 2 at j = 896: u = 7 + 896*8 = 7175, B = 4132882, arrivals 65/76. -/
theorem cell2_arrivals :
    iter 65 4132882 = 1 ∧ iter 76 37195937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4132882 ↔ P 37195937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4132882 ≠ iter k 37195937 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 896: u = 11 + 896*16 = 14347, B = 8263954, arrivals 112/74. -/
theorem cell3_arrivals :
    iter 112 8263954 = 1 ∧ iter 74 74375585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8263954 ↔ P 74375585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 111, value 2. -/
theorem cell3_meet : iter 111 8263954 = iter 111 74375585 := by
  decide +kernel
/-- Cell 4 at j = 896: u = 19 + 896*32 = 28691, B = 16526098, arrivals 132/113. -/
theorem cell4_arrivals :
    iter 132 16526098 = 1 ∧ iter 113 148734881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16526098 ↔ P 148734881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16526098 ≠ iter k 148734881 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 896: u = 3 + 896*64 = 57347, B = 33031954, arrivals 95/133. -/
theorem cell5_arrivals :
    iter 95 33031954 = 1 ∧ iter 133 297287585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33031954 ↔ P 297287585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 132, value 2. -/
theorem cell5_meet : iter 132 33031954 = iter 132 297287585 := by
  decide +kernel
/-- Cell 6 at j = 896: u = 99 + 896*128 = 114787, B = 66117394, arrivals 80/180. -/
theorem cell6_arrivals :
    iter 80 66117394 = 1 ∧ iter 180 595056545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66117394 ↔ P 595056545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 66117394 = iter 179 595056545 := by
  decide +kernel
/-- Cell 7 at j = 896: u = 35 + 896*256 = 229411, B = 132140818, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 132140818 = 1 ∧ iter 97 1189267361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132140818 ↔ P 1189267361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13229003. -/
theorem cell7_meet : iter 16 132140818 = iter 16 1189267361 := by
  decide +kernel
/-- Cell 8 at j = 896: u = 419 + 896*512 = 459171, B = 264482578, arrivals 79/79. -/
theorem cell8_arrivals :
    iter 79 264482578 = 1 ∧ iter 79 2380343201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264482578 ↔ P 2380343201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 19858592. -/
theorem cell8_meet : iter 18 264482578 = iter 18 2380343201 := by
  decide +kernel
/-- Cell 9 at j = 896: u = 675 + 896*1024 = 918179, B = 528871186, arrivals 118/194. -/
theorem cell9_arrivals :
    iter 118 528871186 = 1 ∧ iter 194 4759840673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528871186 ↔ P 4759840673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 193, value 2. -/
theorem cell9_meet : iter 193 528871186 = iter 193 4759840673 := by
  decide +kernel
/-- Cell 10 at j = 896: u = 163 + 896*2048 = 1835171, B = 1057058578, arrivals 81/119. -/
theorem cell10_arrivals :
    iter 81 1057058578 = 1 ∧ iter 119 9513527201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057058578 ↔ P 9513527201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 118, value 2. -/
theorem cell10_meet : iter 118 1057058578 = iter 118 9513527201 := by
  decide +kernel
/-- Cell 11 at j = 896: u = 1187 + 896*4096 = 3671203, B = 2114613010, arrivals 139/131. -/
theorem cell11_arrivals :
    iter 139 2114613010 = 1 ∧ iter 131 19031517089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2114613010 ↔ P 19031517089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 138, value 2. -/
theorem cell11_meet : iter 138 2114613010 = iter 138 19031517089 := by
  decide +kernel
/-- Cell 12 at j = 896: u = 7331 + 896*8192 = 7347363, B = 4232081170, arrivals 151/124. -/
theorem cell12_arrivals :
    iter 151 4232081170 = 1 ∧ iter 124 38088730529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4232081170 ↔ P 38088730529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4232081170 ≠ iter k 38088730529 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 896: u = 3235 + 896*16384 = 14683299, B = 8457580306, arrivals 179/179. -/
theorem cell13_arrivals :
    iter 179 8457580306 = 1 ∧ iter 179 76118222753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8457580306 ↔ P 76118222753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 2685107. -/
theorem cell13_meet : iter 56 8457580306 = iter 56 76118222753 := by
  decide +kernel
/-- Cell 14 at j = 896: u = 11427 + 896*32768 = 29371555, B = 16918015762, arrivals 104/180. -/
theorem cell14_arrivals :
    iter 104 16918015762 = 1 ∧ iter 180 152262141857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16918015762 ↔ P 152262141857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 179, value 2. -/
theorem cell14_meet : iter 179 16918015762 = iter 179 152262141857 := by
  decide +kernel
/-- Cell 16 at j = 896: u = 27811 + 896*131072 = 117468323, B = 67661754130, arrivals 201/163. -/
theorem cell16_arrivals :
    iter 201 67661754130 = 1 ∧ iter 163 608955787169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67661754130 ↔ P 608955787169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 67661754130 = iter 200 608955787169 := by
  decide +kernel
/-- Cell 17 at j = 896: u = 224419 + 896*262144 = 235105443, B = 135420735250, arrivals 126/248. -/
theorem cell17_arrivals :
    iter 126 135420735250 = 1 ∧ iter 248 1218786617249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135420735250 ↔ P 1218786617249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 247, value 2. -/
theorem cell17_meet : iter 247 135420735250 = iter 247 1218786617249 := by
  decide +kernel
/-- Cell 18 at j = 896: u = 93347 + 896*524288 = 469855395, B = 270636707602, arrivals 165/130. -/
theorem cell18_arrivals :
    iter 165 270636707602 = 1 ∧ iter 130 2435730368417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270636707602 ↔ P 2435730368417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 270636707602 ≠ iter k 2435730368417 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 896: u = 409824419 + 896*452984832 = 406284233891, B = 234019718721298, arrivals 132/254. -/
theorem cell28_arrivals :
    iter 132 234019718721298 = 1 ∧ iter 254 2106177468491681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234019718721298 ↔ P 2106177468491681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 234019718721298 = iter 253 2106177468491681 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 896: [0, 2, 4, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1032274 ≠ iter k 9290465 ∧
    iter k 4132882 ≠ iter k 37195937 ∧
    iter k 16526098 ≠ iter k 148734881 ∧
    iter k 4232081170 ≠ iter k 38088730529 ∧
    iter k 270636707602 ≠ iter k 2435730368417 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ896
