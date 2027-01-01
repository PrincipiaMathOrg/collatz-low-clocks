set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 864.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 864, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 864 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 864.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ864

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










/-- Cell 0 at j = 864: u = 0 + 864*2 = 1728, B = 995410, arrivals 63/185. -/
theorem cell0_arrivals :
    iter 63 995410 = 1 ∧ iter 185 8958689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 995410 ↔ P 8958689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 184, value 2. -/
theorem cell0_meet : iter 184 995410 = iter 184 8958689 := by
  decide +kernel
/-- Cell 1 at j = 864: u = 1 + 864*4 = 3457, B = 1991314, arrivals 83/48. -/
theorem cell1_arrivals :
    iter 83 1991314 = 1 ∧ iter 48 17921825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1991314 ↔ P 17921825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1991314 ≠ iter k 17921825 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 864: u = 7 + 864*8 = 6919, B = 3985426, arrivals 141/84. -/
theorem cell2_arrivals :
    iter 141 3985426 = 1 ∧ iter 84 35868833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3985426 ↔ P 35868833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3985426 ≠ iter k 35868833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 864: u = 11 + 864*16 = 13835, B = 7969042, arrivals 226/50. -/
theorem cell3_arrivals :
    iter 226 7969042 = 1 ∧ iter 50 71721377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7969042 ↔ P 71721377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 225, value 2. -/
theorem cell3_meet : iter 225 7969042 = iter 225 71721377 := by
  decide +kernel
/-- Cell 4 at j = 864: u = 19 + 864*32 = 27667, B = 15936274, arrivals 113/189. -/
theorem cell4_arrivals :
    iter 113 15936274 = 1 ∧ iter 189 143426465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15936274 ↔ P 143426465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 188, value 2. -/
theorem cell4_meet : iter 188 15936274 = iter 188 143426465 := by
  decide +kernel
/-- Cell 5 at j = 864: u = 3 + 864*64 = 55299, B = 31852306, arrivals 171/171. -/
theorem cell5_arrivals :
    iter 171 31852306 = 1 ∧ iter 171 286670753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31852306 ↔ P 286670753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 5381147. -/
theorem cell5_meet : iter 20 31852306 = iter 20 286670753 := by
  decide +kernel
/-- Cell 6 at j = 864: u = 99 + 864*128 = 110691, B = 63758098, arrivals 172/172. -/
theorem cell6_arrivals :
    iter 172 63758098 = 1 ∧ iter 172 573822881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63758098 ↔ P 573822881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 72, value 2027. -/
theorem cell6_meet : iter 72 63758098 = iter 72 573822881 := by
  decide +kernel
/-- Cell 7 at j = 864: u = 35 + 864*256 = 221219, B = 127422226, arrivals 70/70. -/
theorem cell7_arrivals :
    iter 70 127422226 = 1 ∧ iter 70 1146800033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127422226 ↔ P 1146800033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12756611. -/
theorem cell7_meet : iter 16 127422226 = iter 16 1146800033 := by
  decide +kernel
/-- Cell 8 at j = 864: u = 419 + 864*512 = 442787, B = 255045394, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 255045394 = 1 ∧ iter 174 2295408545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255045394 ↔ P 2295408545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 19150004. -/
theorem cell8_meet : iter 18 255045394 = iter 18 2295408545 := by
  decide +kernel
/-- Cell 9 at j = 864: u = 675 + 864*1024 = 885411, B = 509996818, arrivals 240/91. -/
theorem cell9_arrivals :
    iter 240 509996818 = 1 ∧ iter 91 4589971361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509996818 ↔ P 4589971361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 509996818 ≠ iter k 4589971361 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 864: u = 163 + 864*2048 = 1769635, B = 1019309842, arrivals 92/298. -/
theorem cell10_arrivals :
    iter 92 1019309842 = 1 ∧ iter 298 9173788577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1019309842 ↔ P 9173788577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 297, value 2. -/
theorem cell10_meet : iter 297 1019309842 = iter 297 9173788577 := by
  decide +kernel
/-- Cell 11 at j = 864: u = 1187 + 864*4096 = 3540131, B = 2039115538, arrivals 150/242. -/
theorem cell11_arrivals :
    iter 150 2039115538 = 1 ∧ iter 242 18352039841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2039115538 ↔ P 18352039841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 241, value 2. -/
theorem cell11_meet : iter 241 2039115538 = iter 241 18352039841 := by
  decide +kernel
/-- Cell 12 at j = 864: u = 7331 + 864*8192 = 7085219, B = 4081086226, arrivals 105/197. -/
theorem cell12_arrivals :
    iter 105 4081086226 = 1 ∧ iter 197 36729776033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4081086226 ↔ P 36729776033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 4081086226 = iter 196 36729776033 := by
  decide +kernel
/-- Cell 13 at j = 864: u = 3235 + 864*16384 = 14159011, B = 8155590418, arrivals 76/125. -/
theorem cell13_arrivals :
    iter 76 8155590418 = 1 ∧ iter 125 73400313761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8155590418 ↔ P 73400313761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8155590418 ≠ iter k 73400313761 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 864: u = 11427 + 864*32768 = 28322979, B = 16314035986, arrivals 191/161. -/
theorem cell14_arrivals :
    iter 191 16314035986 = 1 ∧ iter 161 146826323873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16314035986 ↔ P 146826323873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 190, value 2. -/
theorem cell14_meet : iter 190 16314035986 = iter 190 146826323873 := by
  decide +kernel
/-- Cell 16 at j = 864: u = 27811 + 864*131072 = 113274019, B = 65245835026, arrivals 155/182. -/
theorem cell16_arrivals :
    iter 155 65245835026 = 1 ∧ iter 182 587212515233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65245835026 ↔ P 587212515233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 65245835026 ≠ iter k 587212515233 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 864: u = 224419 + 864*262144 = 226716835, B = 130588897042, arrivals 202/202. -/
theorem cell17_arrivals :
    iter 202 130588897042 = 1 ∧ iter 202 1175300073377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130588897042 ↔ P 1175300073377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 54, value 6142115. -/
theorem cell17_meet : iter 54 130588897042 = iter 54 1175300073377 := by
  decide +kernel
/-- Cell 18 at j = 864: u = 93347 + 864*524288 = 453078179, B = 260973031186, arrivals 130/130. -/
theorem cell18_arrivals :
    iter 130 260973031186 = 1 ∧ iter 130 2348757280673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260973031186 ↔ P 2348757280673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 92, value 1401320. -/
theorem cell18_meet : iter 92 260973031186 = iter 92 2348757280673 := by
  decide +kernel
/-- Cell 28 at j = 864: u = 409824419 + 864*452984832 = 391788719267, B = 225670302297874, arrivals 135/135. -/
theorem cell28_arrivals :
    iter 135 225670302297874 = 1 ∧ iter 135 2031032720680865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225670302297874 ↔ P 2031032720680865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 80, value 28018181. -/
theorem cell28_meet : iter 80 225670302297874 = iter 80 2031032720680865 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 864: [1, 2, 9, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1991314 ≠ iter k 17921825 ∧
    iter k 3985426 ≠ iter k 35868833 ∧
    iter k 509996818 ≠ iter k 4589971361 ∧
    iter k 8155590418 ≠ iter k 73400313761 ∧
    iter k 65245835026 ≠ iter k 587212515233 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ864
