set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3942.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3942, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3942 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3942.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3942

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










/-- Cell 0 at j = 3942: u = 0 + 3942*2 = 7884, B = 4541266, arrivals 146/92. -/
theorem cell0_arrivals :
    iter 146 4541266 = 1 ∧ iter 92 40871393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4541266 ↔ P 40871393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4541266 = iter 145 40871393 := by
  decide +kernel
/-- Cell 1 at j = 3942: u = 1 + 3942*4 = 15769, B = 9083026, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 9083026 = 1 ∧ iter 90 81747233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9083026 ↔ P 81747233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 575435. -/
theorem cell1_meet : iter 23 9083026 = iter 23 81747233 := by
  decide +kernel
/-- Cell 2 at j = 3942: u = 7 + 3942*8 = 31543, B = 18168850, arrivals 83/143. -/
theorem cell2_arrivals :
    iter 83 18168850 = 1 ∧ iter 143 163519649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18168850 ↔ P 163519649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 18168850 = iter 142 163519649 := by
  decide +kernel
/-- Cell 3 at j = 3942: u = 11 + 3942*16 = 63083, B = 36335890, arrivals 149/168. -/
theorem cell3_arrivals :
    iter 149 36335890 = 1 ∧ iter 168 327023009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36335890 ↔ P 327023009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36335890 ≠ iter k 327023009 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3942: u = 19 + 3942*32 = 126163, B = 72669970, arrivals 131/150. -/
theorem cell4_arrivals :
    iter 131 72669970 = 1 ∧ iter 150 654029729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72669970 ↔ P 654029729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72669970 ≠ iter k 654029729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3942: u = 3 + 3942*64 = 252291, B = 145319698, arrivals 151/124. -/
theorem cell5_arrivals :
    iter 151 145319698 = 1 ∧ iter 124 1307877281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145319698 ↔ P 1307877281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 145319698 ≠ iter k 1307877281 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3942: u = 99 + 3942*128 = 504675, B = 290692882, arrivals 98/163. -/
theorem cell6_arrivals :
    iter 98 290692882 = 1 ∧ iter 163 2616235937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290692882 ↔ P 2616235937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 290692882 ≠ iter k 2616235937 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3942: u = 35 + 3942*256 = 1009187, B = 581291794, arrivals 153/172. -/
theorem cell7_arrivals :
    iter 153 581291794 = 1 ∧ iter 172 5231626145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581291794 ↔ P 5231626145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 581291794 ≠ iter k 5231626145 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3942: u = 419 + 3942*512 = 2018723, B = 1162784530, arrivals 127/154. -/
theorem cell8_arrivals :
    iter 127 1162784530 = 1 ∧ iter 154 10465060769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1162784530 ↔ P 10465060769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1162784530 ≠ iter k 10465060769 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3942: u = 675 + 3942*1024 = 4037283, B = 2325475090, arrivals 136/166. -/
theorem cell9_arrivals :
    iter 136 2325475090 = 1 ∧ iter 166 20929275809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2325475090 ↔ P 20929275809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 2325475090 = iter 165 20929275809 := by
  decide +kernel
/-- Cell 10 at j = 3942: u = 163 + 3942*2048 = 8073379, B = 4650266386, arrivals 156/156. -/
theorem cell10_arrivals :
    iter 156 4650266386 = 1 ∧ iter 156 41852397473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4650266386 ↔ P 41852397473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 74, value 1370. -/
theorem cell10_meet : iter 74 4650266386 = iter 74 41852397473 := by
  decide +kernel
/-- Cell 11 at j = 3942: u = 1187 + 3942*4096 = 16147619, B = 9301028626, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 9301028626 = 1 ∧ iter 176 83709257633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9301028626 ↔ P 83709257633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 100, value 587. -/
theorem cell11_meet : iter 100 9301028626 = iter 100 83709257633 := by
  decide +kernel
/-- Cell 12 at j = 3942: u = 7331 + 3942*8192 = 32300195, B = 18604912402, arrivals 139/158. -/
theorem cell12_arrivals :
    iter 139 18604912402 = 1 ∧ iter 158 167444211617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18604912402 ↔ P 167444211617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18604912402 ≠ iter k 167444211617 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3942: u = 3235 + 3942*16384 = 64588963, B = 37203242770, arrivals 154/270. -/
theorem cell13_arrivals :
    iter 154 37203242770 = 1 ∧ iter 270 334829184929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37203242770 ↔ P 334829184929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 269, value 2. -/
theorem cell13_meet : iter 269 37203242770 = iter 269 334829184929 := by
  decide +kernel
/-- Cell 14 at j = 3942: u = 11427 + 3942*32768 = 129182883, B = 74409340690, arrivals 133/155. -/
theorem cell14_arrivals :
    iter 133 74409340690 = 1 ∧ iter 155 669684066209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74409340690 ↔ P 669684066209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 154, value 2. -/
theorem cell14_meet : iter 154 74409340690 = iter 154 669684066209 := by
  decide +kernel
/-- Cell 16 at j = 3942: u = 27811 + 3942*131072 = 516713635, B = 297627053842, arrivals 157/173. -/
theorem cell16_arrivals :
    iter 157 297627053842 = 1 ∧ iter 173 2678643484577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297627053842 ↔ P 2678643484577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 297627053842 = iter 172 2678643484577 := by
  decide +kernel
/-- Cell 17 at j = 3942: u = 224419 + 3942*262144 = 1033596067, B = 595351334674, arrivals 163/190. -/
theorem cell17_arrivals :
    iter 163 595351334674 = 1 ∧ iter 190 5358162012065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595351334674 ↔ P 5358162012065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 595351334674 ≠ iter k 5358162012065 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3942: u = 93347 + 3942*524288 = 2066836643, B = 1190497906450, arrivals 183/183. -/
theorem cell18_arrivals :
    iter 183 1190497906450 = 1 ∧ iter 183 10714481158049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1190497906450 ↔ P 10714481158049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 57, value 62993072. -/
theorem cell18_meet : iter 57 1190497906450 = iter 57 10714481158049 := by
  decide +kernel
/-- Cell 28 at j = 3942: u = 409824419 + 3942*452984832 = 1786076032163, B = 1028779794525970, arrivals 164/364. -/
theorem cell28_arrivals :
    iter 164 1028779794525970 = 1 ∧ iter 364 9259018150733729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028779794525970 ↔ P 9259018150733729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 363, value 2. -/
theorem cell28_meet : iter 363 1028779794525970 = iter 363 9259018150733729 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3942: [3, 4, 5, 6, 7, 8, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 36335890 ≠ iter k 327023009 ∧
    iter k 72669970 ≠ iter k 654029729 ∧
    iter k 145319698 ≠ iter k 1307877281 ∧
    iter k 290692882 ≠ iter k 2616235937 ∧
    iter k 581291794 ≠ iter k 5231626145 ∧
    iter k 1162784530 ≠ iter k 10465060769 ∧
    iter k 18604912402 ≠ iter k 167444211617 ∧
    iter k 595351334674 ≠ iter k 5358162012065 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3942
