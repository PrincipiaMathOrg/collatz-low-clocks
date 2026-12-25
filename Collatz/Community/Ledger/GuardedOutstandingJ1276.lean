set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1276.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1276, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1276 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1276.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1276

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










/-- Cell 0 at j = 1276: u = 0 + 1276*2 = 2552, B = 1470034, arrivals 119/130. -/
theorem cell0_arrivals :
    iter 119 1470034 = 1 ∧ iter 130 13230305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1470034 ↔ P 13230305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1470034 ≠ iter k 13230305 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1276: u = 1 + 1276*4 = 5105, B = 2940562, arrivals 139/101. -/
theorem cell1_arrivals :
    iter 139 2940562 = 1 ∧ iter 101 26465057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2940562 ↔ P 26465057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 2940562 = iter 138 26465057 := by
  decide +kernel
/-- Cell 2 at j = 1276: u = 7 + 1276*8 = 10215, B = 5883922, arrivals 67/129. -/
theorem cell2_arrivals :
    iter 67 5883922 = 1 ∧ iter 129 52955297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5883922 ↔ P 52955297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 5883922 = iter 128 52955297 := by
  decide +kernel
/-- Cell 3 at j = 1276: u = 11 + 1276*16 = 20427, B = 11766034, arrivals 103/187. -/
theorem cell3_arrivals :
    iter 103 11766034 = 1 ∧ iter 187 105894305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11766034 ↔ P 105894305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 186, value 2. -/
theorem cell3_meet : iter 186 11766034 = iter 186 105894305 := by
  decide +kernel
/-- Cell 4 at j = 1276: u = 19 + 1276*32 = 40851, B = 23530258, arrivals 104/161. -/
theorem cell4_arrivals :
    iter 104 23530258 = 1 ∧ iter 161 211772321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23530258 ↔ P 211772321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23530258 ≠ iter k 211772321 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1276: u = 3 + 1276*64 = 81667, B = 47040274, arrivals 181/124. -/
theorem cell5_arrivals :
    iter 181 47040274 = 1 ∧ iter 124 423362465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47040274 ↔ P 423362465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 47040274 ≠ iter k 423362465 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1276: u = 99 + 1276*128 = 163427, B = 94134034, arrivals 106/106. -/
theorem cell6_arrivals :
    iter 106 94134034 = 1 ∧ iter 106 847206305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94134034 ↔ P 847206305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 91, value 38. -/
theorem cell6_meet : iter 91 94134034 = iter 91 847206305 := by
  decide +kernel
/-- Cell 7 at j = 1276: u = 35 + 1276*256 = 326691, B = 188174098, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 188174098 = 1 ∧ iter 88 1693566881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188174098 ↔ P 1693566881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18838658. -/
theorem cell7_meet : iter 16 188174098 = iter 16 1693566881 := by
  decide +kernel
/-- Cell 8 at j = 1276: u = 419 + 1276*512 = 653731, B = 376549138, arrivals 127/119. -/
theorem cell8_arrivals :
    iter 127 376549138 = 1 ∧ iter 119 3388942241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376549138 ↔ P 3388942241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 376549138 = iter 126 3388942241 := by
  decide +kernel
/-- Cell 9 at j = 1276: u = 675 + 1276*1024 = 1307299, B = 753004306, arrivals 109/296. -/
theorem cell9_arrivals :
    iter 109 753004306 = 1 ∧ iter 296 6777038753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 753004306 ↔ P 6777038753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 753004306 ≠ iter k 6777038753 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1276: u = 163 + 1276*2048 = 2613411, B = 1505324818, arrivals 110/167. -/
theorem cell10_arrivals :
    iter 110 1505324818 = 1 ∧ iter 167 13547923361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1505324818 ↔ P 13547923361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1505324818 ≠ iter k 13547923361 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1276: u = 1187 + 1276*4096 = 5227683, B = 3011145490, arrivals 187/111. -/
theorem cell11_arrivals :
    iter 187 3011145490 = 1 ∧ iter 111 27100309409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3011145490 ↔ P 27100309409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 3011145490 = iter 186 27100309409 := by
  decide +kernel
/-- Cell 12 at j = 1276: u = 7331 + 1276*8192 = 10460323, B = 6025146130, arrivals 77/177. -/
theorem cell12_arrivals :
    iter 77 6025146130 = 1 ∧ iter 177 54226315169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6025146130 ↔ P 54226315169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 6025146130 = iter 176 54226315169 := by
  decide +kernel
/-- Cell 13 at j = 1276: u = 3235 + 1276*16384 = 20909219, B = 12043710226, arrivals 178/116. -/
theorem cell13_arrivals :
    iter 178 12043710226 = 1 ∧ iter 116 108393392033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12043710226 ↔ P 108393392033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 12043710226 = iter 177 108393392033 := by
  decide +kernel
/-- Cell 14 at j = 1276: u = 11427 + 1276*32768 = 41823395, B = 24090275602, arrivals 114/152. -/
theorem cell14_arrivals :
    iter 114 24090275602 = 1 ∧ iter 152 216812480417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24090275602 ↔ P 216812480417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 151, value 2. -/
theorem cell14_meet : iter 151 24090275602 = iter 151 216812480417 := by
  decide +kernel
/-- Cell 16 at j = 1276: u = 27811 + 1276*131072 = 167275683, B = 96350793490, arrivals 116/116. -/
theorem cell16_arrivals :
    iter 116 96350793490 = 1 ∧ iter 116 867157141409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96350793490 ↔ P 867157141409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 321895019. -/
theorem cell16_meet : iter 32 96350793490 = iter 32 867157141409 := by
  decide +kernel
/-- Cell 17 at j = 1276: u = 224419 + 1276*262144 = 334720163, B = 192798813970, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 192798813970 = 1 ∧ iter 182 1735189325729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192798813970 ↔ P 1735189325729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 145, value 2630. -/
theorem cell17_meet : iter 145 192798813970 = iter 145 1735189325729 := by
  decide +kernel
/-- Cell 18 at j = 1276: u = 93347 + 1276*524288 = 669084835, B = 385392865042, arrivals 121/156. -/
theorem cell18_arrivals :
    iter 121 385392865042 = 1 ∧ iter 156 3468535785377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385392865042 ↔ P 3468535785377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 385392865042 ≠ iter k 3468535785377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1276: u = 409824419 + 1276*452984832 = 578418470051, B = 333169038749458, arrivals 218/218. -/
theorem cell28_arrivals :
    iter 218 333169038749458 = 1 ∧ iter 218 2998521348745121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333169038749458 ↔ P 2998521348745121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 117394403708. -/
theorem cell28_meet : iter 40 333169038749458 = iter 40 2998521348745121 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1276: [0, 4, 5, 9, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1470034 ≠ iter k 13230305 ∧
    iter k 23530258 ≠ iter k 211772321 ∧
    iter k 47040274 ≠ iter k 423362465 ∧
    iter k 753004306 ≠ iter k 6777038753 ∧
    iter k 1505324818 ≠ iter k 13547923361 ∧
    iter k 385392865042 ≠ iter k 3468535785377 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1276
