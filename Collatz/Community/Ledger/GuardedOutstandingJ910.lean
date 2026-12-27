set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 910.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 910, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 910 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 910.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ910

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










/-- Cell 0 at j = 910: u = 0 + 910*2 = 1820, B = 1048402, arrivals 128/101. -/
theorem cell0_arrivals :
    iter 128 1048402 = 1 ∧ iter 101 9435617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048402 ↔ P 9435617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1048402 ≠ iter k 9435617 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 910: u = 1 + 910*4 = 3641, B = 2097298, arrivals 91/72. -/
theorem cell1_arrivals :
    iter 91 2097298 = 1 ∧ iter 72 18875681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2097298 ↔ P 18875681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2097298 ≠ iter k 18875681 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 910: u = 7 + 910*8 = 7287, B = 4197394, arrivals 73/111. -/
theorem cell2_arrivals :
    iter 73 4197394 = 1 ∧ iter 111 37776545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4197394 ↔ P 37776545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 4197394 = iter 110 37776545 := by
  decide +kernel
/-- Cell 3 at j = 910: u = 11 + 910*16 = 14571, B = 8392978, arrivals 158/112. -/
theorem cell3_arrivals :
    iter 158 8392978 = 1 ∧ iter 112 75536801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8392978 ↔ P 75536801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 8392978 = iter 157 75536801 := by
  decide +kernel
/-- Cell 4 at j = 910: u = 19 + 910*32 = 29139, B = 16784146, arrivals 151/113. -/
theorem cell4_arrivals :
    iter 151 16784146 = 1 ∧ iter 113 151057313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16784146 ↔ P 151057313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 16784146 = iter 150 151057313 := by
  decide +kernel
/-- Cell 5 at j = 910: u = 3 + 910*64 = 58243, B = 33548050, arrivals 122/152. -/
theorem cell5_arrivals :
    iter 122 33548050 = 1 ∧ iter 152 301932449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33548050 ↔ P 301932449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 151, value 2. -/
theorem cell5_meet : iter 151 33548050 = iter 151 301932449 := by
  decide +kernel
/-- Cell 6 at j = 910: u = 99 + 910*128 = 116579, B = 67149586, arrivals 153/175. -/
theorem cell6_arrivals :
    iter 153 67149586 = 1 ∧ iter 175 604346273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67149586 ↔ P 604346273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 174, value 2. -/
theorem cell6_meet : iter 174 67149586 = iter 174 604346273 := by
  decide +kernel
/-- Cell 7 at j = 910: u = 35 + 910*256 = 232995, B = 134205202, arrivals 135/124. -/
theorem cell7_arrivals :
    iter 135 134205202 = 1 ∧ iter 124 1207846817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134205202 ↔ P 1207846817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 134205202 ≠ iter k 1207846817 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 910: u = 419 + 910*512 = 466339, B = 268611346, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 268611346 = 1 ∧ iter 98 2417502113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268611346 ↔ P 2417502113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 30252899. -/
theorem cell8_meet : iter 19 268611346 = iter 19 2417502113 := by
  decide +kernel
/-- Cell 9 at j = 910: u = 675 + 910*1024 = 932515, B = 537128722, arrivals 118/129. -/
theorem cell9_arrivals :
    iter 118 537128722 = 1 ∧ iter 129 4834158497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537128722 ↔ P 4834158497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 537128722 ≠ iter k 4834158497 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 910: u = 163 + 910*2048 = 1863843, B = 1073573650, arrivals 184/184. -/
theorem cell10_arrivals :
    iter 184 1073573650 = 1 ∧ iter 184 9662162849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073573650 ↔ P 9662162849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 73, value 153551. -/
theorem cell10_meet : iter 73 1073573650 = iter 73 9662162849 := by
  decide +kernel
/-- Cell 11 at j = 910: u = 1187 + 910*4096 = 3728547, B = 2147643154, arrivals 139/120. -/
theorem cell11_arrivals :
    iter 139 2147643154 = 1 ∧ iter 120 19328788385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2147643154 ↔ P 19328788385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2147643154 ≠ iter k 19328788385 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 910: u = 7331 + 910*8192 = 7462051, B = 4298141458, arrivals 83/251. -/
theorem cell12_arrivals :
    iter 83 4298141458 = 1 ∧ iter 251 38683273121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4298141458 ↔ P 38683273121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 250, value 2. -/
theorem cell12_meet : iter 250 4298141458 = iter 250 38683273121 := by
  decide +kernel
/-- Cell 13 at j = 910: u = 3235 + 910*16384 = 14912675, B = 8589700882, arrivals 187/130. -/
theorem cell13_arrivals :
    iter 187 8589700882 = 1 ∧ iter 130 77307307937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8589700882 ↔ P 77307307937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8589700882 ≠ iter k 77307307937 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 910: u = 11427 + 910*32768 = 29830307, B = 17182256914, arrivals 104/169. -/
theorem cell14_arrivals :
    iter 104 17182256914 = 1 ∧ iter 169 154640312225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17182256914 ↔ P 154640312225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17182256914 ≠ iter k 154640312225 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 910: u = 27811 + 910*131072 = 119303331, B = 68718718738, arrivals 106/182. -/
theorem cell16_arrivals :
    iter 106 68718718738 = 1 ∧ iter 182 618468468641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68718718738 ↔ P 618468468641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 68718718738 = iter 181 618468468641 := by
  decide +kernel
/-- Cell 17 at j = 910: u = 224419 + 910*262144 = 238775459, B = 137534664466, arrivals 88/186. -/
theorem cell17_arrivals :
    iter 88 137534664466 = 1 ∧ iter 186 1237811980193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137534664466 ↔ P 1237811980193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 137534664466 = iter 185 1237811980193 := by
  decide +kernel
/-- Cell 18 at j = 910: u = 93347 + 910*524288 = 477195427, B = 274864566034, arrivals 108/192. -/
theorem cell18_arrivals :
    iter 108 274864566034 = 1 ∧ iter 192 2473781094305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274864566034 ↔ P 2473781094305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 191, value 2. -/
theorem cell18_meet : iter 191 274864566034 = iter 191 2473781094305 := by
  decide +kernel
/-- Cell 28 at j = 910: u = 409824419 + 910*452984832 = 412626021539, B = 237672588406546, arrivals 178/143. -/
theorem cell28_arrivals :
    iter 178 237672588406546 = 1 ∧ iter 143 2139053295658913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237672588406546 ↔ P 2139053295658913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 237672588406546 ≠ iter k 2139053295658913 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 910: [0, 1, 7, 9, 11, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1048402 ≠ iter k 9435617 ∧
    iter k 2097298 ≠ iter k 18875681 ∧
    iter k 134205202 ≠ iter k 1207846817 ∧
    iter k 537128722 ≠ iter k 4834158497 ∧
    iter k 2147643154 ≠ iter k 19328788385 ∧
    iter k 8589700882 ≠ iter k 77307307937 ∧
    iter k 17182256914 ≠ iter k 154640312225 ∧
    iter k 237672588406546 ≠ iter k 2139053295658913 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ910
