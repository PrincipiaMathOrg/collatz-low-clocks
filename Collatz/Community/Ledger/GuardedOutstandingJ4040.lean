set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4040.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4040, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4040 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4040.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4040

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










/-- Cell 0 at j = 4040: u = 0 + 4040*2 = 8080, B = 4654162, arrivals 135/135. -/
theorem cell0_arrivals :
    iter 135 4654162 = 1 ∧ iter 135 41887457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4654162 ↔ P 41887457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 344. -/
theorem cell0_meet : iter 112 4654162 = iter 112 41887457 := by
  decide +kernel
/-- Cell 1 at j = 4040: u = 1 + 4040*4 = 16161, B = 9308818, arrivals 128/128. -/
theorem cell1_arrivals :
    iter 128 9308818 = 1 ∧ iter 128 83779361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9308818 ↔ P 83779361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 51, value 31529. -/
theorem cell1_meet : iter 51 9308818 = iter 51 83779361 := by
  decide +kernel
/-- Cell 2 at j = 4040: u = 7 + 4040*8 = 32327, B = 18620434, arrivals 91/205. -/
theorem cell2_arrivals :
    iter 91 18620434 = 1 ∧ iter 205 167583905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18620434 ↔ P 167583905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 204, value 2. -/
theorem cell2_meet : iter 204 18620434 = iter 204 167583905 := by
  decide +kernel
/-- Cell 3 at j = 4040: u = 11 + 4040*16 = 64651, B = 37239058, arrivals 111/111. -/
theorem cell3_arrivals :
    iter 111 37239058 = 1 ∧ iter 111 335151521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37239058 ↔ P 335151521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 66, value 227252. -/
theorem cell3_meet : iter 66 37239058 = iter 66 335151521 := by
  decide +kernel
/-- Cell 4 at j = 4040: u = 19 + 4040*32 = 129299, B = 74476306, arrivals 131/131. -/
theorem cell4_arrivals :
    iter 131 74476306 = 1 ∧ iter 131 670286753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74476306 ↔ P 670286753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 85, value 5690. -/
theorem cell4_meet : iter 85 74476306 = iter 85 670286753 := by
  decide +kernel
/-- Cell 5 at j = 4040: u = 3 + 4040*64 = 258563, B = 148932370, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 148932370 = 1 ∧ iter 140 1340391329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148932370 ↔ P 1340391329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 9435269. -/
theorem cell5_meet : iter 23 148932370 = iter 23 1340391329 := by
  decide +kernel
/-- Cell 6 at j = 4040: u = 99 + 4040*128 = 517219, B = 297918226, arrivals 79/79. -/
theorem cell6_arrivals :
    iter 79 297918226 = 1 ∧ iter 79 2681264033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297918226 ↔ P 2681264033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 14155445. -/
theorem cell6_meet : iter 25 297918226 = iter 25 2681264033 := by
  decide +kernel
/-- Cell 7 at j = 4040: u = 35 + 4040*256 = 1034275, B = 595742482, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 595742482 = 1 ∧ iter 142 5361682337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595742482 ↔ P 5361682337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59641517. -/
theorem cell7_meet : iter 16 595742482 = iter 16 5361682337 := by
  decide +kernel
/-- Cell 8 at j = 4040: u = 419 + 4040*512 = 2068899, B = 1191685906, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 1191685906 = 1 ∧ iter 116 10725173153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1191685906 ↔ P 10725173153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 89477363. -/
theorem cell8_meet : iter 18 1191685906 = iter 18 10725173153 := by
  decide +kernel
/-- Cell 9 at j = 4040: u = 675 + 4040*1024 = 4137635, B = 2383277842, arrivals 79/201. -/
theorem cell9_arrivals :
    iter 79 2383277842 = 1 ∧ iter 201 21449500577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2383277842 ↔ P 21449500577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 2383277842 = iter 200 21449500577 := by
  decide +kernel
/-- Cell 10 at j = 4040: u = 163 + 4040*2048 = 8274083, B = 4765871890, arrivals 118/148. -/
theorem cell10_arrivals :
    iter 118 4765871890 = 1 ∧ iter 148 42892847009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4765871890 ↔ P 42892847009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 4765871890 = iter 147 42892847009 := by
  decide +kernel
/-- Cell 11 at j = 4040: u = 1187 + 4040*4096 = 16549027, B = 9532239634, arrivals 157/184. -/
theorem cell11_arrivals :
    iter 157 9532239634 = 1 ∧ iter 184 85790156705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9532239634 ↔ P 85790156705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9532239634 ≠ iter k 85790156705 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4040: u = 7331 + 4040*8192 = 33103011, B = 19067334418, arrivals 101/139. -/
theorem cell12_arrivals :
    iter 101 19067334418 = 1 ∧ iter 139 171606009761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19067334418 ↔ P 171606009761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 19067334418 = iter 138 171606009761 := by
  decide +kernel
/-- Cell 13 at j = 4040: u = 3235 + 4040*16384 = 66194595, B = 38128086802, arrivals 151/148. -/
theorem cell13_arrivals :
    iter 151 38128086802 = 1 ∧ iter 148 343152781217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38128086802 ↔ P 343152781217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38128086802 ≠ iter k 343152781217 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4040: u = 11427 + 4040*32768 = 132394147, B = 76259028754, arrivals 198/122. -/
theorem cell14_arrivals :
    iter 198 76259028754 = 1 ∧ iter 122 686331258785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76259028754 ↔ P 686331258785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 76259028754 = iter 197 686331258785 := by
  decide +kernel
/-- Cell 16 at j = 4040: u = 27811 + 4040*131072 = 529558691, B = 305025806098, arrivals 154/181. -/
theorem cell16_arrivals :
    iter 154 305025806098 = 1 ∧ iter 181 2745232254881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305025806098 ↔ P 2745232254881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 305025806098 ≠ iter k 2745232254881 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4040: u = 224419 + 4040*262144 = 1059286179, B = 610148839186, arrivals 228/228. -/
theorem cell17_arrivals :
    iter 228 610148839186 = 1 ∧ iter 228 5491339552673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610148839186 ↔ P 5491339552673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 20. -/
theorem cell17_meet : iter 222 610148839186 = iter 222 5491339552673 := by
  decide +kernel
/-- Cell 18 at j = 4040: u = 93347 + 4040*524288 = 2118216867, B = 1220092915474, arrivals 137/153. -/
theorem cell18_arrivals :
    iter 137 1220092915474 = 1 ∧ iter 153 10980836239265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1220092915474 ↔ P 10980836239265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 152, value 2. -/
theorem cell18_meet : iter 152 1220092915474 = iter 152 10980836239265 := by
  decide +kernel
/-- Cell 28 at j = 4040: u = 409824419 + 4040*452984832 = 1830468545699, B = 1054349882322706, arrivals 337/337. -/
theorem cell28_arrivals :
    iter 337 1054349882322706 = 1 ∧ iter 337 9489148940904353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1054349882322706 ↔ P 9489148940904353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 330228833051. -/
theorem cell28_meet : iter 37 1054349882322706 = iter 37 9489148940904353 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 4040: [11, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9532239634 ≠ iter k 85790156705 ∧
    iter k 38128086802 ≠ iter k 343152781217 ∧
    iter k 305025806098 ≠ iter k 2745232254881 :=
  ⟨cell11_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4040
