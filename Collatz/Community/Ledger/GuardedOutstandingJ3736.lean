set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3736.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3736, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3736 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3736.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3736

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










/-- Cell 0 at j = 3736: u = 0 + 3736*2 = 7472, B = 4303954, arrivals 119/130. -/
theorem cell0_arrivals :
    iter 119 4303954 = 1 ∧ iter 130 38735585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4303954 ↔ P 38735585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4303954 ≠ iter k 38735585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3736: u = 1 + 3736*4 = 14945, B = 8608402, arrivals 58/120. -/
theorem cell1_arrivals :
    iter 58 8608402 = 1 ∧ iter 120 77475617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8608402 ↔ P 77475617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8608402 = iter 119 77475617 := by
  decide +kernel
/-- Cell 2 at j = 3736: u = 7 + 3736*8 = 29895, B = 17219602, arrivals 83/167. -/
theorem cell2_arrivals :
    iter 83 17219602 = 1 ∧ iter 167 154976417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17219602 ↔ P 154976417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 17219602 = iter 166 154976417 := by
  decide +kernel
/-- Cell 3 at j = 3736: u = 11 + 3736*16 = 59787, B = 34437394, arrivals 122/244. -/
theorem cell3_arrivals :
    iter 122 34437394 = 1 ∧ iter 244 309936545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34437394 ↔ P 309936545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 243, value 2. -/
theorem cell3_meet : iter 243 34437394 = iter 243 309936545 := by
  decide +kernel
/-- Cell 4 at j = 3736: u = 19 + 3736*32 = 119571, B = 68872978, arrivals 161/161. -/
theorem cell4_arrivals :
    iter 161 68872978 = 1 ∧ iter 161 619856801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68872978 ↔ P 619856801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 3878480. -/
theorem cell4_meet : iter 20 68872978 = iter 20 619856801 := by
  decide +kernel
/-- Cell 5 at j = 3736: u = 3 + 3736*64 = 239107, B = 137725714, arrivals 154/135. -/
theorem cell5_arrivals :
    iter 154 137725714 = 1 ∧ iter 135 1239531425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137725714 ↔ P 1239531425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 137725714 ≠ iter k 1239531425 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3736: u = 99 + 3736*128 = 478307, B = 275504914, arrivals 209/136. -/
theorem cell6_arrivals :
    iter 209 275504914 = 1 ∧ iter 136 2479544225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275504914 ↔ P 2479544225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 275504914 ≠ iter k 2479544225 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3736: u = 35 + 3736*256 = 956451, B = 550915858, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 550915858 = 1 ∧ iter 156 4958242721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550915858 ↔ P 4958242721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55153793. -/
theorem cell7_meet : iter 16 550915858 = iter 16 4958242721 := by
  decide +kernel
/-- Cell 8 at j = 3736: u = 419 + 3736*512 = 1913251, B = 1102032658, arrivals 211/211. -/
theorem cell8_arrivals :
    iter 211 1102032658 = 1 ∧ iter 211 9918293921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1102032658 ↔ P 9918293921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 82745777. -/
theorem cell8_meet : iter 18 1102032658 = iter 18 9918293921 := by
  decide +kernel
/-- Cell 9 at j = 3736: u = 675 + 3736*1024 = 3826339, B = 2203971346, arrivals 128/147. -/
theorem cell9_arrivals :
    iter 128 2203971346 = 1 ∧ iter 147 19835742113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2203971346 ↔ P 19835742113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2203971346 ≠ iter k 19835742113 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3736: u = 163 + 3736*2048 = 7651491, B = 4407258898, arrivals 159/289. -/
theorem cell10_arrivals :
    iter 159 4407258898 = 1 ∧ iter 289 39665330081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4407258898 ↔ P 39665330081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 288, value 2. -/
theorem cell10_meet : iter 288 4407258898 = iter 288 39665330081 := by
  decide +kernel
/-- Cell 11 at j = 3736: u = 1187 + 3736*4096 = 15303843, B = 8815013650, arrivals 160/130. -/
theorem cell11_arrivals :
    iter 160 8815013650 = 1 ∧ iter 130 79335122849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8815013650 ↔ P 79335122849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 8815013650 = iter 159 79335122849 := by
  decide +kernel
/-- Cell 12 at j = 3736: u = 7331 + 3736*8192 = 30612643, B = 17632882450, arrivals 142/207. -/
theorem cell12_arrivals :
    iter 142 17632882450 = 1 ∧ iter 207 158695942049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17632882450 ↔ P 158695942049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17632882450 ≠ iter k 158695942049 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3736: u = 3235 + 3736*16384 = 61213859, B = 35259182866, arrivals 105/292. -/
theorem cell13_arrivals :
    iter 105 35259182866 = 1 ∧ iter 292 317332645793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35259182866 ↔ P 317332645793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35259182866 ≠ iter k 317332645793 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3736: u = 11427 + 3736*32768 = 122432675, B = 70521220882, arrivals 209/209. -/
theorem cell14_arrivals :
    iter 209 70521220882 = 1 ∧ iter 209 634690987937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70521220882 ↔ P 634690987937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 78533966. -/
theorem cell14_meet : iter 32 70521220882 = iter 32 634690987937 := by
  decide +kernel
/-- Cell 16 at j = 3736: u = 27811 + 3736*131072 = 489712803, B = 282074574610, arrivals 219/135. -/
theorem cell16_arrivals :
    iter 219 282074574610 = 1 ∧ iter 135 2538671171489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282074574610 ↔ P 2538671171489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 282074574610 = iter 218 2538671171489 := by
  decide +kernel
/-- Cell 17 at j = 3736: u = 224419 + 3736*262144 = 979594403, B = 564246376210, arrivals 239/239. -/
theorem cell17_arrivals :
    iter 239 564246376210 = 1 ∧ iter 239 5078217385889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564246376210 ↔ P 5078217385889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 143, value 3422. -/
theorem cell17_meet : iter 143 564246376210 = iter 143 5078217385889 := by
  decide +kernel
/-- Cell 18 at j = 3736: u = 93347 + 3736*524288 = 1958833315, B = 1128287989522, arrivals 137/167. -/
theorem cell18_arrivals :
    iter 137 1128287989522 = 1 ∧ iter 167 10154591905697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1128287989522 ↔ P 10154591905697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 1128287989522 = iter 166 10154591905697 := by
  decide +kernel
/-- Cell 28 at j = 3736: u = 409824419 + 3736*452984832 = 1692761156771, B = 975030426300178, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 975030426300178 = 1 ∧ iter 191 8775273836701601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975030426300178 ↔ P 8775273836701601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 64417252682. -/
theorem cell28_meet : iter 44 975030426300178 = iter 44 8775273836701601 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3736: [0, 5, 6, 9, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4303954 ≠ iter k 38735585 ∧
    iter k 137725714 ≠ iter k 1239531425 ∧
    iter k 275504914 ≠ iter k 2479544225 ∧
    iter k 2203971346 ≠ iter k 19835742113 ∧
    iter k 17632882450 ≠ iter k 158695942049 ∧
    iter k 35259182866 ≠ iter k 317332645793 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3736
