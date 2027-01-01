set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2742.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2742, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2742 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2742.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2742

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










/-- Cell 0 at j = 2742: u = 0 + 2742*2 = 5484, B = 3158866, arrivals 101/85. -/
theorem cell0_arrivals :
    iter 101 3158866 = 1 ∧ iter 85 28429793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3158866 ↔ P 28429793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 3158866 = iter 100 28429793 := by
  decide +kernel
/-- Cell 1 at j = 2742: u = 1 + 2742*4 = 10969, B = 6318226, arrivals 129/86. -/
theorem cell1_arrivals :
    iter 129 6318226 = 1 ∧ iter 86 56864033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6318226 ↔ P 56864033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6318226 ≠ iter k 56864033 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2742: u = 7 + 2742*8 = 21943, B = 12639250, arrivals 111/87. -/
theorem cell2_arrivals :
    iter 111 12639250 = 1 ∧ iter 87 113753249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12639250 ↔ P 113753249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 12639250 = iter 110 113753249 := by
  decide +kernel
/-- Cell 3 at j = 2742: u = 11 + 2742*16 = 43883, B = 25276690, arrivals 131/158. -/
theorem cell3_arrivals :
    iter 131 25276690 = 1 ∧ iter 158 227490209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25276690 ↔ P 227490209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25276690 ≠ iter k 227490209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2742: u = 19 + 2742*32 = 87763, B = 50551570, arrivals 89/121. -/
theorem cell4_arrivals :
    iter 89 50551570 = 1 ∧ iter 121 454964129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50551570 ↔ P 454964129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 50551570 = iter 120 454964129 := by
  decide +kernel
/-- Cell 5 at j = 2742: u = 3 + 2742*64 = 175491, B = 101082898, arrivals 106/179. -/
theorem cell5_arrivals :
    iter 106 101082898 = 1 ∧ iter 179 909746081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101082898 ↔ P 909746081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 101082898 ≠ iter k 909746081 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2742: u = 99 + 2742*128 = 351075, B = 202219282, arrivals 180/142. -/
theorem cell6_arrivals :
    iter 180 202219282 = 1 ∧ iter 142 1819973537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202219282 ↔ P 1819973537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 202219282 = iter 179 1819973537 := by
  decide +kernel
/-- Cell 7 at j = 2742: u = 35 + 2742*256 = 701987, B = 404344594, arrivals 181/181. -/
theorem cell7_arrivals :
    iter 181 404344594 = 1 ∧ iter 181 3639101345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404344594 ↔ P 3639101345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 81, value 18299. -/
theorem cell7_meet : iter 81 404344594 = iter 81 3639101345 := by
  decide +kernel
/-- Cell 8 at j = 2742: u = 419 + 2742*512 = 1404323, B = 808890130, arrivals 163/109. -/
theorem cell8_arrivals :
    iter 163 808890130 = 1 ∧ iter 109 7280011169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 808890130 ↔ P 7280011169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 808890130 = iter 162 7280011169 := by
  decide +kernel
/-- Cell 9 at j = 2742: u = 675 + 2742*1024 = 2808483, B = 1617686290, arrivals 183/194. -/
theorem cell9_arrivals :
    iter 183 1617686290 = 1 ∧ iter 194 14559176609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1617686290 ↔ P 14559176609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1617686290 ≠ iter k 14559176609 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2742: u = 163 + 2742*2048 = 5615779, B = 3234688786, arrivals 95/195. -/
theorem cell10_arrivals :
    iter 95 3234688786 = 1 ∧ iter 195 29112199073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3234688786 ↔ P 29112199073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 3234688786 = iter 194 29112199073 := by
  decide +kernel
/-- Cell 11 at j = 2742: u = 1187 + 2742*4096 = 11232419, B = 6469873426, arrivals 166/212. -/
theorem cell11_arrivals :
    iter 166 6469873426 = 1 ∧ iter 212 58228860833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6469873426 ↔ P 58228860833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 211, value 2. -/
theorem cell11_meet : iter 211 6469873426 = iter 211 58228860833 := by
  decide +kernel
/-- Cell 12 at j = 2742: u = 7331 + 2742*8192 = 22469795, B = 12942602002, arrivals 129/129. -/
theorem cell12_arrivals :
    iter 129 12942602002 = 1 ∧ iter 129 116483418017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12942602002 ↔ P 116483418017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 41, value 6840623. -/
theorem cell12_meet : iter 41 12942602002 = iter 41 116483418017 := by
  decide +kernel
/-- Cell 13 at j = 2742: u = 3235 + 2742*16384 = 44928163, B = 25878621970, arrivals 206/206. -/
theorem cell13_arrivals :
    iter 206 25878621970 = 1 ∧ iter 206 232907597729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25878621970 ↔ P 232907597729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 117, value 19808. -/
theorem cell13_meet : iter 117 25878621970 = iter 117 232907597729 := by
  decide +kernel
/-- Cell 14 at j = 2742: u = 11427 + 2742*32768 = 89861283, B = 51760099090, arrivals 215/207. -/
theorem cell14_arrivals :
    iter 215 51760099090 = 1 ∧ iter 207 465840891809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51760099090 ↔ P 465840891809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 214, value 2. -/
theorem cell14_meet : iter 214 51760099090 = iter 214 465840891809 := by
  decide +kernel
/-- Cell 16 at j = 2742: u = 27811 + 2742*131072 = 359427235, B = 207030087442, arrivals 209/209. -/
theorem cell16_arrivals :
    iter 209 207030087442 = 1 ∧ iter 209 1863270786977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207030087442 ↔ P 1863270786977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 230553209. -/
theorem cell16_meet : iter 32 207030087442 = iter 32 1863270786977 := by
  decide +kernel
/-- Cell 17 at j = 2742: u = 224419 + 2742*262144 = 719023267, B = 414157401874, arrivals 102/153. -/
theorem cell17_arrivals :
    iter 102 414157401874 = 1 ∧ iter 153 3727416616865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414157401874 ↔ P 3727416616865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 414157401874 ≠ iter k 3727416616865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2742: u = 93347 + 2742*524288 = 1437691043, B = 828110040850, arrivals 173/173. -/
theorem cell18_arrivals :
    iter 173 828110040850 = 1 ∧ iter 173 7452990367649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828110040850 ↔ P 7452990367649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 139, value 8930. -/
theorem cell18_meet : iter 139 828110040850 = iter 139 7452990367649 := by
  decide +kernel
/-- Cell 28 at j = 2742: u = 409824419 + 2742*452984832 = 1242494233763, B = 715676678647570, arrivals 159/224. -/
theorem cell28_arrivals :
    iter 159 715676678647570 = 1 ∧ iter 224 6441090107828129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 715676678647570 ↔ P 6441090107828129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 715676678647570 ≠ iter k 6441090107828129 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2742: [1, 3, 5, 9, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6318226 ≠ iter k 56864033 ∧
    iter k 25276690 ≠ iter k 227490209 ∧
    iter k 101082898 ≠ iter k 909746081 ∧
    iter k 1617686290 ≠ iter k 14559176609 ∧
    iter k 414157401874 ≠ iter k 3727416616865 ∧
    iter k 715676678647570 ≠ iter k 6441090107828129 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2742
