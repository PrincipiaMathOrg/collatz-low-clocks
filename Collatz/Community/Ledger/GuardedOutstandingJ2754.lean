set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2754.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2754, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2754 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2754.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2754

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










/-- Cell 0 at j = 2754: u = 0 + 2754*2 = 5508, B = 3172690, arrivals 136/136. -/
theorem cell0_arrivals :
    iter 136 3172690 = 1 ∧ iter 136 28554209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3172690 ↔ P 28554209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 71, value 5447. -/
theorem cell0_meet : iter 71 3172690 = iter 71 28554209 := by
  decide +kernel
/-- Cell 1 at j = 2754: u = 1 + 2754*4 = 11017, B = 6345874, arrivals 72/194. -/
theorem cell1_arrivals :
    iter 72 6345874 = 1 ∧ iter 194 57112865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6345874 ↔ P 57112865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 193, value 2. -/
theorem cell1_meet : iter 193 6345874 = iter 193 57112865 := by
  decide +kernel
/-- Cell 2 at j = 2754: u = 7 + 2754*8 = 22039, B = 12694546, arrivals 73/73. -/
theorem cell2_arrivals :
    iter 73 12694546 = 1 ∧ iter 73 114250913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12694546 ↔ P 114250913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 43, value 45290. -/
theorem cell2_meet : iter 43 12694546 = iter 43 114250913 := by
  decide +kernel
/-- Cell 3 at j = 2754: u = 11 + 2754*16 = 44075, B = 25387282, arrivals 120/196. -/
theorem cell3_arrivals :
    iter 120 25387282 = 1 ∧ iter 196 228485537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25387282 ↔ P 228485537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 195, value 2. -/
theorem cell3_meet : iter 195 25387282 = iter 195 228485537 := by
  decide +kernel
/-- Cell 4 at j = 2754: u = 19 + 2754*32 = 88147, B = 50772754, arrivals 121/121. -/
theorem cell4_arrivals :
    iter 121 50772754 = 1 ∧ iter 121 456954785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50772754 ↔ P 456954785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 66, value 3827. -/
theorem cell4_meet : iter 66 50772754 = iter 66 456954785 := by
  decide +kernel
/-- Cell 5 at j = 2754: u = 3 + 2754*64 = 176259, B = 101525266, arrivals 141/141. -/
theorem cell5_arrivals :
    iter 141 101525266 = 1 ∧ iter 141 913727393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101525266 ↔ P 913727393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 44, value 543305. -/
theorem cell5_meet : iter 44 101525266 = iter 44 913727393 := by
  decide +kernel
/-- Cell 6 at j = 2754: u = 99 + 2754*128 = 352611, B = 203104018, arrivals 180/180. -/
theorem cell6_arrivals :
    iter 180 203104018 = 1 ∧ iter 180 1827936161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203104018 ↔ P 1827936161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 30916124. -/
theorem cell6_meet : iter 36 203104018 = iter 36 1827936161 := by
  decide +kernel
/-- Cell 7 at j = 2754: u = 35 + 2754*256 = 705059, B = 406114066, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 406114066 = 1 ∧ iter 124 3655026593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406114066 ↔ P 3655026593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 100, value 692. -/
theorem cell7_meet : iter 100 406114066 = iter 100 3655026593 := by
  decide +kernel
/-- Cell 8 at j = 2754: u = 419 + 2754*512 = 1410467, B = 812429074, arrivals 163/182. -/
theorem cell8_arrivals :
    iter 163 812429074 = 1 ∧ iter 182 7311861665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 812429074 ↔ P 7311861665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 812429074 ≠ iter k 7311861665 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2754: u = 675 + 2754*1024 = 2820771, B = 1624764178, arrivals 99/164. -/
theorem cell9_arrivals :
    iter 99 1624764178 = 1 ∧ iter 164 14622877601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1624764178 ↔ P 14622877601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1624764178 ≠ iter k 14622877601 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2754: u = 163 + 2754*2048 = 5640355, B = 3248844562, arrivals 81/203. -/
theorem cell10_arrivals :
    iter 81 3248844562 = 1 ∧ iter 203 29239601057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3248844562 ↔ P 29239601057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 3248844562 = iter 202 29239601057 := by
  decide +kernel
/-- Cell 11 at j = 2754: u = 1187 + 2754*4096 = 11281571, B = 6498184978, arrivals 128/204. -/
theorem cell11_arrivals :
    iter 128 6498184978 = 1 ∧ iter 204 58483664801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6498184978 ↔ P 58483664801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 2. -/
theorem cell11_meet : iter 203 6498184978 = iter 203 58483664801 := by
  decide +kernel
/-- Cell 12 at j = 2754: u = 7331 + 2754*8192 = 22568099, B = 12999225106, arrivals 167/167. -/
theorem cell12_arrivals :
    iter 167 12999225106 = 1 ∧ iter 167 116993025953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12999225106 ↔ P 116993025953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 139, value 1262. -/
theorem cell12_meet : iter 139 12999225106 = iter 139 116993025953 := by
  decide +kernel
/-- Cell 13 at j = 2754: u = 3235 + 2754*16384 = 45124771, B = 25991868178, arrivals 130/168. -/
theorem cell13_arrivals :
    iter 130 25991868178 = 1 ∧ iter 168 233926813601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25991868178 ↔ P 233926813601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 25991868178 = iter 167 233926813601 := by
  decide +kernel
/-- Cell 14 at j = 2754: u = 11427 + 2754*32768 = 90254499, B = 51986591506, arrivals 196/207. -/
theorem cell14_arrivals :
    iter 196 51986591506 = 1 ∧ iter 207 467879323553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51986591506 ↔ P 467879323553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51986591506 ≠ iter k 467879323553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2754: u = 27811 + 2754*131072 = 361000099, B = 207936057106, arrivals 171/106. -/
theorem cell16_arrivals :
    iter 171 207936057106 = 1 ∧ iter 106 1871424513953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207936057106 ↔ P 1871424513953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 207936057106 ≠ iter k 1871424513953 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2754: u = 224419 + 2754*262144 = 722168995, B = 415969341202, arrivals 172/172. -/
theorem cell17_arrivals :
    iter 172 415969341202 = 1 ∧ iter 172 3743724070817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415969341202 ↔ P 3743724070817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 106, value 8049953. -/
theorem cell17_meet : iter 106 415969341202 = iter 106 3743724070817 := by
  decide +kernel
/-- Cell 18 at j = 2754: u = 93347 + 2754*524288 = 1443982499, B = 831733919506, arrivals 211/257. -/
theorem cell18_arrivals :
    iter 211 831733919506 = 1 ∧ iter 257 7485605275553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831733919506 ↔ P 7485605275553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 256, value 2. -/
theorem cell18_meet : iter 256 831733919506 = iter 256 7485605275553 := by
  decide +kernel
/-- Cell 28 at j = 2754: u = 409824419 + 2754*452984832 = 1247930051747, B = 718807709806354, arrivals 227/178. -/
theorem cell28_arrivals :
    iter 227 718807709806354 = 1 ∧ iter 178 6469269388257185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718807709806354 ↔ P 6469269388257185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 718807709806354 ≠ iter k 6469269388257185 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2754: [8, 9, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 812429074 ≠ iter k 7311861665 ∧
    iter k 1624764178 ≠ iter k 14622877601 ∧
    iter k 51986591506 ≠ iter k 467879323553 ∧
    iter k 207936057106 ≠ iter k 1871424513953 ∧
    iter k 718807709806354 ≠ iter k 6469269388257185 :=
  ⟨cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2754
