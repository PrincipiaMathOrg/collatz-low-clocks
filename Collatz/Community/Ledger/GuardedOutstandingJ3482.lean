set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3482.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3482, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3482 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3482.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3482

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










/-- Cell 0 at j = 3482: u = 0 + 3482*2 = 6964, B = 4011346, arrivals 95/168. -/
theorem cell0_arrivals :
    iter 95 4011346 = 1 ∧ iter 168 36102113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4011346 ↔ P 36102113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4011346 ≠ iter k 36102113 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3482: u = 1 + 3482*4 = 13929, B = 8023186, arrivals 112/112. -/
theorem cell1_arrivals :
    iter 112 8023186 = 1 ∧ iter 112 72208673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8023186 ↔ P 72208673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 60311. -/
theorem cell1_meet : iter 34 8023186 = iter 34 72208673 := by
  decide +kernel
/-- Cell 2 at j = 3482: u = 7 + 3482*8 = 27863, B = 16049170, arrivals 208/151. -/
theorem cell2_arrivals :
    iter 208 16049170 = 1 ∧ iter 151 144442529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16049170 ↔ P 144442529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16049170 ≠ iter k 144442529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3482: u = 11 + 3482*16 = 55723, B = 32096530, arrivals 82/106. -/
theorem cell3_arrivals :
    iter 82 32096530 = 1 ∧ iter 106 288868769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32096530 ↔ P 288868769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 2. -/
theorem cell3_meet : iter 105 32096530 = iter 105 288868769 := by
  decide +kernel
/-- Cell 4 at j = 3482: u = 19 + 3482*32 = 111443, B = 64191250, arrivals 107/191. -/
theorem cell4_arrivals :
    iter 107 64191250 = 1 ∧ iter 191 577721249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64191250 ↔ P 577721249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 190, value 2. -/
theorem cell4_meet : iter 190 64191250 = iter 190 577721249 := by
  decide +kernel
/-- Cell 5 at j = 3482: u = 3 + 3482*64 = 222851, B = 128362258, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 128362258 = 1 ∧ iter 116 1155260321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128362258 ↔ P 1155260321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 94, value 173. -/
theorem cell5_meet : iter 94 128362258 = iter 94 1155260321 := by
  decide +kernel
/-- Cell 6 at j = 3482: u = 99 + 3482*128 = 445795, B = 256778002, arrivals 109/117. -/
theorem cell6_arrivals :
    iter 109 256778002 = 1 ∧ iter 117 2311002017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256778002 ↔ P 2311002017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 116, value 2. -/
theorem cell6_meet : iter 116 256778002 = iter 116 2311002017 := by
  decide +kernel
/-- Cell 7 at j = 3482: u = 35 + 3482*256 = 891427, B = 513462034, arrivals 156/86. -/
theorem cell7_arrivals :
    iter 156 513462034 = 1 ∧ iter 86 4621158305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513462034 ↔ P 4621158305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 155, value 2. -/
theorem cell7_meet : iter 155 513462034 = iter 155 4621158305 := by
  decide +kernel
/-- Cell 8 at j = 3482: u = 419 + 3482*512 = 1783203, B = 1027125010, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1027125010 = 1 ∧ iter 157 9244125089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1027125010 ↔ P 9244125089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 878460491. -/
theorem cell8_meet : iter 24 1027125010 = iter 24 9244125089 := by
  decide +kernel
/-- Cell 9 at j = 3482: u = 675 + 3482*1024 = 3566243, B = 2054156050, arrivals 196/158. -/
theorem cell9_arrivals :
    iter 196 2054156050 = 1 ∧ iter 158 18487404449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2054156050 ↔ P 18487404449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 195, value 2. -/
theorem cell9_meet : iter 195 2054156050 = iter 195 18487404449 := by
  decide +kernel
/-- Cell 10 at j = 3482: u = 163 + 3482*2048 = 7131299, B = 4107628306, arrivals 121/159. -/
theorem cell10_arrivals :
    iter 121 4107628306 = 1 ∧ iter 159 36968654753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4107628306 ↔ P 36968654753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4107628306 = iter 158 36968654753 := by
  decide +kernel
/-- Cell 11 at j = 3482: u = 1187 + 3482*4096 = 14263459, B = 8215752466, arrivals 160/122. -/
theorem cell11_arrivals :
    iter 160 8215752466 = 1 ∧ iter 122 73941772193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8215752466 ↔ P 73941772193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 8215752466 = iter 159 73941772193 := by
  decide +kernel
/-- Cell 12 at j = 3482: u = 7331 + 3482*8192 = 28531875, B = 16434360082, arrivals 161/191. -/
theorem cell12_arrivals :
    iter 161 16434360082 = 1 ∧ iter 191 147909240737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16434360082 ↔ P 147909240737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 16434360082 = iter 190 147909240737 := by
  decide +kernel
/-- Cell 13 at j = 3482: u = 3235 + 3482*16384 = 57052323, B = 32862138130, arrivals 181/124. -/
theorem cell13_arrivals :
    iter 181 32862138130 = 1 ∧ iter 124 295759243169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32862138130 ↔ P 295759243169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32862138130 ≠ iter k 295759243169 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3482: u = 11427 + 3482*32768 = 114109603, B = 65727131410, arrivals 147/258. -/
theorem cell14_arrivals :
    iter 147 65727131410 = 1 ∧ iter 258 591544182689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65727131410 ↔ P 591544182689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65727131410 ≠ iter k 591544182689 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3482: u = 27811 + 3482*131072 = 456420515, B = 262898216722, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 262898216722 = 1 ∧ iter 149 2366083950497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262898216722 ↔ P 2366083950497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 121, value 37730. -/
theorem cell16_meet : iter 121 262898216722 = iter 121 2366083950497 := by
  decide +kernel
/-- Cell 17 at j = 3482: u = 224419 + 3482*262144 = 913009827, B = 525893660434, arrivals 185/204. -/
theorem cell17_arrivals :
    iter 185 525893660434 = 1 ∧ iter 204 4733042943905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525893660434 ↔ P 4733042943905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 525893660434 ≠ iter k 4733042943905 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3482: u = 93347 + 3482*524288 = 1825664163, B = 1051582557970, arrivals 194/197. -/
theorem cell18_arrivals :
    iter 194 1051582557970 = 1 ∧ iter 197 9464243021729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1051582557970 ↔ P 9464243021729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1051582557970 ≠ iter k 9464243021729 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3482: u = 409824419 + 3482*452984832 = 1577703009443, B = 908756933439250, arrivals 172/218. -/
theorem cell28_arrivals :
    iter 172 908756933439250 = 1 ∧ iter 218 8178812400953249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 908756933439250 ↔ P 8178812400953249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 217, value 2. -/
theorem cell28_meet : iter 217 908756933439250 = iter 217 8178812400953249 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3482: [0, 2, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4011346 ≠ iter k 36102113 ∧
    iter k 16049170 ≠ iter k 144442529 ∧
    iter k 32862138130 ≠ iter k 295759243169 ∧
    iter k 65727131410 ≠ iter k 591544182689 ∧
    iter k 525893660434 ≠ iter k 4733042943905 ∧
    iter k 1051582557970 ≠ iter k 9464243021729 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3482
