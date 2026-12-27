set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2206.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2206, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2206 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2206.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2206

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










/-- Cell 0 at j = 2206: u = 0 + 2206*2 = 4412, B = 2541394, arrivals 123/115. -/
theorem cell0_arrivals :
    iter 123 2541394 = 1 ∧ iter 115 22872545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2541394 ↔ P 22872545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 2541394 = iter 122 22872545 := by
  decide +kernel
/-- Cell 1 at j = 2206: u = 1 + 2206*4 = 8825, B = 5083282, arrivals 162/105. -/
theorem cell1_arrivals :
    iter 162 5083282 = 1 ∧ iter 105 45749537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5083282 ↔ P 45749537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5083282 ≠ iter k 45749537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2206: u = 7 + 2206*8 = 17655, B = 10169362, arrivals 163/174. -/
theorem cell2_arrivals :
    iter 163 10169362 = 1 ∧ iter 174 91524257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10169362 ↔ P 91524257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10169362 ≠ iter k 91524257 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2206: u = 11 + 2206*16 = 35307, B = 20336914, arrivals 107/164. -/
theorem cell3_arrivals :
    iter 107 20336914 = 1 ∧ iter 164 183032225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20336914 ↔ P 183032225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20336914 ≠ iter k 183032225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2206: u = 19 + 2206*32 = 70611, B = 40672018, arrivals 62/165. -/
theorem cell4_arrivals :
    iter 62 40672018 = 1 ∧ iter 165 366048161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40672018 ↔ P 366048161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40672018 ≠ iter k 366048161 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2206: u = 3 + 2206*64 = 141187, B = 81323794, arrivals 109/250. -/
theorem cell5_arrivals :
    iter 109 81323794 = 1 ∧ iter 250 731914145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81323794 ↔ P 731914145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 81323794 ≠ iter k 731914145 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2206: u = 99 + 2206*128 = 282467, B = 162701074, arrivals 194/148. -/
theorem cell6_arrivals :
    iter 194 162701074 = 1 ∧ iter 148 1464309665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162701074 ↔ P 1464309665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 193, value 2. -/
theorem cell6_meet : iter 193 162701074 = iter 193 1464309665 := by
  decide +kernel
/-- Cell 7 at j = 2206: u = 35 + 2206*256 = 564771, B = 325308178, arrivals 252/65. -/
theorem cell7_arrivals :
    iter 252 325308178 = 1 ∧ iter 65 2927773601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325308178 ↔ P 2927773601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 325308178 ≠ iter k 2927773601 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2206: u = 419 + 2206*512 = 1129891, B = 650817298, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 650817298 = 1 ∧ iter 150 5857355681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650817298 ↔ P 5857355681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 73299620. -/
theorem cell8_meet : iter 19 650817298 = iter 19 5857355681 := by
  decide +kernel
/-- Cell 9 at j = 2206: u = 675 + 2206*1024 = 2259619, B = 1301540626, arrivals 81/162. -/
theorem cell9_arrivals :
    iter 81 1301540626 = 1 ∧ iter 162 11713865633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1301540626 ↔ P 11713865633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1301540626 ≠ iter k 11713865633 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2206: u = 163 + 2206*2048 = 4518051, B = 2602397458, arrivals 125/255. -/
theorem cell10_arrivals :
    iter 125 2602397458 = 1 ∧ iter 255 23421577121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2602397458 ↔ P 23421577121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 254, value 2. -/
theorem cell10_meet : iter 254 2602397458 = iter 254 23421577121 := by
  decide +kernel
/-- Cell 11 at j = 2206: u = 1187 + 2206*4096 = 9036963, B = 5205290770, arrivals 191/115. -/
theorem cell11_arrivals :
    iter 191 5205290770 = 1 ∧ iter 115 46847616929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5205290770 ↔ P 46847616929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 190, value 2. -/
theorem cell11_meet : iter 190 5205290770 = iter 190 46847616929 := by
  decide +kernel
/-- Cell 12 at j = 2206: u = 7331 + 2206*8192 = 18078883, B = 10413436690, arrivals 116/173. -/
theorem cell12_arrivals :
    iter 116 10413436690 = 1 ∧ iter 173 93720930209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10413436690 ↔ P 93720930209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10413436690 ≠ iter k 93720930209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2206: u = 3235 + 2206*16384 = 36146339, B = 20820291346, arrivals 193/193. -/
theorem cell13_arrivals :
    iter 193 20820291346 = 1 ∧ iter 193 187382622113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20820291346 ↔ P 187382622113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 141013568. -/
theorem cell13_meet : iter 50 20820291346 = iter 50 187382622113 := by
  decide +kernel
/-- Cell 14 at j = 2206: u = 11427 + 2206*32768 = 72297635, B = 41643437842, arrivals 156/156. -/
theorem cell14_arrivals :
    iter 156 41643437842 = 1 ∧ iter 156 374790940577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41643437842 ↔ P 374790940577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 60, value 22310318. -/
theorem cell14_meet : iter 60 41643437842 = iter 60 374790940577 := by
  decide +kernel
/-- Cell 16 at j = 2206: u = 27811 + 2206*131072 = 289172643, B = 166563442450, arrivals 112/242. -/
theorem cell16_arrivals :
    iter 112 166563442450 = 1 ∧ iter 242 1499070982049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166563442450 ↔ P 1499070982049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 241, value 2. -/
theorem cell16_meet : iter 241 166563442450 = iter 241 1499070982049 := by
  decide +kernel
/-- Cell 17 at j = 2206: u = 224419 + 2206*262144 = 578514083, B = 333224111890, arrivals 121/159. -/
theorem cell17_arrivals :
    iter 121 333224111890 = 1 ∧ iter 159 2999017007009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333224111890 ↔ P 2999017007009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 158, value 2. -/
theorem cell17_meet : iter 158 333224111890 = iter 158 2999017007009 := by
  decide +kernel
/-- Cell 18 at j = 2206: u = 93347 + 2206*524288 = 1156672675, B = 666243460882, arrivals 160/179. -/
theorem cell18_arrivals :
    iter 160 666243460882 = 1 ∧ iter 179 5996191147937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 666243460882 ↔ P 5996191147937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 666243460882 ≠ iter k 5996191147937 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2206: u = 409824419 + 2206*452984832 = 999694363811, B = 575823953555218, arrivals 249/249. -/
theorem cell28_arrivals :
    iter 249 575823953555218 = 1 ∧ iter 249 5182415581996961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575823953555218 ↔ P 5182415581996961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 128394829424. -/
theorem cell28_meet : iter 47 575823953555218 = iter 47 5182415581996961 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2206: [1, 2, 3, 4, 5, 7, 9, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5083282 ≠ iter k 45749537 ∧
    iter k 10169362 ≠ iter k 91524257 ∧
    iter k 20336914 ≠ iter k 183032225 ∧
    iter k 40672018 ≠ iter k 366048161 ∧
    iter k 81323794 ≠ iter k 731914145 ∧
    iter k 325308178 ≠ iter k 2927773601 ∧
    iter k 1301540626 ≠ iter k 11713865633 ∧
    iter k 10413436690 ≠ iter k 93720930209 ∧
    iter k 666243460882 ≠ iter k 5996191147937 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2206
