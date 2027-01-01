set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4153.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4153, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4153 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4153.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4153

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










/-- Cell 0 at j = 4153: u = 0 + 4153*2 = 8306, B = 4784338, arrivals 173/154. -/
theorem cell0_arrivals :
    iter 173 4784338 = 1 ∧ iter 154 43059041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4784338 ↔ P 43059041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4784338 ≠ iter k 43059041 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4153: u = 1 + 4153*4 = 16613, B = 9569170, arrivals 109/136. -/
theorem cell1_arrivals :
    iter 109 9569170 = 1 ∧ iter 136 86122529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9569170 ↔ P 86122529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9569170 ≠ iter k 86122529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4153: u = 7 + 4153*8 = 33231, B = 19141138, arrivals 91/102. -/
theorem cell2_arrivals :
    iter 91 19141138 = 1 ∧ iter 102 172270241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19141138 ↔ P 172270241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19141138 ≠ iter k 172270241 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4153: u = 11 + 4153*16 = 66459, B = 38280466, arrivals 184/157. -/
theorem cell3_arrivals :
    iter 184 38280466 = 1 ∧ iter 157 344524193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38280466 ↔ P 344524193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38280466 ≠ iter k 344524193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4153: u = 19 + 4153*32 = 132915, B = 76559122, arrivals 139/177. -/
theorem cell4_arrivals :
    iter 139 76559122 = 1 ∧ iter 177 689032097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76559122 ↔ P 689032097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 76559122 = iter 176 689032097 := by
  decide +kernel
/-- Cell 5 at j = 4153: u = 3 + 4153*64 = 265795, B = 153098002, arrivals 159/159. -/
theorem cell5_arrivals :
    iter 159 153098002 = 1 ∧ iter 159 1377882017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153098002 ↔ P 1377882017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 12275516. -/
theorem cell5_meet : iter 29 153098002 = iter 29 1377882017 := by
  decide +kernel
/-- Cell 6 at j = 4153: u = 99 + 4153*128 = 531683, B = 306249490, arrivals 106/106. -/
theorem cell6_arrivals :
    iter 106 306249490 = 1 ∧ iter 106 2756245409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306249490 ↔ P 2756245409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 34491971. -/
theorem cell6_meet : iter 19 306249490 = iter 19 2756245409 := by
  decide +kernel
/-- Cell 7 at j = 4153: u = 35 + 4153*256 = 1063203, B = 612405010, arrivals 180/180. -/
theorem cell7_arrivals :
    iter 180 612405010 = 1 ∧ iter 180 5511645089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612405010 ↔ P 5511645089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 91964477. -/
theorem cell7_meet : iter 17 612405010 = iter 17 5511645089 := by
  decide +kernel
/-- Cell 8 at j = 4153: u = 419 + 4153*512 = 2126755, B = 1225010962, arrivals 108/97. -/
theorem cell8_arrivals :
    iter 108 1225010962 = 1 ∧ iter 97 11025098657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1225010962 ↔ P 11025098657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1225010962 ≠ iter k 11025098657 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4153: u = 675 + 4153*1024 = 4253347, B = 2449927954, arrivals 144/163. -/
theorem cell9_arrivals :
    iter 144 2449927954 = 1 ∧ iter 163 22049351585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2449927954 ↔ P 22049351585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2449927954 ≠ iter k 22049351585 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4153: u = 163 + 4153*2048 = 8505507, B = 4899172114, arrivals 183/183. -/
theorem cell10_arrivals :
    iter 183 4899172114 = 1 ∧ iter 183 44092549025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4899172114 ↔ P 44092549025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 89, value 7796. -/
theorem cell10_meet : iter 89 4899172114 = iter 89 44092549025 := by
  decide +kernel
/-- Cell 11 at j = 4153: u = 1187 + 4153*4096 = 17011875, B = 9798840082, arrivals 100/160. -/
theorem cell11_arrivals :
    iter 100 9798840082 = 1 ∧ iter 160 88189560737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9798840082 ↔ P 88189560737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 9798840082 = iter 159 88189560737 := by
  decide +kernel
/-- Cell 12 at j = 4153: u = 7331 + 4153*8192 = 34028707, B = 19600535314, arrivals 101/269. -/
theorem cell12_arrivals :
    iter 101 19600535314 = 1 ∧ iter 269 176404817825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19600535314 ↔ P 176404817825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 268, value 2. -/
theorem cell12_meet : iter 268 19600535314 = iter 268 176404817825 := by
  decide +kernel
/-- Cell 13 at j = 4153: u = 3235 + 4153*16384 = 68045987, B = 39194488594, arrivals 186/186. -/
theorem cell13_arrivals :
    iter 186 39194488594 = 1 ∧ iter 186 352750397345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39194488594 ↔ P 352750397345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 62, value 5249576. -/
theorem cell13_meet : iter 62 39194488594 = iter 62 352750397345 := by
  decide +kernel
/-- Cell 14 at j = 4153: u = 11427 + 4153*32768 = 136096931, B = 78391832338, arrivals 187/187. -/
theorem cell14_arrivals :
    iter 187 78391832338 = 1 ∧ iter 187 705526491041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78391832338 ↔ P 705526491041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 1592818040. -/
theorem cell14_meet : iter 50 78391832338 = iter 50 705526491041 := by
  decide +kernel
/-- Cell 16 at j = 4153: u = 27811 + 4153*131072 = 544369827, B = 313557020434, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 313557020434 = 1 ∧ iter 189 2822013183905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313557020434 ↔ P 2822013183905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 349183919. -/
theorem cell16_meet : iter 32 313557020434 = iter 32 2822013183905 := by
  decide +kernel
/-- Cell 17 at j = 4153: u = 224419 + 4153*262144 = 1088908451, B = 627211267858, arrivals 106/209. -/
theorem cell17_arrivals :
    iter 106 627211267858 = 1 ∧ iter 209 5644901410721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627211267858 ↔ P 5644901410721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 627211267858 ≠ iter k 5644901410721 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4153: u = 93347 + 4153*524288 = 2177461411, B = 1254217772818, arrivals 167/237. -/
theorem cell18_arrivals :
    iter 167 1254217772818 = 1 ∧ iter 237 11287959955361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1254217772818 ↔ P 11287959955361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 236, value 2. -/
theorem cell18_meet : iter 236 1254217772818 = iter 236 11287959955361 := by
  decide +kernel
/-- Cell 28 at j = 4153: u = 409824419 + 4153*452984832 = 1881655831715, B = 1083833759067922, arrivals 158/158. -/
theorem cell28_arrivals :
    iter 158 1083833759067922 = 1 ∧ iter 158 9754503831611297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1083833759067922 ↔ P 9754503831611297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 127, value 371. -/
theorem cell28_meet : iter 127 1083833759067922 = iter 127 9754503831611297 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4153: [0, 1, 2, 3, 8, 9, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4784338 ≠ iter k 43059041 ∧
    iter k 9569170 ≠ iter k 86122529 ∧
    iter k 19141138 ≠ iter k 172270241 ∧
    iter k 38280466 ≠ iter k 344524193 ∧
    iter k 1225010962 ≠ iter k 11025098657 ∧
    iter k 2449927954 ≠ iter k 22049351585 ∧
    iter k 627211267858 ≠ iter k 5644901410721 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4153
