set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2456.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2456, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2456 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2456.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2456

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










/-- Cell 0 at j = 2456: u = 0 + 2456*2 = 4912, B = 2829394, arrivals 177/131. -/
theorem cell0_arrivals :
    iter 177 2829394 = 1 ∧ iter 131 25464545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2829394 ↔ P 25464545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 176, value 2. -/
theorem cell0_meet : iter 176 2829394 = iter 176 25464545 := by
  decide +kernel
/-- Cell 1 at j = 2456: u = 1 + 2456*4 = 9825, B = 5659282, arrivals 178/75. -/
theorem cell1_arrivals :
    iter 178 5659282 = 1 ∧ iter 75 50933537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5659282 ↔ P 50933537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5659282 ≠ iter k 50933537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2456: u = 7 + 2456*8 = 19655, B = 11321362, arrivals 125/79. -/
theorem cell2_arrivals :
    iter 125 11321362 = 1 ∧ iter 79 101892257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11321362 ↔ P 101892257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 11321362 = iter 124 101892257 := by
  decide +kernel
/-- Cell 3 at j = 2456: u = 11 + 2456*16 = 39307, B = 22640914, arrivals 153/180. -/
theorem cell3_arrivals :
    iter 153 22640914 = 1 ∧ iter 180 203768225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22640914 ↔ P 203768225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22640914 ≠ iter k 203768225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2456: u = 19 + 2456*32 = 78611, B = 45280018, arrivals 116/143. -/
theorem cell4_arrivals :
    iter 116 45280018 = 1 ∧ iter 143 407520161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45280018 ↔ P 407520161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45280018 ≠ iter k 407520161 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2456: u = 3 + 2456*64 = 157187, B = 90539794, arrivals 136/136. -/
theorem cell5_arrivals :
    iter 136 90539794 = 1 ∧ iter 136 814858145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90539794 ↔ P 814858145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 8603912. -/
theorem cell5_meet : iter 24 90539794 = iter 24 814858145 := by
  decide +kernel
/-- Cell 6 at j = 2456: u = 99 + 2456*128 = 314467, B = 181133074, arrivals 183/164. -/
theorem cell6_arrivals :
    iter 183 181133074 = 1 ∧ iter 164 1630197665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181133074 ↔ P 1630197665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 181133074 ≠ iter k 1630197665 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2456: u = 35 + 2456*256 = 628771, B = 362172178, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 362172178 = 1 ∧ iter 157 3259549601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362172178 ↔ P 3259549601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36258113. -/
theorem cell7_meet : iter 16 362172178 = iter 16 3259549601 := by
  decide +kernel
/-- Cell 8 at j = 2456: u = 419 + 2456*512 = 1257891, B = 724545298, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 724545298 = 1 ∧ iter 158 6520907681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724545298 ↔ P 6520907681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 54402257. -/
theorem cell8_meet : iter 18 724545298 = iter 18 6520907681 := by
  decide +kernel
/-- Cell 9 at j = 2456: u = 675 + 2456*1024 = 2515619, B = 1448996626, arrivals 197/159. -/
theorem cell9_arrivals :
    iter 197 1448996626 = 1 ∧ iter 159 13040969633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1448996626 ↔ P 13040969633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 196, value 2. -/
theorem cell9_meet : iter 196 1448996626 = iter 196 13040969633 := by
  decide +kernel
/-- Cell 10 at j = 2456: u = 163 + 2456*2048 = 5030051, B = 2897309458, arrivals 160/122. -/
theorem cell10_arrivals :
    iter 160 2897309458 = 1 ∧ iter 122 26075785121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2897309458 ↔ P 26075785121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 2897309458 = iter 159 26075785121 := by
  decide +kernel
/-- Cell 11 at j = 2456: u = 1187 + 2456*4096 = 10060963, B = 5795114770, arrivals 188/134. -/
theorem cell11_arrivals :
    iter 188 5795114770 = 1 ∧ iter 134 52156032929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5795114770 ↔ P 52156032929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 187, value 2. -/
theorem cell11_meet : iter 187 5795114770 = iter 187 52156032929 := by
  decide +kernel
/-- Cell 12 at j = 2456: u = 7331 + 2456*8192 = 20126883, B = 11593084690, arrivals 143/151. -/
theorem cell12_arrivals :
    iter 143 11593084690 = 1 ∧ iter 151 104337762209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11593084690 ↔ P 104337762209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 2. -/
theorem cell12_meet : iter 150 11593084690 = iter 150 104337762209 := by
  decide +kernel
/-- Cell 13 at j = 2456: u = 3235 + 2456*16384 = 40242339, B = 23179587346, arrivals 250/228. -/
theorem cell13_arrivals :
    iter 250 23179587346 = 1 ∧ iter 228 208616286113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23179587346 ↔ P 208616286113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 249, value 2. -/
theorem cell13_meet : iter 249 23179587346 = iter 249 208616286113 := by
  decide +kernel
/-- Cell 14 at j = 2456: u = 11427 + 2456*32768 = 80489635, B = 46362029842, arrivals 153/164. -/
theorem cell14_arrivals :
    iter 153 46362029842 = 1 ∧ iter 164 417258268577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46362029842 ↔ P 417258268577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46362029842 ≠ iter k 417258268577 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2456: u = 27811 + 2456*131072 = 321940643, B = 185437810450, arrivals 231/231. -/
theorem cell16_arrivals :
    iter 231 185437810450 = 1 ∧ iter 231 1668940294049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185437810450 ↔ P 1668940294049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 130680578. -/
theorem cell16_meet : iter 39 185437810450 = iter 39 1668940294049 := by
  decide +kernel
/-- Cell 17 at j = 2456: u = 224419 + 2456*262144 = 644050083, B = 370972847890, arrivals 94/324. -/
theorem cell17_arrivals :
    iter 94 370972847890 = 1 ∧ iter 324 3338755631009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370972847890 ↔ P 3338755631009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 323, value 2. -/
theorem cell17_meet : iter 323 370972847890 = iter 323 3338755631009 := by
  decide +kernel
/-- Cell 18 at j = 2456: u = 93347 + 2456*524288 = 1287744675, B = 741740932882, arrivals 195/260. -/
theorem cell18_arrivals :
    iter 195 741740932882 = 1 ∧ iter 260 6675668395937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 741740932882 ↔ P 6675668395937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 741740932882 ≠ iter k 6675668395937 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2456: u = 409824419 + 2456*452984832 = 1112940571811, B = 641053769363218, arrivals 173/284. -/
theorem cell28_arrivals :
    iter 173 641053769363218 = 1 ∧ iter 284 5769483924268961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641053769363218 ↔ P 5769483924268961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 641053769363218 ≠ iter k 5769483924268961 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2456: [1, 3, 4, 6, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5659282 ≠ iter k 50933537 ∧
    iter k 22640914 ≠ iter k 203768225 ∧
    iter k 45280018 ≠ iter k 407520161 ∧
    iter k 181133074 ≠ iter k 1630197665 ∧
    iter k 46362029842 ≠ iter k 417258268577 ∧
    iter k 741740932882 ≠ iter k 6675668395937 ∧
    iter k 641053769363218 ≠ iter k 5769483924268961 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2456
