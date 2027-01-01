set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4093.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4093, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4093 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4093.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4093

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










/-- Cell 0 at j = 4093: u = 0 + 4093*2 = 8186, B = 4715218, arrivals 51/89. -/
theorem cell0_arrivals :
    iter 51 4715218 = 1 ∧ iter 89 42436961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4715218 ↔ P 42436961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 88, value 2. -/
theorem cell0_meet : iter 88 4715218 = iter 88 42436961 := by
  decide +kernel
/-- Cell 1 at j = 4093: u = 1 + 4093*4 = 16373, B = 9430930, arrivals 128/193. -/
theorem cell1_arrivals :
    iter 128 9430930 = 1 ∧ iter 193 84878369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9430930 ↔ P 84878369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9430930 ≠ iter k 84878369 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4093: u = 7 + 4093*8 = 32751, B = 18864658, arrivals 240/148. -/
theorem cell2_arrivals :
    iter 240 18864658 = 1 ∧ iter 148 169781921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18864658 ↔ P 169781921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 239, value 2. -/
theorem cell2_meet : iter 239 18864658 = iter 239 169781921 := by
  decide +kernel
/-- Cell 3 at j = 4093: u = 11 + 4093*16 = 65499, B = 37727506, arrivals 176/176. -/
theorem cell3_arrivals :
    iter 176 37727506 = 1 ∧ iter 176 339547553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37727506 ↔ P 339547553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 2124569. -/
theorem cell3_meet : iter 20 37727506 = iter 20 339547553 := by
  decide +kernel
/-- Cell 4 at j = 4093: u = 19 + 4093*32 = 130995, B = 75453202, arrivals 150/150. -/
theorem cell4_arrivals :
    iter 150 75453202 = 1 ∧ iter 150 679078817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75453202 ↔ P 679078817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 132, value 938. -/
theorem cell4_meet : iter 132 75453202 = iter 132 679078817 := by
  decide +kernel
/-- Cell 5 at j = 4093: u = 3 + 4093*64 = 261955, B = 150886162, arrivals 121/121. -/
theorem cell5_arrivals :
    iter 121 150886162 = 1 ∧ iter 121 1357975457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150886162 ↔ P 1357975457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 28677140. -/
theorem cell5_meet : iter 23 150886162 = iter 23 1357975457 := by
  decide +kernel
/-- Cell 6 at j = 4093: u = 99 + 4093*128 = 524003, B = 301825810, arrivals 198/95. -/
theorem cell6_arrivals :
    iter 198 301825810 = 1 ∧ iter 95 2716432289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301825810 ↔ P 2716432289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 301825810 ≠ iter k 2716432289 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4093: u = 35 + 4093*256 = 1047843, B = 603557650, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 603557650 = 1 ∧ iter 107 5432018849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603557650 ↔ P 5432018849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 9559253. -/
theorem cell7_meet : iter 25 603557650 = iter 25 5432018849 := by
  decide +kernel
/-- Cell 8 at j = 4093: u = 419 + 4093*512 = 2096035, B = 1207316242, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 1207316242 = 1 ∧ iter 97 10865846177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207316242 ↔ P 10865846177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 145205318. -/
theorem cell8_meet : iter 30 1207316242 = iter 30 10865846177 := by
  decide +kernel
/-- Cell 9 at j = 4093: u = 675 + 4093*1024 = 4191907, B = 2414538514, arrivals 125/239. -/
theorem cell9_arrivals :
    iter 125 2414538514 = 1 ∧ iter 239 21730846625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2414538514 ↔ P 21730846625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 238, value 2. -/
theorem cell9_meet : iter 238 2414538514 = iter 238 21730846625 := by
  decide +kernel
/-- Cell 10 at j = 4093: u = 163 + 4093*2048 = 8382627, B = 4828393234, arrivals 99/202. -/
theorem cell10_arrivals :
    iter 99 4828393234 = 1 ∧ iter 202 43455539105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4828393234 ↔ P 43455539105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4828393234 ≠ iter k 43455539105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4093: u = 1187 + 4093*4096 = 16766115, B = 9657282322, arrivals 184/157. -/
theorem cell11_arrivals :
    iter 184 9657282322 = 1 ∧ iter 157 86915540897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9657282322 ↔ P 86915540897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9657282322 ≠ iter k 86915540897 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4093: u = 7331 + 4093*8192 = 33537187, B = 19317419794, arrivals 250/250. -/
theorem cell12_arrivals :
    iter 250 19317419794 = 1 ∧ iter 250 173856778145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19317419794 ↔ P 173856778145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 134, value 6662. -/
theorem cell12_meet : iter 134 19317419794 = iter 134 173856778145 := by
  decide +kernel
/-- Cell 13 at j = 4093: u = 3235 + 4093*16384 = 67062947, B = 38628257554, arrivals 205/121. -/
theorem cell13_arrivals :
    iter 205 38628257554 = 1 ∧ iter 121 347654317985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38628257554 ↔ P 347654317985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 38628257554 = iter 204 347654317985 := by
  decide +kernel
/-- Cell 14 at j = 4093: u = 11427 + 4093*32768 = 134130851, B = 77259370258, arrivals 160/160. -/
theorem cell14_arrivals :
    iter 160 77259370258 = 1 ∧ iter 160 695334332321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77259370258 ↔ P 695334332321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 83, value 10793. -/
theorem cell14_meet : iter 83 77259370258 = iter 83 695334332321 := by
  decide +kernel
/-- Cell 16 at j = 4093: u = 27811 + 4093*131072 = 536505507, B = 309027172114, arrivals 254/208. -/
theorem cell16_arrivals :
    iter 254 309027172114 = 1 ∧ iter 208 2781244549025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309027172114 ↔ P 2781244549025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 253, value 2. -/
theorem cell16_meet : iter 253 309027172114 = iter 253 2781244549025 := by
  decide +kernel
/-- Cell 17 at j = 4093: u = 224419 + 4093*262144 = 1073179811, B = 618151571218, arrivals 190/163. -/
theorem cell17_arrivals :
    iter 190 618151571218 = 1 ∧ iter 163 5563364140961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618151571218 ↔ P 5563364140961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 618151571218 ≠ iter k 5563364140961 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4093: u = 93347 + 4093*524288 = 2146004131, B = 1236098379538, arrivals 164/172. -/
theorem cell18_arrivals :
    iter 164 1236098379538 = 1 ∧ iter 172 11124885415841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1236098379538 ↔ P 11124885415841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 1236098379538 = iter 171 11124885415841 := by
  decide +kernel
/-- Cell 28 at j = 4093: u = 409824419 + 4093*452984832 = 1854476741795, B = 1068178603274002, arrivals 261/215. -/
theorem cell28_arrivals :
    iter 261 1068178603274002 = 1 ∧ iter 215 9613607429466017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1068178603274002 ↔ P 9613607429466017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 1068178603274002 = iter 260 9613607429466017 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4093: [1, 6, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9430930 ≠ iter k 84878369 ∧
    iter k 301825810 ≠ iter k 2716432289 ∧
    iter k 4828393234 ≠ iter k 43455539105 ∧
    iter k 9657282322 ≠ iter k 86915540897 ∧
    iter k 618151571218 ≠ iter k 5563364140961 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4093
