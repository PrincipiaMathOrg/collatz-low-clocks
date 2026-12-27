set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2944.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2944, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2944 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2944.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2944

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










/-- Cell 0 at j = 2944: u = 0 + 2944*2 = 5888, B = 3391570, arrivals 98/109. -/
theorem cell0_arrivals :
    iter 98 3391570 = 1 ∧ iter 109 30524129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3391570 ↔ P 30524129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3391570 ≠ iter k 30524129 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2944: u = 1 + 2944*4 = 11777, B = 6783634, arrivals 118/91. -/
theorem cell1_arrivals :
    iter 118 6783634 = 1 ∧ iter 91 61052705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6783634 ↔ P 61052705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6783634 ≠ iter k 61052705 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2944: u = 7 + 2944*8 = 23559, B = 13570066, arrivals 92/165. -/
theorem cell2_arrivals :
    iter 92 13570066 = 1 ∧ iter 165 122130593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13570066 ↔ P 122130593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13570066 ≠ iter k 122130593 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2944: u = 11 + 2944*16 = 47115, B = 27138322, arrivals 147/147. -/
theorem cell3_arrivals :
    iter 147 27138322 = 1 ∧ iter 147 244244897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27138322 ↔ P 244244897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 7736789. -/
theorem cell3_meet : iter 24 27138322 = iter 24 244244897 := by
  decide +kernel
/-- Cell 4 at j = 2944: u = 19 + 2944*32 = 94227, B = 54274834, arrivals 113/148. -/
theorem cell4_arrivals :
    iter 113 54274834 = 1 ∧ iter 148 488473505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54274834 ↔ P 488473505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54274834 ≠ iter k 488473505 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2944: u = 3 + 2944*64 = 188419, B = 108529426, arrivals 114/95. -/
theorem cell5_arrivals :
    iter 114 108529426 = 1 ∧ iter 95 976764833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108529426 ↔ P 976764833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 108529426 ≠ iter k 976764833 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2944: u = 99 + 2944*128 = 376931, B = 217112338, arrivals 131/150. -/
theorem cell6_arrivals :
    iter 131 217112338 = 1 ∧ iter 150 1954011041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217112338 ↔ P 1954011041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 217112338 ≠ iter k 1954011041 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2944: u = 35 + 2944*256 = 753699, B = 434130706, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 434130706 = 1 ∧ iter 116 3907176353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434130706 ↔ P 3907176353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43462091. -/
theorem cell7_meet : iter 16 434130706 = iter 16 3907176353 := by
  decide +kernel
/-- Cell 8 at j = 2944: u = 419 + 2944*512 = 1507747, B = 868462354, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 868462354 = 1 ∧ iter 106 7816161185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 868462354 ↔ P 7816161185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 65208224. -/
theorem cell8_meet : iter 18 868462354 = iter 18 7816161185 := by
  decide +kernel
/-- Cell 9 at j = 2944: u = 675 + 2944*1024 = 3015331, B = 1736830738, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 1736830738 = 1 ∧ iter 115 15631476641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1736830738 ↔ P 15631476641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 51, value 72614. -/
theorem cell9_meet : iter 51 1736830738 = iter 51 15631476641 := by
  decide +kernel
/-- Cell 10 at j = 2944: u = 163 + 2944*2048 = 6029475, B = 3472977682, arrivals 97/165. -/
theorem cell10_arrivals :
    iter 97 3472977682 = 1 ∧ iter 165 31256799137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3472977682 ↔ P 31256799137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3472977682 = iter 164 31256799137 := by
  decide +kernel
/-- Cell 11 at j = 2944: u = 1187 + 2944*4096 = 12059811, B = 6946451218, arrivals 174/174. -/
theorem cell11_arrivals :
    iter 174 6946451218 = 1 ∧ iter 174 62518060961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6946451218 ↔ P 62518060961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 258149. -/
theorem cell11_meet : iter 48 6946451218 = iter 48 62518060961 := by
  decide +kernel
/-- Cell 12 at j = 2944: u = 7331 + 2944*8192 = 24124579, B = 13895757586, arrivals 175/118. -/
theorem cell12_arrivals :
    iter 175 13895757586 = 1 ∧ iter 118 125061818273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13895757586 ↔ P 125061818273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13895757586 ≠ iter k 125061818273 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2944: u = 3235 + 2944*16384 = 48237731, B = 27784933138, arrivals 103/187. -/
theorem cell13_arrivals :
    iter 103 27784933138 = 1 ∧ iter 187 250064398241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27784933138 ↔ P 250064398241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 27784933138 = iter 186 250064398241 := by
  decide +kernel
/-- Cell 14 at j = 2944: u = 11427 + 2944*32768 = 96480419, B = 55572721426, arrivals 123/215. -/
theorem cell14_arrivals :
    iter 123 55572721426 = 1 ∧ iter 215 500154492833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55572721426 ↔ P 500154492833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 214, value 2. -/
theorem cell14_meet : iter 214 55572721426 = iter 214 500154492833 := by
  decide +kernel
/-- Cell 16 at j = 2944: u = 27811 + 2944*131072 = 385903779, B = 222280576786, arrivals 163/160. -/
theorem cell16_arrivals :
    iter 163 222280576786 = 1 ∧ iter 160 2000525191073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222280576786 ↔ P 2000525191073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 222280576786 ≠ iter k 2000525191073 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2944: u = 224419 + 2944*262144 = 771976355, B = 444658380562, arrivals 126/161. -/
theorem cell17_arrivals :
    iter 126 444658380562 = 1 ∧ iter 161 4001925425057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444658380562 ↔ P 4001925425057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 444658380562 ≠ iter k 4001925425057 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2944: u = 93347 + 2944*524288 = 1543597219, B = 889111998226, arrivals 162/116. -/
theorem cell18_arrivals :
    iter 162 889111998226 = 1 ∧ iter 116 8002007984033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 889111998226 ↔ P 8002007984033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 889111998226 = iter 161 8002007984033 := by
  decide +kernel
/-- Cell 28 at j = 2944: u = 409824419 + 2944*452984832 = 1333997169827, B = 768382369820434, arrivals 354/170. -/
theorem cell28_arrivals :
    iter 354 768382369820434 = 1 ∧ iter 170 6915441328383905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768382369820434 ↔ P 6915441328383905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 353, value 2. -/
theorem cell28_meet : iter 353 768382369820434 = iter 353 6915441328383905 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2944: [0, 1, 2, 4, 5, 6, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3391570 ≠ iter k 30524129 ∧
    iter k 6783634 ≠ iter k 61052705 ∧
    iter k 13570066 ≠ iter k 122130593 ∧
    iter k 54274834 ≠ iter k 488473505 ∧
    iter k 108529426 ≠ iter k 976764833 ∧
    iter k 217112338 ≠ iter k 1954011041 ∧
    iter k 13895757586 ≠ iter k 125061818273 ∧
    iter k 222280576786 ≠ iter k 2000525191073 ∧
    iter k 444658380562 ≠ iter k 4001925425057 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2944
