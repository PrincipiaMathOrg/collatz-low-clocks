set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2872.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2872, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2872 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2872.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2872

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










/-- Cell 0 at j = 2872: u = 0 + 2872*2 = 5744, B = 3308626, arrivals 98/63. -/
theorem cell0_arrivals :
    iter 98 3308626 = 1 ∧ iter 63 29777633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3308626 ↔ P 29777633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3308626 ≠ iter k 29777633 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2872: u = 1 + 2872*4 = 11489, B = 6617746, arrivals 164/164. -/
theorem cell1_arrivals :
    iter 164 6617746 = 1 ∧ iter 164 59559713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6617746 ↔ P 59559713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 496892. -/
theorem cell1_meet : iter 18 6617746 = iter 18 59559713 := by
  decide +kernel
/-- Cell 2 at j = 2872: u = 7 + 2872*8 = 22983, B = 13238290, arrivals 119/127. -/
theorem cell2_arrivals :
    iter 119 13238290 = 1 ∧ iter 127 119144609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13238290 ↔ P 119144609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 13238290 = iter 126 119144609 := by
  decide +kernel
/-- Cell 3 at j = 2872: u = 11 + 2872*16 = 45963, B = 26474770, arrivals 150/150. -/
theorem cell3_arrivals :
    iter 150 26474770 = 1 ∧ iter 150 238272929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26474770 ↔ P 238272929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 24179654. -/
theorem cell3_meet : iter 35 26474770 = iter 35 238272929 := by
  decide +kernel
/-- Cell 4 at j = 2872: u = 19 + 2872*32 = 91923, B = 52947730, arrivals 113/178. -/
theorem cell4_arrivals :
    iter 113 52947730 = 1 ∧ iter 178 476529569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52947730 ↔ P 476529569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 52947730 ≠ iter k 476529569 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2872: u = 3 + 2872*64 = 183811, B = 105875218, arrivals 206/103. -/
theorem cell5_arrivals :
    iter 206 105875218 = 1 ∧ iter 103 952876961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105875218 ↔ P 952876961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 105875218 ≠ iter k 952876961 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2872: u = 99 + 2872*128 = 367715, B = 211803922, arrivals 169/169. -/
theorem cell6_arrivals :
    iter 169 211803922 = 1 ∧ iter 169 1906235297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211803922 ↔ P 1906235297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 142, value 209. -/
theorem cell6_meet : iter 142 211803922 = iter 142 1906235297 := by
  decide +kernel
/-- Cell 7 at j = 2872: u = 35 + 2872*256 = 735267, B = 423513874, arrivals 227/227. -/
theorem cell7_arrivals :
    iter 227 423513874 = 1 ∧ iter 227 3811624865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423513874 ↔ P 3811624865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42399209. -/
theorem cell7_meet : iter 16 423513874 = iter 16 3811624865 := by
  decide +kernel
/-- Cell 8 at j = 2872: u = 419 + 2872*512 = 1470883, B = 847228690, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 847228690 = 1 ∧ iter 106 7625058209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847228690 ↔ P 7625058209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 63613901. -/
theorem cell8_meet : iter 18 847228690 = iter 18 7625058209 := by
  decide +kernel
/-- Cell 9 at j = 2872: u = 675 + 2872*1024 = 2941603, B = 1694363410, arrivals 183/183. -/
theorem cell9_arrivals :
    iter 183 1694363410 = 1 ∧ iter 183 15249270689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1694363410 ↔ P 15249270689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 108, value 8201. -/
theorem cell9_meet : iter 108 1694363410 = iter 108 15249270689 := by
  decide +kernel
/-- Cell 10 at j = 2872: u = 163 + 2872*2048 = 5882019, B = 3388043026, arrivals 108/173. -/
theorem cell10_arrivals :
    iter 108 3388043026 = 1 ∧ iter 173 30492387233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3388043026 ↔ P 30492387233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3388043026 ≠ iter k 30492387233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2872: u = 1187 + 2872*4096 = 11764899, B = 6776581906, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 6776581906 = 1 ∧ iter 109 60989237153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6776581906 ↔ P 60989237153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 75, value 8975. -/
theorem cell11_meet : iter 75 6776581906 = iter 75 60989237153 := by
  decide +kernel
/-- Cell 12 at j = 2872: u = 7331 + 2872*8192 = 23534755, B = 13556018962, arrivals 110/251. -/
theorem cell12_arrivals :
    iter 110 13556018962 = 1 ∧ iter 251 122004170657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13556018962 ↔ P 122004170657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13556018962 ≠ iter k 122004170657 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2872: u = 3235 + 2872*16384 = 47058083, B = 27105455890, arrivals 176/214. -/
theorem cell13_arrivals :
    iter 176 27105455890 = 1 ∧ iter 214 243949103009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27105455890 ↔ P 243949103009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 27105455890 = iter 213 243949103009 := by
  decide +kernel
/-- Cell 14 at j = 2872: u = 11427 + 2872*32768 = 94121123, B = 54213766930, arrivals 112/215. -/
theorem cell14_arrivals :
    iter 112 54213766930 = 1 ∧ iter 215 487923902369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54213766930 ↔ P 487923902369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54213766930 ≠ iter k 487923902369 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2872: u = 27811 + 2872*131072 = 376466595, B = 216844758802, arrivals 190/114. -/
theorem cell16_arrivals :
    iter 190 216844758802 = 1 ∧ iter 114 1951602829217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216844758802 ↔ P 1951602829217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 189, value 2. -/
theorem cell16_meet : iter 189 216844758802 = iter 189 1951602829217 := by
  decide +kernel
/-- Cell 17 at j = 2872: u = 224419 + 2872*262144 = 753101987, B = 433786744594, arrivals 142/180. -/
theorem cell17_arrivals :
    iter 142 433786744594 = 1 ∧ iter 180 3904080701345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433786744594 ↔ P 3904080701345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 433786744594 = iter 179 3904080701345 := by
  decide +kernel
/-- Cell 18 at j = 2872: u = 93347 + 2872*524288 = 1505848483, B = 867368726290, arrivals 97/284. -/
theorem cell18_arrivals :
    iter 97 867368726290 = 1 ∧ iter 284 7806318536609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 867368726290 ↔ P 7806318536609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 867368726290 ≠ iter k 7806318536609 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2872: u = 409824419 + 2872*452984832 = 1301382261923, B = 749596182867730, arrivals 289/186. -/
theorem cell28_arrivals :
    iter 289 749596182867730 = 1 ∧ iter 186 6746365645809569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 749596182867730 ↔ P 6746365645809569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 749596182867730 ≠ iter k 6746365645809569 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2872: [0, 4, 5, 10, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3308626 ≠ iter k 29777633 ∧
    iter k 52947730 ≠ iter k 476529569 ∧
    iter k 105875218 ≠ iter k 952876961 ∧
    iter k 3388043026 ≠ iter k 30492387233 ∧
    iter k 13556018962 ≠ iter k 122004170657 ∧
    iter k 54213766930 ≠ iter k 487923902369 ∧
    iter k 867368726290 ≠ iter k 7806318536609 ∧
    iter k 749596182867730 ≠ iter k 6746365645809569 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2872
