import Collatz.Community.Ledger.PacketClassIndep

/-!
# anton's packet theorem, conditional only on `SubspaceHyp` (§1 discharged)

Mathematics: **anton**, n-617cf7f99b ("Every bounded dictionary of comparable
packets forces an actual repeat"), §1–§2 set-up: the diagonalization of a
sequence of counterexamples, the limiting weights `w_a = lim len/L`, the class
group `Γ = ℤ^s / K` with `K` the exponent vectors of eventually constant
monomials, the anchor at one late parameter, and an order refining the weight.
§4 is **alfredrossi**'s (n-3f344a0b2d), §3 is lean-174
(`PacketSubspaceChain.lean`), §2 is lean-175 (`PacketClassIndep.lean`).
Formalised by DreamingOfClouds (lean-176).

The Subspace Theorem enters only through the hypothesis `SubspaceHyp`
(Bilu Thm 2.3′ over ℚ, a `Prop`, no axiom).

Main results (namespace `PacketWindow.Setup`):
* `packet_repeat`: for every `s, B` there are `H, L₀` such that for all
  `L ≥ L₀`, a start `X ≤ 2^{BL}` followed by the actual shortcut orbit through
  `H` packets, of lengths in `[L, BL]` drawn from `s` words, has two equal
  boundary iterates among the `H + 1` boundaries. `H, L₀` are ineffective.
* `packet_repeat_used`: the same with the length condition only on the words used.
* The construction (`CounterData`): instead of countably many diagonal
  subsequences we pass to one nonprincipal ultrafilter (`hyperfilter ℕ`). Then
  - the type sequences converge letterwise (`sig`), and the agreement length
    `hgt n → ∞`;
  - `len_a/L → w_a ∈ [1, B]` by compactness (`wl`);
  - `K = {v | ∃ c, eventually E_n(v) = c}` is a subgroup; `Γ = ℤ^s/K` is
    torsion-free (positive rationals have unique roots), hence free, and a
    basis gives the lexicographic order `ρ = (w, coordinates)`;
  - `K` is finitely generated, so all its relations hold at once eventually, and
    `anchor_point` turns `E_n / E_{n₀}` into an honest character of `Γ`;
  - `ratio`: a nonzero class of `Γ` is not eventually constant, so along the
    ultrafilter it eventually avoids every fixed rational. This is
    `RatioOnKernel` (indeed the full ratio property), with no further input;
  - `places`: the classes are `2^α 3^β` with `α/L → w`, `α, β = O(L)`
    (`places_of_u23`); `he`, `hX0`, `hc` are explicit height bounds
    (`ht(offset w) ≤ 2^{5|w|}`).
-/


noncomputable section
open Filter Topology
open scoped BigOperators

namespace PacketWindow
namespace Setup

/-! ### `{2,3}`-units `2^a 3^b` -/

/-- The `{2,3}`-unit `2^a 3^b`. -/
def u23 (a b : ℤ) : ℚ := (2 : ℚ) ^ a * (3 : ℚ) ^ b

theorem u23_pos (a b : ℤ) : 0 < u23 a b := by unfold u23; positivity

theorem u23_ne (a b : ℤ) : u23 a b ≠ 0 := (u23_pos a b).ne'

theorem u23_zero : u23 0 0 = 1 := by simp [u23]

theorem u23_add (a b a' b' : ℤ) : u23 (a + a') (b + b') = u23 a b * u23 a' b' := by
  unfold u23
  rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
  ring

theorem u23_div (a b a' b' : ℤ) : u23 a b / u23 a' b' = u23 (a - a') (b - b') := by
  rw [div_eq_iff (u23_ne _ _), ← u23_add]
  congr 1 <;> ring

theorem u23_cast (a b : ℤ) : ((u23 a b : ℚ) : ℝ) = (2 : ℝ) ^ a * (3 : ℝ) ^ b := by
  simp [u23]

theorem pn_zpow (p : ℕ) [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) (k : ℤ) :
    padicNorm p (x ^ k) = padicNorm p x ^ k := by
  rw [padicNorm.eq_zpow_of_ne_zero (zpow_ne_zero k hx), padicNorm.eq_zpow_of_ne_zero hx,
    padicValRat.zpow, ← zpow_mul]
  congr 1
  ring

theorem pn2 (a b : ℤ) : padicNorm 2 (u23 a b) = (2 : ℚ) ^ (-a) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : padicNorm 2 (3 : ℚ) = 1 := by
    have := padicNorm.padicNorm_of_prime_of_ne (p := 2) (q := 3) (by norm_num)
    exact_mod_cast this
  have h2 : padicNorm 2 (2 : ℚ) = 2⁻¹ := by
    have := padicNorm.padicNorm_p_of_prime (p := 2)
    exact_mod_cast this
  unfold u23
  rw [padicNorm.mul, pn_zpow 2 (by norm_num) a, pn_zpow 2 (by norm_num) b, h2, h3, one_zpow,
    mul_one, inv_zpow']

theorem pn3 (a b : ℤ) : padicNorm 3 (u23 a b) = (3 : ℚ) ^ (-b) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : padicNorm 3 (2 : ℚ) = 1 := by
    have := padicNorm.padicNorm_of_prime_of_ne (p := 3) (q := 2) (by norm_num)
    exact_mod_cast this
  have h3 : padicNorm 3 (3 : ℚ) = 3⁻¹ := by
    have := padicNorm.padicNorm_p_of_prime (p := 3)
    exact_mod_cast this
  unfold u23
  rw [padicNorm.mul, pn_zpow 3 (by norm_num) a, pn_zpow 3 (by norm_num) b, h2, h3, one_zpow,
    one_mul, inv_zpow']

theorem pnq {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (a b : ℤ) :
    padicNorm q (u23 a b) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact q.Prime := ⟨hq⟩
  have e2 : padicNorm q (2 : ℚ) = 1 := by
    have := padicNorm.padicNorm_of_prime_of_ne (p := q) (q := 2) h2
    exact_mod_cast this
  have e3 : padicNorm q (3 : ℚ) = 1 := by
    have := padicNorm.padicNorm_of_prime_of_ne (p := q) (q := 3) h3
    exact_mod_cast this
  unfold u23
  rw [padicNorm.mul, pn_zpow q (by norm_num) a, pn_zpow q (by norm_num) b, e2, e3, one_zpow,
    one_zpow, one_mul]

/-- `x^t ≤ exp((x-1)|t|)` for real `x ≥ 1` and integer `t`. -/
theorem zpow_le_exp {x : ℝ} (hx : 1 ≤ x) (t : ℤ) : x ^ t ≤ Real.exp ((x - 1) * |(t : ℝ)|) := by
  have hx0 : 0 < x := by linarith
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  have hl : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have ht : (t : ℝ) ≤ |(t : ℝ)| := le_abs_self _
  calc Real.log x * t ≤ Real.log x * |(t : ℝ)| := mul_le_mul_of_nonneg_left ht hl0
    _ ≤ (x - 1) * |(t : ℝ)| := mul_le_mul_of_nonneg_right hl (abs_nonneg _)

theorem two_pow_le_exp (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp m := by
  have := zpow_le_exp (x := 2) (by norm_num) (m : ℤ)
  norm_num at this
  exact this

theorem ht_pow (x : ℚ) (m : ℕ) : ht (x ^ m) ≤ ht x ^ m := by
  induction m with
  | zero => simp [ht]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (ht_mul _ _).trans (mul_le_mul_of_nonneg_right ih (by linarith [one_le_ht x]))

theorem ht_zpow (x : ℚ) (k : ℤ) : ht (x ^ k) ≤ ht x ^ k.natAbs := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, Int.natAbs_natCast]; exact ht_pow x m
  · rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact (ht_inv _).trans (ht_pow x m)

theorem ht_u23 (a b : ℤ) : ht (u23 a b) ≤ Real.exp (|(a : ℝ)| + 2 * |(b : ℝ)|) := by
  have h2 : ht (2 : ℚ) = 2 := by norm_num [ht]
  have h3 : ht (3 : ℚ) = 3 := by norm_num [ht]
  have e2 : (2 : ℝ) ^ a.natAbs ≤ Real.exp |(a : ℝ)| := by
    have := zpow_le_exp (x := 2) (by norm_num) (a.natAbs : ℤ)
    rw [zpow_natCast, Int.natCast_natAbs, Int.cast_abs, abs_abs] at this
    norm_num at this
    exact this
  have e3 : (3 : ℝ) ^ b.natAbs ≤ Real.exp (2 * |(b : ℝ)|) := by
    have := zpow_le_exp (x := 3) (by norm_num) (b.natAbs : ℤ)
    rw [zpow_natCast, Int.natCast_natAbs, Int.cast_abs, abs_abs] at this
    norm_num at this
    exact this
  unfold u23
  calc ht ((2 : ℚ) ^ a * 3 ^ b) ≤ ht ((2 : ℚ) ^ a) * ht ((3 : ℚ) ^ b) := ht_mul _ _
    _ ≤ (2 : ℝ) ^ a.natAbs * (3 : ℝ) ^ b.natAbs := by
        apply mul_le_mul
        · simpa [h2] using ht_zpow 2 a
        · simpa [h3] using ht_zpow 3 b
        · linarith [one_le_ht ((3 : ℚ) ^ b)]
        · positivity
    _ ≤ Real.exp |(a : ℝ)| * Real.exp (2 * |(b : ℝ)|) :=
        mul_le_mul e2 e3 (by positivity) (by positivity)
    _ = _ := (Real.exp_add _ _).symm


section places

variable {A G : Type} [AddCommGroup G] [DecidableEq G]

theorem abs_pn3 (a b : ℤ) :
    |((u23 a b : ℚ) : ℝ)| * (((padicNorm 3 (u23 a b) : ℚ)) : ℝ) = (2 : ℝ) ^ a := by
  rw [abs_of_pos (by exact_mod_cast u23_pos a b), pn3, u23_cast]
  push_cast
  rw [zpow_neg]
  field_simp

theorem abs_pn23 (a b : ℤ) :
    |((u23 a b : ℚ) : ℝ)| * (((padicNorm 2 (u23 a b) : ℚ)) : ℝ) *
      (((padicNorm 3 (u23 a b) : ℚ)) : ℝ) = 1 := by
  rw [mul_right_comm, abs_pn3, pn2]
  push_cast
  rw [zpow_neg]
  field_simp

/-- **`Places` for `{2,3}`-unit points.** If every class evaluates to
`2^{α_n(g)} 3^{β_n(g)}` with `α_n(g)/L_n → w(g)` and `α, β = O(L)`, then all five
fields of `Places` hold. -/
theorem places_of_u23 (B : System A G) (e : ℕ → Point G) (L : ℕ → ℝ) (F : Filter ℕ)
    (α β : ℕ → G → ℤ) (hrep : ∀ n g, (e n).val g = u23 (α n g) (β n g))
    (hL : Tendsto L F atTop)
    (hlim : ∀ g, Tendsto (fun n => (α n g : ℝ) / L n) F (𝓝 (B.w g)))
    (hbd : ∀ g, ∃ K : ℝ, ∀ᶠ n in F, |(α n g : ℝ)| ≤ K * L n ∧ |(β n g : ℝ)| ≤ K * L n) :
    Places B e L F where
  lower g δ hδ := by
    filter_upwards [(hlim g).eventually (lt_mem_nhds (show B.w g - δ < B.w g by linarith)),
      hL.eventually_gt_atTop 0] with n hn hLn
    have h1 : (B.w g - δ) * L n ≤ α n g := by
      have := (lt_div_iff₀ hLn).mp hn
      linarith
    unfold Small
    rw [hrep, pn2]
    push_cast
    rw [← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  upper g δ hδ := by
    filter_upwards [(hlim g).eventually (gt_mem_nhds (show B.w g < B.w g + δ by linarith)),
      hL.eventually_gt_atTop 0] with n hn hLn
    have h1 : (α n g : ℝ) ≤ (B.w g + δ) * L n := by
      have := (div_lt_iff₀ hLn).mp hn
      linarith
    rw [hrep, abs_pn3, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  unit n g := by rw [hrep, abs_pn23]
  sint n g q hq h2 h3 := by rw [hrep, pnq hq h2 h3]
  bound g := by
    obtain ⟨K, hK⟩ := hbd g
    refine ⟨3 * K, ?_⟩
    filter_upwards [hK] with n ⟨ha, hb⟩
    have hKL : 0 ≤ K * L n := le_trans (abs_nonneg _) ha
    have hb0 := abs_nonneg (β n g : ℝ)
    have ha0 := abs_nonneg (α n g : ℝ)
    rw [hrep]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_pos (by exact_mod_cast u23_pos _ _), u23_cast]
      have e2 := zpow_le_exp (x := 2) (by norm_num) (α n g)
      have e3 := zpow_le_exp (x := 3) (by norm_num) (β n g)
      calc (2 : ℝ) ^ α n g * 3 ^ β n g
          ≤ Real.exp ((2 - 1) * |((α n g : ℤ) : ℝ)|) * Real.exp ((3 - 1) * |((β n g : ℤ) : ℝ)|) :=
            mul_le_mul e2 e3 (by positivity) (by positivity)
        _ = Real.exp (|(α n g : ℝ)| + 2 * |(β n g : ℝ)|) := by rw [← Real.exp_add]; norm_num
        _ ≤ Real.exp (3 * K * L n) := Real.exp_le_exp.mpr (by nlinarith)
    · rw [pn2]
      push_cast
      have := zpow_le_exp (x := 2) (by norm_num) (-α n g)
      refine this.trans (Real.exp_le_exp.mpr ?_)
      push_cast
      rw [abs_neg]
      nlinarith
    · rw [pn3]
      push_cast
      have := zpow_le_exp (x := 3) (by norm_num) (-β n g)
      refine this.trans (Real.exp_le_exp.mpr ?_)
      push_cast
      rw [abs_neg]
      nlinarith

theorem logBounded_u23 {L : ℕ → ℝ} {F : Filter ℕ} (a b : ℕ → ℤ)
    (hbd : ∃ K : ℝ, ∀ᶠ n in F, |(a n : ℝ)| ≤ K * L n ∧ |(b n : ℝ)| ≤ K * L n) :
    LogBounded L F (fun n => u23 (a n) (b n)) := by
  obtain ⟨K, hK⟩ := hbd
  refine ⟨3 * K, ?_⟩
  filter_upwards [hK] with n ⟨ha, hb⟩
  refine (ht_u23 _ _).trans (Real.exp_le_exp.mpr ?_)
  have := abs_nonneg (a n : ℝ)
  nlinarith

end places

end Setup
end PacketWindow

end


noncomputable section
open Filter Topology
open scoped BigOperators

namespace PacketWindow
namespace Setup

attribute [local instance] Classical.propDecidable

/-! ### Boundary times -/

/-- Boundary times of a packet sequence `σ` with packet words `p`: the sum of the
lengths of the first `i` packets. -/
def ptime {A : Type} (σ : ℕ → A) (p : A → List Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ptime σ p i + (p (σ i)).length

theorem ptime_congr {A : Type} {σ τ : ℕ → A} (p : A → List Bool) {k : ℕ}
    (h : ∀ i < k, σ i = τ i) : ∀ i ≤ k, ptime σ p i = ptime τ p i := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih => simp only [ptime]; rw [ih (by omega), h i (by omega)]

theorem boundaryTime_eq {A G : Type} [AddCommGroup G] (B : System A G) (p : A → List Bool)
    (i : ℕ) : Packet.boundaryTime B p i = ptime B.word p i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Packet.boundaryTime, ptime, ih]

theorem val_zsmul {G : Type} [AddCommGroup G] (e : Point G) (g : G) (m : ℤ) :
    e.val (m • g) = e.val g ^ m := by
  induction m using Int.induction_on with
  | zero => simp [e.one]
  | succ k ih => rw [add_smul, one_smul, e.mul, ih, zpow_add_one₀ (Point.val_ne_zero e g)]
  | pred k ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg, e.mul, ih, Point.val_neg,
      ← zpow_sub_one₀ (Point.val_ne_zero e g), sub_eq_add_neg]

/-- A family of counterexamples to the packet theorem, one for each `n`: scale
`Lz n ≥ n`, start `X n ≤ 2^{Bd·Lz n}`, `s` packet words of lengths in
`[Lz n, Bd·Lz n]`, a type sequence followed by the actual shortcut orbit for `n`
packets, and pairwise distinct boundary integers among the first `n + 1`. -/
structure CounterData (s Bd : ℕ) where
  Lz : ℕ → ℕ
  X : ℕ → ℕ
  p : ℕ → Fin s → List Bool
  σ : ℕ → ℕ → Fin s
  hLz : ∀ n, n ≤ Lz n
  hX : ∀ n, X n ≤ 2 ^ (Bd * Lz n)
  hlen : ∀ n a, Lz n ≤ (p n a).length ∧ (p n a).length ≤ Bd * Lz n
  hfol : ∀ n, ∀ i < n, Packet.Follows (p n (σ n i)) (shortcut^[ptime (σ n) (p n) i] (X n))
  hdist : ∀ n i j, i < j → j ≤ n →
    shortcut^[ptime (σ n) (p n) i] (X n) ≠ shortcut^[ptime (σ n) (p n) j] (X n)

namespace CounterData

/-- The filter: a nonprincipal ultrafilter on `ℕ`. Along an ultrafilter every
bounded real sequence converges, every finite-valued sequence is eventually
constant, and every monomial is either eventually constant or eventually avoids
each fixed value; this is anton's countable diagonalization in one step. -/
abbrev Fh : Filter ℕ := ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)

theorem Fh_le : Fh ≤ atTop := hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le

theorem ev_ge (k : ℕ) : ∀ᶠ n in Fh, k ≤ n := Fh_le (eventually_ge_atTop k)

variable {s Bd : ℕ} (D : CounterData s Bd)

/-! ### The limit type sequence and the number of followed packets -/

theorem exists_sig (i : ℕ) : ∃ a, ∀ᶠ n in Fh, D.σ n i = a :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n => ⟨D.σ n i, rfl⟩)

def sig (i : ℕ) : Fin s := (D.exists_sig i).choose

theorem sig_spec (i : ℕ) : ∀ᶠ n in Fh, D.σ n i = D.sig i := (D.exists_sig i).choose_spec

/-- Number of initial packets on which the `n`-th type sequence agrees with the limit. -/
def hgt (n : ℕ) : ℕ := Nat.findGreatest (fun k => ∀ i < k, D.σ n i = D.sig i) n

theorem hgt_le (n : ℕ) : D.hgt n ≤ n := Nat.findGreatest_le n

theorem hgt_spec (n : ℕ) : ∀ i < D.hgt n, D.σ n i = D.sig i :=
  Nat.findGreatest_spec (m := 0) (P := fun k => ∀ i < k, D.σ n i = D.sig i) (Nat.zero_le n)
    (fun i hi => absurd hi (Nat.not_lt_zero i))

theorem tendsto_hgt : Tendsto D.hgt Fh atTop := by
  rw [tendsto_atTop]
  intro k
  have h : ∀ᶠ n in Fh, ∀ i ∈ Finset.range k, D.σ n i = D.sig i :=
    (eventually_all_finset _).mpr fun i _ => D.sig_spec i
  filter_upwards [h, ev_ge k] with n hn hkn
  exact Nat.le_findGreatest (P := fun k => ∀ i < k, D.σ n i = D.sig i) hkn
    (fun i hi => hn i (Finset.mem_range.mpr hi))

/-! ### Scale and limiting weights -/

def Lr (n : ℕ) : ℝ := D.Lz n

theorem tendsto_Lr : Tendsto D.Lr Fh atTop :=
  tendsto_atTop_mono (fun n => Nat.cast_le.mpr (D.hLz n))
    (tendsto_natCast_atTop_atTop.mono_left Fh_le)

theorem ev_Lr : ∀ᶠ n in Fh, 1 ≤ D.Lr n := by
  filter_upwards [ev_ge 1] with n hn
  have := D.hLz n
  unfold Lr
  exact_mod_cast (by omega : 1 ≤ D.Lz n)

def len (n : ℕ) (a : Fin s) : ℕ := (D.p n a).length
def cnt (n : ℕ) (a : Fin s) : ℕ := (D.p n a).count true

theorem exists_wl (a : Fin s) : ∃ x ∈ Set.Icc (1 : ℝ) Bd,
    Tendsto (fun n => (D.len n a : ℝ) / D.Lr n) Fh (𝓝 x) := by
  obtain ⟨x, hx, hle⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := Bd)).ultrafilter_le_nhds
    (Ultrafilter.map (fun n => (D.len n a : ℝ) / D.Lr n) (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      filter_upwards [D.ev_Lr] with n hL
      have hL0 : (0 : ℝ) < D.Lr n := by linarith
      obtain ⟨h1, h2⟩ := D.hlen n a
      have h1' : (D.Lz n : ℝ) ≤ (D.len n a : ℝ) := by exact_mod_cast h1
      have h2' : (D.len n a : ℝ) ≤ (Bd : ℝ) * D.Lz n := by exact_mod_cast h2
      constructor
      · rw [le_div_iff₀ hL0]; unfold Lr; linarith
      · rw [div_le_iff₀ hL0]; unfold Lr; linarith)
  refine ⟨x, hx, ?_⟩
  rw [Ultrafilter.coe_map] at hle
  exact hle

def wl (a : Fin s) : ℝ := (D.exists_wl a).choose

theorem wl_mem (a : Fin s) : D.wl a ∈ Set.Icc (1 : ℝ) Bd := (D.exists_wl a).choose_spec.1

theorem wl_tendsto (a : Fin s) :
    Tendsto (fun n => (D.len n a : ℝ) / D.Lr n) Fh (𝓝 (D.wl a)) :=
  (D.exists_wl a).choose_spec.2

/-! ### The points on `ℤ^s` -/

def A2 (n : ℕ) (v : Fin s → ℤ) : ℤ := ∑ a, v a * (D.len n a : ℤ)
def A3 (n : ℕ) (v : Fin s → ℤ) : ℤ := ∑ a, v a * (D.cnt n a : ℤ)

theorem A2_add (n : ℕ) (x y : Fin s → ℤ) : D.A2 n (x + y) = D.A2 n x + D.A2 n y := by
  simp [A2, add_mul, Finset.sum_add_distrib]

theorem A3_add (n : ℕ) (x y : Fin s → ℤ) : D.A3 n (x + y) = D.A3 n x + D.A3 n y := by
  simp [A3, add_mul, Finset.sum_add_distrib]

/-- The raw point: `v ↦ ∏_a (2^{len}/3^{odd count})^{v_a} = 2^{A2} 3^{-A3}`. -/
def E (n : ℕ) : Point (Fin s → ℤ) where
  val v := u23 (D.A2 n v) (-D.A3 n v)
  one := by simp [A2, A3, u23_zero]
  mul x y := by rw [D.A2_add, D.A3_add, neg_add, u23_add]

theorem E_val (n : ℕ) (v : Fin s → ℤ) : (D.E n).val v = u23 (D.A2 n v) (-D.A3 n v) := rfl

theorem E_pos (n : ℕ) (v : Fin s → ℤ) : 0 < (D.E n).val v := u23_pos _ _

theorem slope_eq_E (n : ℕ) (a : Fin s) :
    Packet.slope (D.p n a) = (D.E n).val (Pi.single a 1) := by
  rw [Packet.slope_eq, E_val]
  simp [A2, A3, u23, len, cnt, Pi.single_apply, zpow_neg, div_eq_mul_inv]

/-! ### The kernel of eventually constant monomials and the class group -/

/-- Exponent vectors whose monomial is eventually constant along the ultrafilter. -/
def K : AddSubgroup (Fin s → ℤ) where
  carrier := {v | ∃ c : ℚ, ∀ᶠ n in Fh, (D.E n).val v = c}
  zero_mem' := ⟨1, Eventually.of_forall fun n => (D.E n).one⟩
  add_mem' := by
    rintro x y ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, (hc.and hd).mono fun n h => by rw [(D.E n).mul, h.1, h.2]⟩
  neg_mem' := by
    rintro x ⟨c, hc⟩
    exact ⟨c⁻¹, hc.mono fun n h => by rw [Point.val_neg, h]⟩

theorem mem_K (v : Fin s → ℤ) : v ∈ D.K ↔ ∃ c : ℚ, ∀ᶠ n in Fh, (D.E n).val v = c := Iff.rfl

/-- The class group `Γ = ℤ^s / K`. -/
abbrev Gam : Type := (Fin s → ℤ) ⧸ D.K

theorem torsionFree : Module.IsTorsionFree ℤ D.Gam := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun m γ h => ?_
  by_cases hm : m = 0
  · exact Or.inl hm
  right
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective γ
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff] at h
  rw [QuotientAddGroup.eq_zero_iff]
  obtain ⟨c, hc⟩ := h
  obtain ⟨n₁, hn₁⟩ := hc.exists
  refine ⟨(D.E n₁).val v, hc.mono fun n hn => ?_⟩
  rw [val_zsmul] at hn hn₁
  exact (zpow_left_inj₀ (D.E_pos n v).le (D.E_pos n₁ v).le hm).mp (hn.trans hn₁.symm)

instance finiteGam : Module.Finite ℤ D.Gam :=
  Module.Finite.of_surjective (QuotientAddGroup.mk' D.K).toIntLinearMap
    (QuotientAddGroup.mk'_surjective D.K)

instance freeGam : Module.Free ℤ D.Gam := by
  haveI := D.torsionFree
  exact Module.free_of_finite_type_torsion_free'

/-! ### An anchor: all kernel relations hold simultaneously, eventually -/

theorem exists_anchor : ∃ n₀, ∀ᶠ n in Fh, ∀ v ∈ D.K, (D.E n).val v = (D.E n₀).val v := by
  obtain ⟨T, hTf, hTs⟩ :=
    Submodule.fg_def.mp (IsNoetherian.noetherian (AddSubgroup.toIntSubmodule D.K))
  have hT : ∀ t ∈ T, ∃ c : ℚ, ∀ᶠ n in Fh, (D.E n).val t = c := by
    intro t ht
    have : t ∈ AddSubgroup.toIntSubmodule D.K := hTs ▸ Submodule.subset_span ht
    exact (D.mem_K t).mp this
  choose! c hc using hT
  have hall : ∀ᶠ n in Fh, ∀ t ∈ T, (D.E n).val t = c t := (eventually_all_finite hTf).mpr hc
  obtain ⟨n₀, hn₀⟩ := hall.exists
  refine ⟨n₀, hall.mono fun n hn => ?_⟩
  let Ag : AddSubgroup (Fin s → ℤ) :=
    { carrier := {v | (D.E n).val v = (D.E n₀).val v}
      zero_mem' := by
        show (D.E n).val 0 = (D.E n₀).val 0
        rw [(D.E n).one, (D.E n₀).one]
      add_mem' := by
        intro x y hx hy
        show (D.E n).val (x + y) = (D.E n₀).val (x + y)
        rw [(D.E n).mul, (D.E n₀).mul, show (D.E n).val x = (D.E n₀).val x from hx,
          show (D.E n).val y = (D.E n₀).val y from hy]
      neg_mem' := by
        intro x hx
        show (D.E n).val (-x) = (D.E n₀).val (-x)
        rw [Point.val_neg, Point.val_neg, show (D.E n).val x = (D.E n₀).val x from hx] }
  have hle : AddSubgroup.toIntSubmodule D.K ≤ AddSubgroup.toIntSubmodule Ag := by
    rw [← hTs, Submodule.span_le]
    intro t ht
    show (D.E n).val t = (D.E n₀).val t
    rw [hn t ht, hn₀ t ht]
  intro v hv
  exact (AddSubgroup.toIntSubmodule.le_iff_le.mp hle) hv

def n₀ : ℕ := D.exists_anchor.choose

def Good (n : ℕ) : Prop := ∀ v ∈ D.K, (D.E n).val v = (D.E D.n₀).val v

theorem ev_good : ∀ᶠ n in Fh, D.Good n := D.exists_anchor.choose_spec

/-- The trivial point. -/
def triv (G : Type) [AddCommGroup G] : Point G := ⟨fun _ => 1, rfl, fun _ _ => (mul_one 1).symm⟩

/-- The points on the class group: `E_n / E_{n₀}` on good parameters. -/
def ept (n : ℕ) : Point D.Gam :=
  if h : D.Good n then
    (anchor_point (QuotientAddGroup.mk' D.K) (QuotientAddGroup.mk'_surjective D.K) (D.E D.n₀)
      (D.E n) (fun v hv => h v ((QuotientAddGroup.eq_zero_iff v).mp hv))).choose
  else triv _

theorem ept_spec {n : ℕ} (h : D.Good n) (v : Fin s → ℤ) :
    (D.E n).val v = (D.E D.n₀).val v * (D.ept n).val (v : D.Gam) := by
  have := (anchor_point (QuotientAddGroup.mk' D.K) (QuotientAddGroup.mk'_surjective D.K)
    (D.E D.n₀) (D.E n) (fun v hv => h v ((QuotientAddGroup.eq_zero_iff v).mp hv))).choose_spec v
  simp only [ept, dif_pos h]
  exact this

theorem ept_bad {n : ℕ} (h : ¬ D.Good n) (g : D.Gam) : (D.ept n).val g = 1 := by
  simp only [ept, dif_neg h]
  rfl

def out (g : D.Gam) : Fin s → ℤ := (QuotientAddGroup.mk_surjective g).choose

theorem out_spec (g : D.Gam) : ((D.out g : Fin s → ℤ) : D.Gam) = g :=
  (QuotientAddGroup.mk_surjective g).choose_spec

def α (n : ℕ) (g : D.Gam) : ℤ := if D.Good n then D.A2 n (D.out g) - D.A2 D.n₀ (D.out g) else 0

def β (n : ℕ) (g : D.Gam) : ℤ :=
  if D.Good n then -D.A3 n (D.out g) - -D.A3 D.n₀ (D.out g) else 0

theorem hrep (n : ℕ) (g : D.Gam) : (D.ept n).val g = u23 (D.α n g) (D.β n g) := by
  by_cases h : D.Good n
  · simp only [α, β, if_pos h]
    rw [← u23_div, eq_div_iff (u23_ne _ _)]
    have := D.ept_spec h (D.out g)
    rw [D.out_spec, E_val, E_val] at this
    rw [this, mul_comm]
  · simp only [α, β, if_neg h, u23_zero]
    exact D.ept_bad h g

/-! ### The weight on the class group -/

def wV : (Fin s → ℤ) →+ ℝ where
  toFun v := ∑ a, (v a : ℝ) * D.wl a
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

theorem tendsto_A2 (v : Fin s → ℤ) :
    Tendsto (fun n => (D.A2 n v : ℝ) / D.Lr n) Fh (𝓝 (D.wV v)) := by
  have h : ∀ n, (D.A2 n v : ℝ) / D.Lr n = ∑ a, (v a : ℝ) * ((D.len n a : ℝ) / D.Lr n) := by
    intro n
    simp [A2, Finset.sum_div, mul_div_assoc]
  simp_rw [h]
  exact tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul (D.wl_tendsto a)

theorem K_le_ker : D.K ≤ D.wV.ker := by
  intro v hv
  obtain ⟨c, hc⟩ := (D.mem_K v).mp hv
  rw [AddMonoidHom.mem_ker]
  obtain ⟨n₁, hn₁⟩ := hc.exists
  have hconst : ∀ᶠ n in Fh, D.A2 n v = D.A2 n₁ v := hc.mono fun n hn => by
    have h2 := congrArg (padicNorm 2) (hn.trans hn₁.symm)
    rw [E_val, E_val, pn2, pn2] at h2
    have := zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num) h2
    omega
  have h0 : Tendsto (fun n => (D.A2 n v : ℝ) / D.Lr n) Fh (𝓝 0) := by
    have : Tendsto (fun n => ((D.A2 n₁ v : ℤ) : ℝ) / D.Lr n) Fh (𝓝 0) :=
      tendsto_const_nhds.div_atTop D.tendsto_Lr
    exact this.congr' (hconst.mono fun n hn => by simp only [hn])
  exact tendsto_nhds_unique (D.tendsto_A2 v) h0

def wt : D.Gam →+ ℝ := QuotientAddGroup.lift D.K D.wV D.K_le_ker

theorem wt_mk (v : Fin s → ℤ) : D.wt (v : D.Gam) = D.wV v := QuotientAddGroup.lift_mk _ _ _

/-! ### The system -/

def sys : System (Fin s) D.Gam where
  word := D.sig
  z a := ((Pi.single a 1 : Fin s → ℤ) : D.Gam)
  u a := (D.E D.n₀).val (Pi.single a 1)
  nz _ := Point.val_ne_zero _ _
  w := D.wt
  growth a := by
    rw [wt_mk]
    have := (D.wl_mem a).1
    simpa [wV, Pi.single_apply] using this

/-! ### `Places`, heights and the ratio property -/

theorem hlim (g : D.Gam) :
    Tendsto (fun n => (D.α n g : ℝ) / D.Lr n) Fh (𝓝 (D.sys.w g)) := by
  have h1 := (D.tendsto_A2 (D.out g)).sub
    ((tendsto_const_nhds (x := ((D.A2 D.n₀ (D.out g) : ℤ) : ℝ))).div_atTop D.tendsto_Lr)
  rw [sub_zero] at h1
  have hw : D.sys.w g = D.wV (D.out g) := by
    change D.wt g = _
    conv_lhs => rw [← D.out_spec g]
    exact D.wt_mk _
  rw [hw]
  refine h1.congr' (D.ev_good.mono fun n h => ?_)
  simp only [α, if_pos h]
  push_cast
  ring

theorem A2_bound (n : ℕ) (v : Fin s → ℤ) :
    |(D.A2 n v : ℝ)| ≤ (∑ a, |(v a : ℝ)|) * (Bd * D.Lr n) := by
  unfold A2
  push_cast
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have := (D.hlen n a).2
  unfold Lr len
  exact_mod_cast this

theorem A3_bound (n : ℕ) (v : Fin s → ℤ) :
    |(D.A3 n v : ℝ)| ≤ (∑ a, |(v a : ℝ)|) * (Bd * D.Lr n) := by
  unfold A3
  push_cast
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have := (D.hlen n a).2
  have h2 : (D.p n a).count true ≤ (D.p n a).length := List.count_le_length
  unfold Lr cnt
  exact_mod_cast h2.trans this

theorem hbd (g : D.Gam) : ∃ K : ℝ, ∀ᶠ n in Fh,
    |(D.α n g : ℝ)| ≤ K * D.Lr n ∧ |(D.β n g : ℝ)| ≤ K * D.Lr n := by
  set v := D.out g
  set S1 := ∑ a, |(v a : ℝ)|
  set c2 := |(D.A2 D.n₀ v : ℝ)|
  set c3 := |(D.A3 D.n₀ v : ℝ)|
  refine ⟨S1 * Bd + c2 + c3, ?_⟩
  filter_upwards [D.ev_good, D.ev_Lr] with n h hL
  have hc2 : c2 ≤ c2 * D.Lr n := le_mul_of_one_le_right (abs_nonneg _) hL
  have hc3 : c3 ≤ c3 * D.Lr n := le_mul_of_one_le_right (abs_nonneg _) hL
  have hc2' : 0 ≤ c2 * D.Lr n := by have := abs_nonneg (D.A2 D.n₀ v : ℝ); nlinarith
  have hc3' : 0 ≤ c3 * D.Lr n := by have := abs_nonneg (D.A3 D.n₀ v : ℝ); nlinarith
  have b2 := D.A2_bound n v
  have b3 := D.A3_bound n v
  constructor
  · simp only [α, if_pos h]
    push_cast
    have := abs_sub (D.A2 n v : ℝ) (D.A2 D.n₀ v : ℝ)
    nlinarith
  · simp only [β, if_pos h]
    push_cast
    have := abs_sub (-(D.A3 n v : ℝ)) (-(D.A3 D.n₀ v : ℝ))
    rw [abs_neg, abs_neg] at this
    nlinarith

theorem places : Places D.sys D.ept D.Lr Fh :=
  places_of_u23 D.sys D.ept D.Lr Fh D.α D.β D.hrep D.tendsto_Lr D.hlim D.hbd

theorem he (g : D.Gam) : LogBounded D.Lr Fh (fun n => (D.ept n).val g) := by
  have : (fun n => (D.ept n).val g) = fun n => u23 (D.α n g) (D.β n g) :=
    funext fun n => D.hrep n g
  rw [this]
  exact logBounded_u23 _ _ (D.hbd g)

/-- **`RatioOnKernel` (indeed the full ratio property) holds by construction**: a
nonzero class is not eventually constant, so along the ultrafilter it
eventually avoids each fixed rational. -/
theorem ratio : RatioOnKernel D.sys D.ept Fh := by
  intro g hg _ c
  by_contra hne
  have h : ∀ᶠ n in Fh, (D.ept n).val g = c :=
    (Ultrafilter.eventually_not.mpr hne).mono fun n hn => not_not.mp hn
  apply hg
  rw [← D.out_spec g, QuotientAddGroup.eq_zero_iff]
  refine ⟨(D.E D.n₀).val (D.out g) * c, ?_⟩
  filter_upwards [h, D.ev_good] with n hn hgood
  rw [D.ept_spec hgood, D.out_spec, hn]

/-! ### A translation-invariant order refining the weight -/

abbrev rk : ℕ := Fintype.card (Module.Free.ChooseBasisIndex ℤ D.Gam)

/-- Coordinates in a `ℤ`-basis of the (free) class group. -/
def coords : D.Gam →+ (Fin D.rk → ℤ) where
  toFun γ i := (Module.Free.chooseBasis ℤ D.Gam).repr γ
    ((Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ D.Gam)).symm i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem coords_inj : Function.Injective D.coords := by
  intro x y h
  apply (Module.Free.chooseBasis ℤ D.Gam).repr.injective
  ext j
  have := congrFun h (Fintype.equivFin _ j)
  simpa [coords] using this

/-- Weight first, then the lexicographic order of the basis coordinates. -/
def ρ : D.Gam →+ (ℝ ×ₗ Lex (Fin D.rk → ℤ)) where
  toFun γ := toLex (D.wt γ, toLex (D.coords γ))
  map_zero' := by simp only [map_zero]; rfl
  map_add' x y := by simp only [map_add]; rfl

theorem ρ_inj : Function.Injective D.ρ := by
  intro x y h
  apply D.coords_inj
  have := congrArg (fun z => ofLex (ofLex z).2) h
  simpa [ρ] using this

theorem compat : ∀ g h, D.sys.w g < D.sys.w h → D.ρ g < D.ρ h := by
  intro g h hlt
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)

/-! ### Remaining inputs: start, offsets, positivity, slopes, parities -/

theorem ht_offset (w : List Bool) : ht (Packet.offset w) ≤ (2 : ℝ) ^ (5 * w.length) := by
  induction w with
  | nil => simp [Packet.offset, ht]
  | cons b w ih =>
    have h0 := one_le_ht (Packet.offset w)
    rw [List.length_cons, show 5 * (w.length + 1) = 5 * w.length + 5 by ring, pow_add]
    have h32 : (2 : ℝ) ^ 5 = 32 := by norm_num
    cases b with
    | true =>
      have e : Packet.offset (true :: w) = 2 / 3 * Packet.offset w + -1 / 3 := by
        simp [Packet.offset]
      rw [e]
      have h1 : ht ((2 : ℚ) / 3) = 3 := by norm_num [ht]
      have h2 : ht ((-1 : ℚ) / 3) = 3 := by norm_num [ht]
      have step : ht (2 / 3 * Packet.offset w + -1 / 3) ≤
          2 * ((ht (2 / 3) * ht (Packet.offset w)) * ht (-1 / 3)) :=
        (ht_add _ _).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (ht_mul _ _) (le_trans zero_le_one (one_le_ht _)))
          (by norm_num))
      rw [h1, h2, h32] at *
      linarith
    | false =>
      have e : Packet.offset (false :: w) = 2 * Packet.offset w := by
        simp [Packet.offset]
      rw [e]
      have h1 : ht (2 : ℚ) = 2 := by norm_num [ht]
      have step := ht_mul (2 : ℚ) (Packet.offset w)
      rw [h1] at step
      rw [h32]
      linarith

theorem hc (b : Fin s) : LogBounded D.Lr Fh (fun n => Packet.offset (D.p n b)) := by
  refine ⟨5 * Bd, Eventually.of_forall fun n => ?_⟩
  refine (ht_offset _).trans ((two_pow_le_exp _).trans (Real.exp_le_exp.mpr ?_))
  have := (D.hlen n b).2
  have h' : ((5 * (D.p n b).length : ℕ) : ℝ) ≤ 5 * (Bd * D.Lz n : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_left 5 this
  unfold Lr
  push_cast at h' ⊢
  linarith

theorem hX0 : LogBounded D.Lr Fh (fun n => (D.X n : ℚ)) := by
  refine ⟨Bd, Eventually.of_forall fun n => ?_⟩
  have h1 : ht ((D.X n : ℕ) : ℚ) = max (D.X n : ℝ) 1 := by simp [ht]
  rw [h1]
  have h2 : (2 : ℝ) ^ (Bd * D.Lz n) ≤ Real.exp (Bd * D.Lr n) := by
    have := two_pow_le_exp (Bd * D.Lz n)
    unfold Lr
    push_cast at this
    exact this
  refine max_le ?_ (Real.one_le_exp (by unfold Lr; positivity))
  refine le_trans ?_ h2
  exact_mod_cast D.hX n

theorem hl : ∀ᶠ n in Fh, ∀ b, 0 < (D.p n b).length := by
  filter_upwards [ev_ge 1] with n hn b
  have := (D.hlen n b).1
  have := D.hLz n
  omega

theorem hz : ∀ᶠ n in Fh, ∀ b, Packet.slope (D.p n b) = D.sys.u b * (D.ept n).val (D.sys.z b) := by
  filter_upwards [D.ev_good] with n h b
  rw [D.slope_eq_E, D.ept_spec h]
  rfl

theorem hw : ∀ᶠ n in Fh, ∀ i < D.hgt n,
    Packet.Follows (D.p n (D.sys.word i)) (shortcut^[Packet.boundaryTime D.sys (D.p n) i] (D.X n)) := by
  refine Eventually.of_forall fun n i hi => ?_
  rw [boundaryTime_eq]
  change Packet.Follows (D.p n (D.sig i)) (shortcut^[ptime D.sig (D.p n) i] (D.X n))
  rw [← ptime_congr (D.p n) (D.hgt_spec n) i hi.le, ← D.hgt_spec n i hi]
  exact D.hfol n i (lt_of_lt_of_le hi (D.hgt_le n))

/-- A family of counterexamples is impossible, under `SubspaceHyp`. -/
theorem false_of (D : CounterData s Bd) (hsub : SubspaceHyp) : False := by
  obtain ⟨i, j, hij, hfr⟩ := Packet.repeat_of_subspace_ratio D.sys hsub (e := D.ept) (L := D.Lr)
    (F₀ := Fh) D.places D.tendsto_Lr D.ratio D.ρ D.ρ_inj D.compat D.he D.p D.X D.hgt
    D.tendsto_hgt D.hl D.hz D.hw D.hX0 D.hc
  obtain ⟨n, hjn, -, heq, -⟩ := hfr.exists
  apply D.hdist n i j hij (hjn.trans (D.hgt_le n))
  rw [boundaryTime_eq, boundaryTime_eq] at heq
  change shortcut^[ptime D.sig (D.p n) i] (D.X n) = shortcut^[ptime D.sig (D.p n) j] (D.X n) at heq
  have hc := ptime_congr (D.p n) (D.hgt_spec n)
  rw [hc i (hij.le.trans hjn), hc j hjn]
  exact heq

end CounterData

/-- **anton's packet theorem (n-617cf7f99b), conditional only on `SubspaceHyp`.**
For every `s` and `B` there are `H` and `L₀` such that for every `L ≥ L₀`: if a
start `X ≤ 2^{BL}` is followed by the actual shortcut orbit through `H`
consecutive packets, each one of at most `s` words `p a` of length in `[L, BL]`,
then two of the `H + 1` boundary integers are equal. `H` and `L₀` are not
effective. -/
theorem packet_repeat (hsub : SubspaceHyp) (s B : ℕ) :
    ∃ H L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ X : ℕ, X ≤ 2 ^ (B * L) →
      ∀ (p : Fin s → List Bool) (σ : ℕ → Fin s),
        (∀ a, L ≤ (p a).length ∧ (p a).length ≤ B * L) →
        (∀ i < H, Packet.Follows (p (σ i)) (shortcut^[ptime σ p i] X)) →
        ∃ i j, i < j ∧ j ≤ H ∧ shortcut^[ptime σ p i] X = shortcut^[ptime σ p j] X := by
  by_contra hcon
  push Not at hcon
  choose Lz hLz X hX p σ hlen hfol hdist using fun n => hcon n n
  exact CounterData.false_of ⟨Lz, X, p, σ, hLz, hX, hlen, hfol, hdist⟩ hsub


/-- **The packet theorem with the dictionary of at most `s` words counted only
on the packets actually used**: as `packet_repeat`, with the length condition
required only for the `H` packets that occur. Unused words are replaced by a used
one (anton: "duplicating an existing type as needed"). -/
theorem packet_repeat_used (hsub : SubspaceHyp) (s B : ℕ) :
    ∃ H L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ X : ℕ, X ≤ 2 ^ (B * L) →
      ∀ (p : Fin s → List Bool) (σ : ℕ → Fin s),
        (∀ i < H, L ≤ (p (σ i)).length ∧ (p (σ i)).length ≤ B * L) →
        (∀ i < H, Packet.Follows (p (σ i)) (shortcut^[ptime σ p i] X)) →
        ∃ i j, i < j ∧ j ≤ H ∧ shortcut^[ptime σ p i] X = shortcut^[ptime σ p j] X := by
  obtain ⟨H, L₀, hH⟩ := packet_repeat hsub s B
  refine ⟨H + 1, L₀, fun L hL X hX p σ hlen hfol => ?_⟩
  let p' : Fin s → List Bool := fun a => if ∃ i < H + 1, σ i = a then p a else p (σ 0)
  have hp' : ∀ i < H + 1, p' (σ i) = p (σ i) := fun i hi => if_pos ⟨i, hi, rfl⟩
  have ht : ∀ i ≤ H + 1, ptime σ p' i = ptime σ p i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => simp only [ptime]; rw [ih (by omega), hp' i (by omega)]
  have hlen' : ∀ a, L ≤ (p' a).length ∧ (p' a).length ≤ B * L := by
    intro a
    by_cases h : ∃ i < H + 1, σ i = a
    · obtain ⟨i, hi, rfl⟩ := h
      rw [hp' i hi]
      exact hlen i hi
    · simp only [p', if_neg h]
      exact hlen 0 (Nat.succ_pos _)
  obtain ⟨i, j, hij, hjH, heq⟩ := hH L hL X hX p' σ hlen'
    (fun i hi => by rw [hp' i (by omega), ht i (by omega)]; exact hfol i (by omega))
  refine ⟨i, j, hij, by omega, ?_⟩
  rwa [ht i (by omega), ht j (by omega)] at heq

end Setup
end PacketWindow

end
