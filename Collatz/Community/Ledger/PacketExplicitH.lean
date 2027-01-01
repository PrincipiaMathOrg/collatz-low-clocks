import Collatz.Community.Ledger.PacketExplicitElim

/-!
# anton's packet theorem with an explicit `H`, conditional only on `SubspaceHyp`

Mathematics: **anton**, n-617cf7f99b ("Every bounded dictionary of comparable
packets forces an actual repeat"); anton's proof gives no effective `H`. The
explicit-`H` form is effective-packet.md as corrected by critic-430/431 (only
`L₀` is ineffective). Truncated window identity after **alfredrossi**
n-8868eb07eb §1. The §1 set-up is lean-176's (PacketDiagonal.lean), redone
here for a counterexample family with a FIXED number `H` of packets
(`CounterDataH`). Formalised by DreamingOfClouds (lean-178).

Main results (namespace `PacketWindow.Setup`):
* `Hstar s B`: the explicit number of packets, `System.need s B 2 (s+1) 0 (5B)`.
  Initial log-height slope `5B` comes from `X ≤ 2^{BL}` and
  `ht(offset w) ≤ 2^{5|w|}`; the value-height slope is `κ = 2` (`hval`:
  `ht(Q(z_n)) ≤ exp((2M+1)L)` for a fixed polynomial of weights `≤ M`, via a
  common denominator `den · 3^T` and `log 6 ≤ 2`).
* `packet_repeat_explicit`: for all `s B` there is `L₀` (ineffective) such that
  for every `L ≥ L₀` the conclusion of `packet_repeat_used` holds with
  `H = Hstar s B`. The only hypothesis is `SubspaceHyp`.
* `packet_repeat_explicit_all`: the version with all `s` word lengths in `[L, BL]`.
-/

noncomputable section
open Filter Topology
open scoped BigOperators

namespace PacketWindow
namespace Setup

attribute [local instance] Classical.propDecidable

/-! ### Heights of sums `∑ r 2^A 3^{-C}` with a common denominator -/

theorem ht_le_of_mul_eq {q : ℚ} {N : ℤ} {Mm : ℕ} (hM : 0 < Mm) (h : q * Mm = N) :
    ht q ≤ max |(N : ℝ)| (Mm : ℝ) := by
  have hq : q = Rat.divInt N Mm := by
    rw [Rat.divInt_eq_div, eq_div_iff (by positivity)]; exact_mod_cast h
  have hMz : (Mm : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hden : (q.den : ℤ) ∣ Mm := by rw [hq]; exact Rat.den_dvd N Mm
  have hden' : (q.den : ℝ) ≤ Mm := by
    have := Int.le_of_dvd (by exact_mod_cast hM) hden
    exact_mod_cast this
  unfold ht
  refine max_le ?_ (hden'.trans (le_max_right _ _))
  by_cases hN : N = 0
  · have : q = 0 := by rw [hq, hN]; simp
    simp [this]
  · have hnum : q.num ∣ N := by rw [hq]; exact Rat.num_dvd N hMz
    have h1 : q.num.natAbs ≤ N.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hN) (Int.natAbs_dvd_natAbs.mpr hnum)
    refine le_max_of_le_left ?_
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast h1

/-- `∑ r · 2^A / 3^C` over a list of triples. -/
def lsum (l : List (ℚ × ℕ × ℕ)) : ℚ := (l.map fun t => t.1 * 2 ^ t.2.1 / 3 ^ t.2.2).sum

theorem lsum_int (l : List (ℚ × ℕ × ℕ)) (Dd T : ℕ) (hden : ∀ t ∈ l, t.1.den ∣ Dd)
    (hC : ∀ t ∈ l, t.2.2 ≤ T) : ∃ N : ℤ, lsum l * Dd * 3 ^ T = N := by
  induction l with
  | nil => exact ⟨0, by simp [lsum]⟩
  | cons t l ih =>
    obtain ⟨N, hN⟩ := ih (fun t ht => hden t (by simp [ht])) (fun t ht => hC t (by simp [ht]))
    obtain ⟨k, hk⟩ := hden t (by simp)
    have hCt := hC t (by simp)
    refine ⟨t.1.num * k * 2 ^ t.2.1 * 3 ^ (T - t.2.2) + N, ?_⟩
    have hsplit : (3 : ℚ) ^ T = 3 ^ t.2.2 * 3 ^ (T - t.2.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hCt]
    have hr : t.1 * (Dd : ℚ) = t.1.num * k := by
      rw [hk]; push_cast
      rw [← mul_assoc, Rat.mul_den_eq_num]
    simp only [lsum, List.map_cons, List.sum_cons] at hN ⊢
    push_cast
    rw [← hN]
    have h3 : (3 : ℚ) ^ t.2.2 ≠ 0 := by positivity
    rw [hsplit]
    field_simp
    linear_combination (2 : ℚ) ^ t.2.1 * hr

theorem lsum_abs (l : List (ℚ × ℕ × ℕ)) (T : ℕ) (hA : ∀ t ∈ l, t.2.1 ≤ T) :
    |lsum l| ≤ (l.map fun t => |t.1|).sum * 2 ^ T := by
  induction l with
  | nil => simp [lsum]
  | cons t l ih =>
    have ih' := ih (fun t ht => hA t (by simp [ht]))
    simp only [lsum, List.map_cons, List.sum_cons] at ih' ⊢
    have h2 : (2 : ℚ) ^ t.2.1 ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) (hA t (by simp))
    have h3 : (1 : ℚ) ≤ 3 ^ t.2.2 := one_le_pow₀ (by norm_num)
    have ht1 : |t.1 * 2 ^ t.2.1 / 3 ^ t.2.2| ≤ |t.1| * 2 ^ T := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ t.2.1),
        abs_of_pos (by positivity : (0 : ℚ) < 3 ^ t.2.2), div_le_iff₀ (by positivity)]
      have h0 := abs_nonneg t.1
      have h5 := mul_le_mul_of_nonneg_left h2 h0
      have h4 : |t.1| * 2 ^ T ≤ |t.1| * 2 ^ T * 3 ^ t.2.2 :=
        le_mul_of_one_le_right (by positivity) h3
      linarith
    calc _ ≤ |t.1 * 2 ^ t.2.1 / 3 ^ t.2.2| + |(l.map fun t => t.1 * 2 ^ t.2.1 / 3 ^ t.2.2).sum| :=
          abs_add_le _ _
      _ ≤ _ := by linarith

theorem ht_lsum (l : List (ℚ × ℕ × ℕ)) (Dd T : ℕ) (hDd : 0 < Dd) (hden : ∀ t ∈ l, t.1.den ∣ Dd)
    (hA : ∀ t ∈ l, t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ T) :
    ht (lsum l) ≤ (((l.map fun t => |t.1|).sum : ℚ) + 1) * Dd * 6 ^ T := by
  obtain ⟨N, hN⟩ := lsum_int l Dd T hden (fun t ht => (hA t ht).1.trans (hA t ht).2)
  have hab := lsum_abs l T (fun t ht => (hA t ht).2)
  have hMm : 0 < Dd * 3 ^ T := by positivity
  have h := ht_le_of_mul_eq hMm (q := lsum l) (N := N) (by push_cast; rw [← mul_assoc]; exact hN)
  set S := ((l.map fun t => |t.1|).sum : ℚ)
  have hS : 0 ≤ S := List.sum_nonneg (fun x hx => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
  have h6 : ((6 : ℚ) ^ T) = 2 ^ T * 3 ^ T := by rw [← mul_pow]; norm_num
  have hNle : |(N : ℚ)| ≤ S * 2 ^ T * (Dd * 3 ^ T) := by
    rw [← hN, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < Dd),
      abs_of_pos (by positivity : (0 : ℚ) < 3 ^ T)]
    have : (0 : ℚ) ≤ Dd * 3 ^ T := by positivity
    nlinarith
  refine h.trans (max_le ?_ ?_)
  · have : |(N : ℝ)| = ((|(N : ℚ)| : ℚ) : ℝ) := by push_cast; rfl
    rw [this]
    have h2 : ((|(N : ℚ)| : ℚ) : ℝ) ≤ ((S * 2 ^ T * (Dd * 3 ^ T) : ℚ) : ℝ) := by exact_mod_cast hNle
    refine h2.trans ?_
    have : (S * 2 ^ T * (Dd * 3 ^ T) : ℚ) ≤ (S + 1) * Dd * 6 ^ T := by
      rw [h6]; have : (0 : ℚ) ≤ Dd * 2 ^ T * 3 ^ T := by positivity
      nlinarith
    exact_mod_cast this
  · have : ((Dd * 3 ^ T : ℕ) : ℝ) ≤ (((S + 1) * Dd * 6 ^ T : ℚ) : ℝ) := by
      have h3 : (3 : ℚ) ^ T ≤ 6 ^ T := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have : ((Dd * 3 ^ T : ℕ) : ℚ) ≤ (S + 1) * Dd * 6 ^ T := by
        push_cast
        have : (0 : ℚ) ≤ Dd := by positivity
        have : (0 : ℚ) ≤ Dd * 6 ^ T := by positivity
        nlinarith
      exact_mod_cast this
    exact_mod_cast this

theorem log_six_le_two : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]; nlinarith

theorem six_pow_le_exp (T : ℕ) (x : ℝ) (hT : (T : ℝ) ≤ x) : (6 : ℝ) ^ T ≤ Real.exp (2 * x) := by
  have h6 : (6 : ℝ) ^ T = Real.exp (T * Real.log 6) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 6), ← Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h6]
  apply Real.exp_le_exp.mpr
  have := log_six_le_two
  have h0 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  nlinarith

/-- A family of counterexamples at a FIXED number `H` of packets, one for each
`n`: scale `Lz n ≥ n`, start `X n ≤ 2^{Bd·Lz n}`, `s` packet words of lengths in
`[Lz n, Bd·Lz n]`, a type sequence followed by the actual shortcut orbit for `H`
packets, and pairwise distinct boundary integers among the `H + 1` boundaries. -/
structure CounterDataH (s Bd H : ℕ) where
  Lz : ℕ → ℕ
  X : ℕ → ℕ
  p : ℕ → Fin s → List Bool
  σ : ℕ → ℕ → Fin s
  hLz : ∀ n, n ≤ Lz n
  hX : ∀ n, X n ≤ 2 ^ (Bd * Lz n)
  hlen : ∀ n a, Lz n ≤ (p n a).length ∧ (p n a).length ≤ Bd * Lz n
  hfol : ∀ n, ∀ i < H, Packet.Follows (p n (σ n i)) (shortcut^[ptime (σ n) (p n) i] (X n))
  hdist : ∀ n i j, i < j → j ≤ H →
    shortcut^[ptime (σ n) (p n) i] (X n) ≠ shortcut^[ptime (σ n) (p n) j] (X n)

namespace CounterDataH

/-- The filter: a nonprincipal ultrafilter on `ℕ`. Along an ultrafilter every
bounded real sequence converges, every finite-valued sequence is eventually
constant, and every monomial is either eventually constant or eventually avoids
each fixed value; this is anton's countable diagonalization in one step. -/
abbrev Fh : Filter ℕ := ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)

theorem Fh_le : Fh ≤ atTop := hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le

theorem ev_ge (k : ℕ) : ∀ᶠ n in Fh, k ≤ n := Fh_le (eventually_ge_atTop k)

variable {s Bd H : ℕ} (D : CounterDataH s Bd H)

/-! ### The limit type sequence and the number of followed packets -/

theorem exists_sig (i : ℕ) : ∃ a, ∀ᶠ n in Fh, D.σ n i = a :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n => ⟨D.σ n i, rfl⟩)

def sig (i : ℕ) : Fin s := (D.exists_sig i).choose

theorem sig_spec (i : ℕ) : ∀ᶠ n in Fh, D.σ n i = D.sig i := (D.exists_sig i).choose_spec

/-- Eventually the type sequence agrees with the limit on the first `H` packets. -/
theorem ev_sig : ∀ᶠ n in Fh, ∀ i < H, D.σ n i = D.sig i := by
  have h : ∀ᶠ n in Fh, ∀ i ∈ Finset.range H, D.σ n i = D.sig i :=
    (eventually_all_finset _).mpr fun i _ => D.sig_spec i
  exact h.mono fun n hn i hi => hn i (Finset.mem_range.mpr hi)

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
theorem hw_H : ∀ᶠ n in Fh, ∀ i < H,
    Packet.Follows (D.p n (D.sys.word i)) (shortcut^[Packet.boundaryTime D.sys (D.p n) i] (D.X n)) := by
  filter_upwards [D.ev_sig] with n hs i hi
  rw [boundaryTime_eq]
  change Packet.Follows (D.p n (D.sig i)) (shortcut^[ptime D.sig (D.p n) i] (D.X n))
  rw [← ptime_congr (D.p n) hs i hi.le, ← hs i hi]
  exact D.hfol n i hi

/-- The boundary integers along the limit word. -/
def Xb (n i : ℕ) : ℕ := shortcut^[Packet.boundaryTime D.sys (D.p n) i] (D.X n)

theorem hx_H : ∀ᶠ n in Fh, D.sys.Tracks (D.ept n) (fun b => Packet.offset (D.p n b)) (D.Xb n) H := by
  filter_upwards [D.hz, D.hw_H] with n h1 h2
  exact Packet.tracks D.sys h1 h2

theorem hdist_H : ∀ᶠ n in Fh, ∀ i j, i < j → j ≤ H → D.Xb n i ≠ D.Xb n j := by
  filter_upwards [D.ev_sig] with n hs i j hij hj heq
  apply D.hdist n i j hij hj
  unfold Xb at heq
  rw [boundaryTime_eq, boundaryTime_eq] at heq
  change shortcut^[ptime D.sig (D.p n) i] (D.X n) = shortcut^[ptime D.sig (D.p n) j] (D.X n) at heq
  have hc := ptime_congr (D.p n) hs
  rw [hc i (hij.le.trans hj), hc j hj]
  exact heq

/-! ### Explicit heights of the values of fixed polynomials (`κ = 2`) -/

/-- A nonnegative representation of a class of the semigroup. -/
def rep (g : D.Gam) : Fin s → ℕ :=
  if h : g ∈ D.sys.Semi then (D.sys.semi_repr h).choose else 0

theorem rep_spec {g : D.Gam} (h : g ∈ D.sys.Semi) :
    g = ((fun a => (D.rep g a : ℤ) : Fin s → ℤ) : D.Gam) := by
  have e := (D.sys.semi_repr h).choose_spec
  rw [rep, dif_pos h]
  conv_lhs => rw [e]
  have : (fun a => ((D.sys.semi_repr h).choose a : ℤ)) =
      ∑ a, (D.sys.semi_repr h).choose a • (Pi.single a 1 : Fin s → ℤ) := by
    ext b; simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  have hm := map_sum (QuotientAddGroup.mk' D.K)
    (fun a => (D.sys.semi_repr h).choose a • (Pi.single a 1 : Fin s → ℤ)) Finset.univ
  simp only [map_nsmul, QuotientAddGroup.mk'_apply] at hm
  rw [hm]
  rfl

def AN (n : ℕ) (k : Fin s → ℕ) : ℕ := ∑ a, k a * D.len n a
def CN (n : ℕ) (k : Fin s → ℕ) : ℕ := ∑ a, k a * D.cnt n a

theorem CN_le (n : ℕ) (k : Fin s → ℕ) : D.CN n k ≤ D.AN n k :=
  Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ List.count_le_length

theorem ept_rep {n : ℕ} (hg : D.Good n) {g : D.Gam} (h : g ∈ D.sys.Semi) :
    (D.ept n).val g = (2 : ℚ) ^ D.AN n (D.rep g) / 3 ^ D.CN n (D.rep g) /
      (D.E D.n₀).val (fun a => (D.rep g a : ℤ)) := by
  have hs := D.ept_spec hg (fun a => (D.rep g a : ℤ))
  rw [← D.rep_spec h] at hs
  rw [eq_div_iff (Point.val_ne_zero _ _), mul_comm, ← hs, E_val]
  have e2 : D.A2 n (fun a => (D.rep g a : ℤ)) = (D.AN n (D.rep g) : ℤ) := by simp [A2, AN]
  have e3 : D.A3 n (fun a => (D.rep g a : ℤ)) = (D.CN n (D.rep g) : ℤ) := by simp [A3, CN]
  rw [e2, e3, u23, zpow_neg, zpow_natCast, zpow_natCast, div_eq_mul_inv]

/-- The triple list of a polynomial at parameter `n`. -/
def tlist (n : ℕ) (Q : Poly D.Gam) : List (ℚ × ℕ × ℕ) :=
  Q.map fun y => (y.2 / (D.E D.n₀).val (fun a => (D.rep y.1 a : ℤ)),
    D.AN n (D.rep y.1), D.CN n (D.rep y.1))

theorem value_tlist {n : ℕ} (hg : D.Good n) (Q : Poly D.Gam) (hQ : InSub D.sys.Semi Q) :
    value (D.ept n) Q = lsum (D.tlist n Q) := by
  induction Q with
  | nil => simp [value, lsum, tlist]
  | cons y Q ih =>
    rcases y with ⟨g, c⟩
    have hgS : g ∈ D.sys.Semi := hQ (g, c) (by simp)
    have ih' := ih (fun x hx => hQ x (by simp [hx]))
    simp only [value, tlist, lsum, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih', D.ept_rep hg hgS]
    have : (D.E D.n₀).val (fun a => (D.rep g a : ℤ)) ≠ 0 := Point.val_ne_zero _ _
    field_simp

theorem tendsto_AN (k : Fin s → ℕ) :
    Tendsto (fun n => (D.AN n k : ℝ) / D.Lr n) Fh (𝓝 (D.wV (fun a => (k a : ℤ)))) := by
  have := D.tendsto_A2 (fun a => (k a : ℤ))
  refine this.congr fun n => ?_
  simp [A2, AN]

/-- **Explicit value heights**: a fixed polynomial with weights `≤ M` has
`ht(Q(z_n)) ≤ exp((2M + 1) L)` eventually. -/
theorem hval (Q : Poly D.Gam) (M : ℝ) (hM : 0 ≤ M) (hQ : InSub D.sys.Semi Q)
    (hQM : ∀ y ∈ Q, D.sys.w y.1 ≤ M) :
    ∀ᶠ n in Fh, ht (value (D.ept n) Q) ≤ Real.exp ((2 * M + 1) * D.Lr n) := by
  set rs : List ℚ := Q.map fun y => y.2 / (D.E D.n₀).val (fun a => (D.rep y.1 a : ℤ))
  set Dd : ℕ := (rs.map Rat.den).prod
  have hDd : 0 < Dd := List.prod_pos (fun x hx => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx; exact r.den_pos)
  set S : ℚ := (rs.map fun r => |r|).sum
  have hS : ∀ n, ((D.tlist n Q).map fun t => |t.1|).sum = S := by
    intro n; simp [tlist, S, rs, List.map_map, Function.comp_def]
  have hden : ∀ n, ∀ t ∈ D.tlist n Q, t.1.den ∣ Dd := by
    intro n t ht
    simp only [tlist, List.mem_map] at ht
    obtain ⟨y, hy, rfl⟩ := ht
    exact List.dvd_prod (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩)
  -- each exponent is eventually at most (M + 1/4) L
  have hA : ∀ y ∈ Q.toFinset, ∀ᶠ n in Fh,
      (D.AN n (D.rep y.1) : ℝ) ≤ (M + 1 / 4) * D.Lr n := by
    intro y hy
    have hy' := List.mem_toFinset.mp hy
    have hw : D.wV (fun a => (D.rep y.1 a : ℤ)) ≤ M := by
      have := hQM y hy'
      rw [D.rep_spec (hQ y hy')] at this
      change D.wt _ ≤ M at this
      rwa [wt_mk] at this
    have hlt : D.wV (fun a => (D.rep y.1 a : ℤ)) < M + 1 / 4 := by linarith
    filter_upwards [(D.tendsto_AN (D.rep y.1)).eventually (gt_mem_nhds hlt), D.ev_Lr]
      with n hn hL
    rw [div_lt_iff₀ (by linarith)] at hn
    exact hn.le
  have hAll := (eventually_all_finset Q.toFinset).mpr hA
  have hC0 : ∀ᶠ n in Fh, ((S : ℝ) + 1) * Dd ≤ Real.exp (D.Lr n / 2) := by
    have ht : Tendsto (fun n => Real.exp (D.Lr n / 2)) Fh atTop :=
      Real.tendsto_exp_atTop.comp (D.tendsto_Lr.atTop_div_const (by norm_num))
    exact ht.eventually (eventually_ge_atTop _)
  filter_upwards [hAll, hC0, D.ev_good, D.ev_Lr] with n hn hc hg hL
  set T : ℕ := ⌊(M + 1 / 4) * D.Lr n⌋₊
  have hTx : (T : ℝ) ≤ (M + 1 / 4) * D.Lr n := Nat.floor_le (by positivity)
  have hbnd : ∀ t ∈ D.tlist n Q, t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ T := by
    intro t ht
    simp only [tlist, List.mem_map] at ht
    obtain ⟨y, hy, rfl⟩ := ht
    refine ⟨D.CN_le n _, Nat.le_floor (hn y (List.mem_toFinset.mpr hy))⟩
  rw [D.value_tlist hg Q hQ]
  have h1 := ht_lsum (D.tlist n Q) Dd T hDd (hden n) hbnd
  rw [hS n] at h1
  have h1' : ht (lsum (D.tlist n Q)) ≤ ((S : ℝ) + 1) * Dd * (6 : ℝ) ^ T := by
    have : ((((S + 1) * Dd * 6 ^ T : ℚ)) : ℝ) = ((S : ℝ) + 1) * Dd * (6 : ℝ) ^ T := by push_cast; ring
    rw [← this]; exact_mod_cast h1
  refine h1'.trans ?_
  have h6 := six_pow_le_exp T _ hTx
  calc ((S : ℝ) + 1) * Dd * (6 : ℝ) ^ T ≤ Real.exp (D.Lr n / 2) * Real.exp (2 * ((M + 1 / 4) * D.Lr n)) :=
        mul_le_mul hc h6 (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((2 * M + 1) * D.Lr n) := by rw [← Real.exp_add]; ring_nf

/-! ### The initial configuration and the contradiction at fixed `H` -/

theorem ht_X0 (n : ℕ) : ht ((D.X n : ℕ) : ℚ) ≤ Real.exp ((5 * Bd : ℝ) * D.Lr n) := by
  have h1 : ht ((D.X n : ℕ) : ℚ) = max (D.X n : ℝ) 1 := by simp [ht]
  rw [h1]
  have h2 : (2 : ℝ) ^ (Bd * D.Lz n) ≤ Real.exp (Bd * D.Lr n) := by
    have := two_pow_le_exp (Bd * D.Lz n)
    unfold Lr
    push_cast at this
    exact this
  have h3 : Real.exp (Bd * D.Lr n) ≤ Real.exp ((5 * Bd : ℝ) * D.Lr n) := by
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ Bd * D.Lr n := by unfold Lr; positivity
    nlinarith
  refine max_le ?_ (Real.one_le_exp (by unfold Lr; positivity))
  refine le_trans ?_ (h2.trans h3)
  exact_mod_cast D.hX n

theorem ht_c (n : ℕ) (b : Fin s) :
    ht (-Packet.offset (D.p n b)) ≤ Real.exp ((5 * Bd : ℝ) * D.Lr n) := by
  rw [ht_neg]
  refine (ht_offset _).trans ((two_pow_le_exp _).trans (Real.exp_le_exp.mpr ?_))
  have := (D.hlen n b).2
  have h' : ((5 * (D.p n b).length : ℕ) : ℝ) ≤ 5 * (Bd * D.Lz n : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_left 5 this
  unfold Lr
  push_cast at h' ⊢
  linarith

theorem hzB (a : Fin s) : D.sys.w (D.sys.z a) ≤ Bd := by
  show D.wt ((Pi.single a 1 : Fin s → ℤ) : D.Gam) ≤ _
  rw [wt_mk]
  have := (D.wl_mem a).2
  simpa [wV, Pi.single_apply] using this

/-- **No counterexample family at a fixed `H ≥ need`**, under `SubspaceHyp`. -/
theorem false_of_H (D : CounterDataH s Bd H) (hsub : SubspaceHyp)
    (hH : System.need s (Bd : ℝ) 2 (s + 1) 0 (5 * Bd : ℝ) ≤ H) : False := by
  let a : ℕ → Option (Fin s) → ℚ := fun n o => match o with
    | none => (D.X n : ℚ)
    | some b => -Packet.offset (D.p n b)
  have hval1 : ∀ (e' : Point D.Gam) (r o : Option (Fin s)),
      value e' (System.unitRow r o) = if r = o then 1 else 0 := by
    intro e' r o
    by_cases hro : r = o <;> simp [System.unitRow, hro, value, e'.one]
  have hy : ∀ᶠ n in Fh, System.Spans (System.unitRow (A := Fin s) (G := D.Gam)) (D.ept n) (a n)
      (fun b => Packet.offset (D.p n b)) (D.Xb n) := by
    refine Eventually.of_forall fun n => ⟨?_, fun b => ?_⟩
    · simp only [hval1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, a]
      simp [Xb, Packet.boundaryTime]
    · simp only [hval1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, a]
  have hP : ∀ r o, InSub D.sys.Semi (System.unitRow (A := Fin s) (G := D.Gam) r o) := by
    intro r o x hx
    by_cases hro : r = o
    · simp only [System.unitRow, hro, if_true, List.mem_singleton] at hx; subst hx
      exact D.sys.Semi.zero_mem
    · simp [System.unitRow, hro] at hx
  have hD0 : ∀ r o, ∀ y ∈ System.unitRow (A := Fin s) (G := D.Gam) r o,
      D.sys.w y.1 ≤ ((0 : ℕ) : ℝ) := by
    intro r o y hy
    by_cases hro : r = o
    · simp only [System.unitRow, hro, if_true, List.mem_singleton] at hy; subst hy; simp
    · simp [System.unitRow, hro] at hy
  have ha : ∀ r, ∀ᶠ n in Fh, ht (a n r) ≤ Real.exp ((5 * Bd : ℝ) * D.Lr n) := by
    intro r
    refine Eventually.of_forall fun n => ?_
    cases r with
    | none => exact D.ht_X0 n
    | some b => exact D.ht_c n b
  have hcard : Fintype.card (Option (Fin s)) = s + 1 := by simp
  have hH' : System.need (Fintype.card (Fin s)) (Bd : ℝ) 2 (s + 1) 0 (5 * Bd : ℝ) ≤ H := by
    rwa [Fintype.card_fin]
  exact D.sys.eliminate_explicit hsub D.places D.tendsto_Lr
    (classIndep_of_places hsub D.places D.tendsto_Lr D.ratio) D.ρ D.ρ_inj D.compat
    (Nat.cast_nonneg Bd) D.hzB (by norm_num) D.hval D.hx_H D.hdist_H (s + 1) (Option (Fin s))
    hcard 0 (5 * Bd : ℝ) (by positivity) hH' System.unitRow a Fh inferInstance le_rfl hP hD0 ha hy

end CounterDataH

/-- **The explicit number of packets** `H*(s,B)`: the stage recursion
`System.need` run from `s + 1` coordinate rows of weight `0`, coefficient
log-heights `≤ 5B·L` (`X ≤ 2^{BL}`, `ht(offset) ≤ 2^{5|w|}`), letter weights
`≤ B` and value-height slope `κ = 2`. Stage `t` (with `m = s + 1 − t` rows of
weight `≤ D_t` and log-height slope `K_t`) uses
`M_t = max(4(D_t + B s^{D_t+1}), B, 4(2 + (m 2^s · 2 m K_t + 1)/log 2))`,
`D_{t+1} = D_t + ⌈M_t⌉`, `K_{t+1} = K_t + 2 M_t + 1`, and needs
`max(s^{D_t+1} + D_t + 1, ⌊M_t⌋ + 1)` packets. -/
def Hstar (s B : ℕ) : ℕ := System.need s (B : ℝ) 2 (s + 1) 0 (5 * B : ℝ)

/-- **anton's packet theorem with an explicit `H`** (conditional only on
`SubspaceHyp`). For all `s, B` there is `L₀` (ineffective) such that for every
`L ≥ L₀`, a start `X ≤ 2^{BL}` followed by the actual shortcut orbit through
`Hstar s B` packets drawn from `s` words of lengths in `[L, BL]` has two equal
boundary integers among the `Hstar s B + 1` boundaries. -/
theorem packet_repeat_explicit_all (hsub : SubspaceHyp) (s B : ℕ) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ X : ℕ, X ≤ 2 ^ (B * L) →
      ∀ (p : Fin s → List Bool) (σ : ℕ → Fin s),
        (∀ a, L ≤ (p a).length ∧ (p a).length ≤ B * L) →
        (∀ i < Hstar s B, Packet.Follows (p (σ i)) (shortcut^[ptime σ p i] X)) →
        ∃ i j, i < j ∧ j ≤ Hstar s B ∧
          shortcut^[ptime σ p i] X = shortcut^[ptime σ p j] X := by
  by_contra hcon
  push Not at hcon
  choose Lz hLz X hX p σ hlen hfol hdist using hcon
  exact CounterDataH.false_of_H (H := Hstar s B) ⟨Lz, X, p, σ, hLz, hX, hlen, hfol, hdist⟩ hsub
    le_rfl

/-- **`packet_repeat_used` with the explicit `H = Hstar s B`** (anton's theorem,
explicit-`H` form of effective-packet.md / critic-430/431, conditional only on
`SubspaceHyp`): the length condition is needed only on the packets used. -/
theorem packet_repeat_explicit (hsub : SubspaceHyp) (s B : ℕ) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ X : ℕ, X ≤ 2 ^ (B * L) →
      ∀ (p : Fin s → List Bool) (σ : ℕ → Fin s),
        (∀ i < Hstar s B, L ≤ (p (σ i)).length ∧ (p (σ i)).length ≤ B * L) →
        (∀ i < Hstar s B, Packet.Follows (p (σ i)) (shortcut^[ptime σ p i] X)) →
        ∃ i j, i < j ∧ j ≤ Hstar s B ∧
          shortcut^[ptime σ p i] X = shortcut^[ptime σ p j] X := by
  obtain ⟨L₀, hH⟩ := packet_repeat_explicit_all hsub s B
  set H := Hstar s B with hHdef
  have hH1 : 1 ≤ H := System.one_le_need _ _ _ _ _ _
  refine ⟨L₀, fun L hL X hX p σ hlen hfol => ?_⟩
  let p' : Fin s → List Bool := fun a => if ∃ i < H, σ i = a then p a else p (σ 0)
  have hp' : ∀ i < H, p' (σ i) = p (σ i) := fun i hi => if_pos ⟨i, hi, rfl⟩
  have ht : ∀ i ≤ H, ptime σ p' i = ptime σ p i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => simp only [ptime]; rw [ih (by omega), hp' i (by omega)]
  have hlen' : ∀ a, L ≤ (p' a).length ∧ (p' a).length ≤ B * L := by
    intro a
    by_cases h : ∃ i < H, σ i = a
    · obtain ⟨i, hi, rfl⟩ := h
      rw [hp' i hi]
      exact hlen i hi
    · simp only [p', if_neg h]
      exact hlen 0 hH1
  obtain ⟨i, j, hij, hjH, heq⟩ := hH L hL X hX p' σ hlen'
    (fun i hi => by rw [hp' i hi, ht i hi.le]; exact hfol i hi)
  refine ⟨i, j, hij, hjH, ?_⟩
  rwa [ht i (by omega), ht j hjH] at heq

end Setup
end PacketWindow

end
