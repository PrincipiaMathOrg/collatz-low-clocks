import Collatz.Community.Ledger.PacketExplicitOne

/-!
# anton's packet theorem with a FIXED number of packets: the explicit elimination

Mathematics: **anton**, n-617cf7f99b (the packet theorem; §3 elimination). The
explicit-`H` restructuring (a dichotomy at a threshold `W` fixed in advance,
Case A by a truncated window identity, Case B by the relation step with a
prescribed `M`, and `H ≥ M` for the tail valuation) is effective-packet.md as
corrected by critic-430/431. The truncated window identity is a finite form of
**alfredrossi**'s n-8868eb07eb §1. Formalised by DreamingOfClouds (lean-178),
reusing lean-174's `relationStep_of_subspace` proof verbatim except for the
choice of `M`.

The Subspace Theorem enters only through the hypothesis `SubspaceHyp`.

Main results (namespace `PacketWindow.System`):
* `relationStep_explicit`: the relation step with `M` given in advance; it needs
  one nonzero coefficient of weight `≤ M/4`, letter weights `≤ M`, the explicit
  height budget, and only `⌊M⌋ + 1` tracked packets. The output `Q` has weights `≤ M`.
* `stageM`, `need`: the explicit stage recursion (truncation `M_t`, weights
  `D_{t+1} = D_t + ⌈M_t⌉`, log-height slopes `K_{t+1} = K_t + κ M_t + 1`).
* `eliminate_explicit`: along a filter, boundary integers tracked for `H`
  packets and pairwise distinct, plus a spanning configuration of `m` rows with
  `H ≥ need s Bw κ m D K`, give `False`. Each stage is Case A
  (`window_repeat_explicit`) or Case B (`relationStep_explicit`, one row fewer).
-/

noncomputable section
open Filter
open scoped BigOperators

namespace PacketWindow

variable {A G : Type} [AddCommGroup G] [DecidableEq G]

namespace System

variable (B : System A G) [Fintype A]

set_option maxHeartbeats 4000000 in
/-- **The relation step with a prescribed `M`** (Case B of the explicit-`H`
proof). The same argument as `relationStep_of_subspace`, but `M` is given in
advance: it must dominate `4 w(g₀)` for one nonzero coefficient `g₀` of the
non-formal row, the letter weights, and the explicit height budget
`4 (2 + (|R| 2^s · 2Σ|K_r| + 1)/log 2)`, where `ht(a_r) ≤ exp(K_r L)`. The tail
valuation needs only `⌊M⌋ + 1` tracked packets. The output polynomials `Q`
have all weights `≤ M`. -/
theorem relationStep_explicit (hsub : SubspaceHyp) {e : ℕ → Point G} {L : ℕ → ℝ}
    {F₀ : Filter ℕ} (pl : Places B e L F₀) (hL : Tendsto L F₀ atTop)
    (hind : ClassIndep e F₀) {H : Type} [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] (ρ : G →+ H) (hρ : Function.Injective ρ)
    (hcompat : ∀ g h, B.w g < B.w h → ρ g < ρ h)
    {c : ℕ → A → ℚ} {X : ℕ → ℕ → ℕ} {h : ℕ → ℕ}
    (hx : ∀ᶠ n in F₀, B.Tracks (e n) (c n) (X n) (h n))
    (R : Type) [Fintype R] [DecidableEq R] (P : R → Row A G) (a : ℕ → R → ℚ)
    (F : Filter ℕ) (hF : F.NeBot) (hFF : F ≤ F₀) (hP : ∀ r o, InSub B.Semi (P r o))
    (Ka : R → ℝ) (hKa : ∀ r, ∀ᶠ n in F, ht (a n r) ≤ Real.exp (Ka r * L n))
    (hy : ∀ᶠ n in F, Spans P (e n) (a n) (c n) (X n))
    (M : ℝ) (r₁ : R) (g₀ : G) (hg₀ : B.fcoeff (P r₁) g₀ ≠ 0) (hg₀M : 4 * B.w g₀ ≤ M)
    (hzM : ∀ b, B.w (B.z b) ≤ M)
    (hMbig : 4 * (2 + ((Fintype.card R : ℝ) * 2 ^ Fintype.card A * (2 * ∑ r, |Ka r|) + 1)
      / Real.log 2) ≤ M)
    (hhM : ∀ᶠ n in F, ⌊M⌋₊ + 1 ≤ h n) :
    ∃ F' : Filter ℕ, F'.NeBot ∧ F' ≤ F ∧ ∃ (Q : R → Poly G) (j : R),
      (∀ r, InSub B.Semi (Q r)) ∧ (∀ r, ∀ y ∈ Q r, B.w y.1 ≤ M) ∧
      (∀ᶠ n in F', ∑ r, a n r * value (e n) (Q r) = 0) ∧
      (∀ᶠ n in F', value (e n) (Q j) ≠ 0) := by
  classical
  obtain ⟨d, hd, hmin⟩ := B.exists_first ρ hcompat (hP r₁) hg₀
  have hdg₀ : B.w d ≤ B.w g₀ := by
    by_contra hlt
    push Not at hlt
    exact absurd (hmin g₀ hg₀) (not_le.mpr (hcompat _ _ hlt))
  have hdS : d ∈ B.Semi := B.fcoeff_semi (hP r₁) hd
  have hwd : 0 ≤ B.w d := B.w_nonneg hdS
  -- coefficient heights
  set CA : ℝ := 2 * ∑ r, |Ka r| with hCA
  have hCA0 : 0 ≤ CA := by positivity
  -- the choice of M (δ = 1)
  set ℓ : ℝ := Real.log 2 with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by norm_num)
  set s : ℕ := Fintype.card A
  set b₀ : A := B.word 0
  have hM1 : 4 * B.w d ≤ M := by linarith
  have hM2 : B.w (B.z b₀) ≤ M := hzM b₀
  have hM3 : 4 * (2 + ((Fintype.card R : ℝ) * 2 ^ s * CA + 1) / ℓ) ≤ M := by
    simpa [hCA, hℓ, s] using hMbig
  have hM0 : 0 ≤ M := le_trans (by linarith) hM1
  have hM4 : 2 ≤ M / 4 := by
    have : 0 ≤ ((Fintype.card R : ℝ) * 2 ^ s * CA + 1) / ℓ := by positivity
    linarith
  set V : Finset G := B.Low (M / 2) with hV
  -- the variables
  set ι := R × {u // u ∈ B.Low M}
  set D : ℕ → ℚ := fun n => ∏ r, ((a n r).den : ℚ) with hD
  set Acoef : ℕ → R → ℚ := fun n r => D n * a n r with hAcoef
  have hAint : ∀ n r, ∃ z : ℤ, Acoef n r = z := fun n r => clear_den (a n) r
  have hDpos : ∀ n, 0 < D n := fun n =>
    Finset.prod_pos fun r _ => by exact_mod_cast (a n r).den_pos
  set x : ℕ → ι → ℚ := fun n i => Acoef n i.1 * (e n).val i.2.1 with hx_def
  -- the card of ι is at least 2
  have hz0 : B.z b₀ ≠ 0 := by
    intro h0; have := B.growth b₀; rw [h0, map_zero] at this; linarith
  have hcard : 2 ≤ Fintype.card ι := by
    have h0 : (0 : G) ∈ B.Low M := B.zero_mem_Low hM0
    have h1 : B.z b₀ ∈ B.Low M := B.mem_Low.mpr
      ⟨AddSubmonoid.subset_closure (Set.mem_range_self b₀), hM2⟩
    have : 2 ≤ Fintype.card {u // u ∈ B.Low M} := by
      rw [Fintype.card_coe]
      exact Finset.one_lt_card.mpr ⟨0, h0, B.z b₀, h1, hz0.symm⟩
    calc 2 ≤ Fintype.card {u // u ∈ B.Low M} := this
      _ ≤ Fintype.card R * Fintype.card {u // u ∈ B.Low M} :=
          Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr ⟨r₁⟩)
      _ = Fintype.card ι := (Fintype.card_prod _ _).symm
  -- heights of the classes
  choose Kb hKb using pl.bound
  set Ke : ℝ := ∑ u ∈ B.Low M, |Kb u| with hKe
  have hKe0 : 0 ≤ Ke := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKbe : ∀ u ∈ B.Low M, Kb u ≤ Ke := fun u hu =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun u => |Kb u|)
      (fun _ _ => abs_nonneg _) hu)
  set K1 : ℝ := CA + Ke with hK1def
  set Kh : ℝ := 3 * Fintype.card ι * K1 + 1 with hKh
  have hK1 : 0 ≤ K1 := add_nonneg hCA0 hKe0
  have hKh0 : 0 < Kh := by positivity
  set ε : ℝ := 1 / Kh with hεdef
  have hε : 0 < ε := by positivity
  -- the forms
  let Linf : ι → ι → ℚ := fun κ => Pi.single κ 1
  let Lp : ℕ → ι → ι → ℚ := fun p => if p = 2 then B.form2 P M r₁ d V else Linf
  have hLinf : LinearIndependent ℚ Linf := by
    convert (Pi.basisFun ℚ ι).linearIndependent using 1
    funext κ; simp [Linf, Pi.basisFun_apply]
  have hLp : ∀ p ∈ ({2, 3} : Finset ℕ), LinearIndependent ℚ (Lp p) := by
    intro p _
    by_cases hp : p = 2
    · simp only [Lp, hp, if_true]; exact B.form2_indep ρ hρ P M r₁ d V hd hmin
    · simp only [Lp, hp, if_false]; exact hLinf
  obtain ⟨Λ, hΛ0, hΛ⟩ := hsub ι hcard {2, 3}
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num) Linf Lp hLinf hLp ε hε
  -- eventual facts
  have hLF : Tendsto L F atTop := hL.mono_left hFF
  have hL0 : ∀ᶠ n in F, 0 ≤ L n := hLF.eventually (eventually_ge_atTop 0)
  have hAbound : ∀ᶠ n in F, ∀ r, |((Acoef n r : ℚ) : ℝ)| ≤ Real.exp (CA * L n) := by
    filter_upwards [eventually_all.mpr hKa, hL0] with n hn hl
    intro r
    have hDle : ((D n : ℚ) : ℝ) ≤ ∏ r', ht (a n r') := by
      simp only [hD]; push_cast
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun r' _ => den_le_ht _)
    have hprod : ∏ r', ht (a n r') ≤ Real.exp ((∑ r', |Ka r'|) * L n) := by
      calc ∏ r', ht (a n r') ≤ ∏ r', Real.exp (|Ka r'| * L n) :=
            Finset.prod_le_prod₀ (fun r' _ => by linarith [one_le_ht (a n r')]) fun r' _ =>
              (hn r').trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) hl))
        _ = Real.exp ((∑ r', |Ka r'|) * L n) := by rw [← Real.exp_sum, Finset.sum_mul]
    have har : |((a n r : ℚ) : ℝ)| ≤ Real.exp ((∑ r', |Ka r'|) * L n) := by
      refine (abs_le_ht _).trans ((hn r).trans (Real.exp_le_exp.mpr ?_))
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun r' => |Ka r'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r))) hl
    have hD0 : (0 : ℝ) ≤ ((D n : ℚ) : ℝ) := by exact_mod_cast (hDpos n).le
    simp only [hAcoef]
    push_cast
    rw [abs_mul, abs_of_nonneg hD0]
    calc ((D n : ℚ) : ℝ) * |((a n r : ℚ) : ℝ)|
        ≤ Real.exp ((∑ r', |Ka r'|) * L n) * Real.exp ((∑ r', |Ka r'|) * L n) :=
          mul_le_mul (hDle.trans hprod) har (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (CA * L n) := by rw [← Real.exp_add, hCA]; ring_nf
  have hEb : ∀ᶠ n in F, ∀ u ∈ B.Low M, |(((e n).val u : ℚ) : ℝ)| ≤ Real.exp (Ke * L n) ∧
      (((padicNorm 2 ((e n).val u)) : ℚ) : ℝ) ≤ Real.exp (Ke * L n) ∧
      (((padicNorm 3 ((e n).val u)) : ℚ) : ℝ) ≤ Real.exp (Ke * L n) := by
    filter_upwards [hFF ((eventually_all_finset (B.Low M)).mpr fun u _ => hKb u), hL0]
      with n hn hl u hu
    have hm : Real.exp (Kb u * L n) ≤ Real.exp (Ke * L n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hKbe u hu) hl)
    obtain ⟨h1, h2, h3⟩ := hn u hu
    exact ⟨h1.trans hm, h2.trans hm, h3.trans hm⟩
  have hUp : ∀ᶠ n in F, ∀ u ∈ B.Low M,
      |(((e n).val u : ℚ) : ℝ)| * (((padicNorm 3 ((e n).val u)) : ℚ) : ℝ) ≤
        (2 : ℝ) ^ ((B.w u + 1) * L n) :=
    hFF ((eventually_all_finset (B.Low M)).mpr fun u _ => pl.upper u 1 one_pos)
  -- input (3) for the valuation lemma
  set t : ℕ := ⌊M⌋₊ + 1
  have hS : ∀ δ > 0, ∀ᶠ n in F,
      Small (∑ r, Acoef n r * value (e n) (B.past (P r) t)) ((M - δ) * L n) := by
    intro δ hδ
    have hδ2 : 0 < δ / 2 := by linarith
    filter_upwards [hy, hFF hx, hhM,
      hFF (pl.lower (B.M t) (δ / 2) hδ2), eventually_small_const hLF (B.U t) hδ2, hL0]
      with n hyn hxn htn hEn hUn hl
    have hcomp := B.composed hyn hxn t htn
    have heq : ∑ r, Acoef n r * value (e n) (B.past (P r) t) =
        D n * ((B.U t * (e n).val (B.M t)) * (X n t : ℚ)) := by
      rw [← hcomp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by simp only [hAcoef]; ring
    rw [heq]
    have hDs : Small (D n) 0 := small_of_int _ ⟨∏ r, ((a n r).den : ℤ), by simp [hD]⟩
    have hXs : Small (X n t : ℚ) 0 := small_of_int _ ⟨X n t, by simp⟩
    have hwt : (t : ℝ) ≤ B.w (B.M t) := B.w_M_ge t
    have htM : M < t := by
      have := Nat.lt_floor_add_one M; push_cast [t]; linarith
    refine (hDs.mul ((hUn.mul hEn).mul hXs)).mono ?_
    nlinarith
  have hlam : ∀ᶠ n in F, ∀ v ∈ V, Small (B.lam P M v (e n) (Acoef n)) ((M - 1) * L n) := by
    refine (eventually_all_finset V).mpr fun v hv => ?_
    exact B.tail_valuation hP (B.mem_Low.mp hv).1 hLF
      (fun g δ hδ => hFF (pl.lower g δ hδ))
      (Eventually.of_forall fun n r => small_of_int _ (hAint n r)) hS 1 one_pos
  -- the inequality at the points
  have hev : ∀ᶠ n in F, ∃ l ∈ Λ, ∑ i, l i * x n i = 0 := by
    filter_upwards [hAbound, hEb, hUp, hlam, hL0] with n hAn hEn hUpn hlamn hl
    apply hΛ (x n)
    · -- `{2,3}`-integrality
      intro κ q hq hqS
      have hq2 : q ≠ 2 := fun h => hqS (by simp [h])
      have hq3 : q ≠ 3 := fun h => hqS (by simp [h])
      haveI := Fact.mk hq
      simp only [hx_def, padicNorm.mul]
      obtain ⟨z, hz⟩ := hAint n κ.1
      rw [hz]
      exact mul_le_one₀ (padicNorm.of_int z) (padicNorm.nonneg _)
        (pl.sint n κ.2.1 q hq hq2 hq3)
    · -- the product bound
      haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      set sv : ℝ := (2 : ℝ) ^ (-((M / 4 - 2) * L n)) with hsv
      have hsv1 : sv ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (neg_nonpos.mpr (mul_nonneg (by linarith) hl))
      have hsv0 : 0 < sv := by positivity
      let piv : ι → Prop := fun κ => κ.1 = r₁ ∧ κ.2.1 - d ∈ V
      -- the factor at each coordinate
      have hfac : ∀ κ, |((x n κ : ℚ) : ℝ)| *
          (((padicNorm 2 (∑ i, B.form2 P M r₁ d V κ i * x n i)) : ℚ) : ℝ) *
          (((padicNorm 3 (x n κ)) : ℚ) : ℝ) ≤
          Real.exp (CA * L n) * (if piv κ then sv else 1) := by
        intro κ
        obtain ⟨z, hz⟩ := hAint n κ.1
        have hA2 : (((padicNorm 2 (Acoef n κ.1)) : ℚ) : ℝ) ≤ 1 := padicNorm_int_le 2 _ ⟨z, hz⟩
        have hA3 : (((padicNorm 3 (Acoef n κ.1)) : ℚ) : ℝ) ≤ 1 := padicNorm_int_le 3 _ ⟨z, hz⟩
        have hAabs := hAn κ.1
        by_cases hp : piv κ
        · rw [if_pos hp, B.form2_dot_piv P M r₁ d V κ hp (e n) (Acoef n)]
          set v := κ.2.1 - d
          set u := κ.2.1
          have hvV : v ∈ V := hp.2
          have hwv : B.w v ≤ M / 2 := (B.mem_Low.mp hvV).2
          have hwu : B.w u = B.w v + B.w d := by
            show B.w κ.2.1 = B.w (κ.2.1 - d) + B.w d
            rw [← map_add, sub_add_cancel]
          have hlv := hlamn v hvV
          unfold Small at hlv
          have hup := hUpn u κ.2.2
          simp only [hx_def, padicNorm.mul, Rat.cast_mul, abs_mul]
          calc |((Acoef n κ.1 : ℚ) : ℝ)| * |(((e n).val u : ℚ) : ℝ)| *
                (((padicNorm 2 (B.lam P M v (e n) (Acoef n))) : ℚ) : ℝ) *
                ((((padicNorm 3 (Acoef n κ.1)) : ℚ) : ℝ) *
                  (((padicNorm 3 ((e n).val u)) : ℚ) : ℝ))
              ≤ Real.exp (CA * L n) * 1 *
                ((2 : ℝ) ^ ((B.w u + 1) * L n) * (2 : ℝ) ^ (-((M - 1) * L n))) := by
                have h3n : (0 : ℝ) ≤ (((padicNorm 3 ((e n).val u)) : ℚ) : ℝ) := by
                  exact_mod_cast padicNorm.nonneg _
                have h2n : (0 : ℝ) ≤ (((padicNorm 2 (B.lam P M v (e n) (Acoef n)))
                    : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
                have := mul_le_mul hup hlv h2n (by positivity)
                have h3a : (0 : ℝ) ≤ (((padicNorm 3 (Acoef n κ.1)) : ℚ) : ℝ) := by
                  exact_mod_cast padicNorm.nonneg _
                calc _ = (|((Acoef n κ.1 : ℚ) : ℝ)| * (((padicNorm 3 (Acoef n κ.1)) : ℚ) : ℝ))
                      * ((|(((e n).val u : ℚ) : ℝ)| * (((padicNorm 3 ((e n).val u)) : ℚ) : ℝ))
                      * (((padicNorm 2 (B.lam P M v (e n) (Acoef n))) : ℚ) : ℝ)) := by ring
                  _ ≤ (Real.exp (CA * L n) * 1) *
                      ((2 : ℝ) ^ ((B.w u + 1) * L n) * (2 : ℝ) ^ (-((M - 1) * L n))) :=
                    mul_le_mul (mul_le_mul hAabs hA3 h3a (Real.exp_pos _).le) this
                      (by positivity) (by positivity)
            _ ≤ Real.exp (CA * L n) * sv := by
                rw [mul_one, ← Real.rpow_add (by norm_num)]
                apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
                apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                nlinarith
        · rw [if_neg hp, mul_one, B.form2_dot_nonpiv P M r₁ d V κ hp (x n)]
          have hu := pl.unit n κ.2.1
          simp only [hx_def, padicNorm.mul, Rat.cast_mul, abs_mul]
          have h2e : (0 : ℝ) ≤ (((padicNorm 2 ((e n).val κ.2.1)) : ℚ) : ℝ) := by
            exact_mod_cast padicNorm.nonneg _
          have h3e : (0 : ℝ) ≤ (((padicNorm 3 ((e n).val κ.2.1)) : ℚ) : ℝ) := by
            exact_mod_cast padicNorm.nonneg _
          have h2a : (0 : ℝ) ≤ (((padicNorm 2 (Acoef n κ.1)) : ℚ) : ℝ) := by
            exact_mod_cast padicNorm.nonneg _
          have h3a : (0 : ℝ) ≤ (((padicNorm 3 (Acoef n κ.1)) : ℚ) : ℝ) := by
            exact_mod_cast padicNorm.nonneg _
          calc _ = (|((Acoef n κ.1 : ℚ) : ℝ)| * ((((padicNorm 2 (Acoef n κ.1)) : ℚ) : ℝ) *
                (((padicNorm 3 (Acoef n κ.1)) : ℚ) : ℝ))) *
                (|(((e n).val κ.2.1 : ℚ) : ℝ)| * (((padicNorm 2 ((e n).val κ.2.1)) : ℚ) : ℝ) *
                (((padicNorm 3 ((e n).val κ.2.1)) : ℚ) : ℝ)) := by ring
            _ ≤ (Real.exp (CA * L n) * (1 * 1)) * 1 :=
                mul_le_mul (mul_le_mul hAabs (mul_le_mul hA2 hA3 h3a zero_le_one)
                  (by positivity) (Real.exp_pos _).le) hu (by positivity) (by positivity)
            _ = Real.exp (CA * L n) := by ring
      -- assemble
      have hprod_eq : (∏ κ, |((∑ i, Linf κ i * x n i : ℚ) : ℝ)|) *
          ∏ p ∈ ({2, 3} : Finset ℕ), ∏ κ, (((padicNorm p (∑ i, Lp p κ i * x n i)) : ℚ) : ℝ) =
          ∏ κ, (|((x n κ : ℚ) : ℝ)| *
            (((padicNorm 2 (∑ i, B.form2 P M r₁ d V κ i * x n i)) : ℚ) : ℝ) *
            (((padicNorm 3 (x n κ)) : ℚ) : ℝ)) := by
        rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
        simp only [Lp, Linf, if_true, show (3 : ℕ) ≠ 2 by norm_num, if_false, coord_dot]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        ring
      rw [hprod_eq]
      -- product of the per-coordinate bounds
      have hstep1 : ∏ κ, (|((x n κ : ℚ) : ℝ)| *
            (((padicNorm 2 (∑ i, B.form2 P M r₁ d V κ i * x n i)) : ℚ) : ℝ) *
            (((padicNorm 3 (x n κ)) : ℚ) : ℝ)) ≤
          ∏ κ, (Real.exp (CA * L n) * (if piv κ then sv else 1)) :=
        Finset.prod_le_prod₀ (fun κ _ => by
          have : (0 : ℝ) ≤ (((padicNorm 2 (∑ i, B.form2 P M r₁ d V κ i * x n i)) : ℚ) : ℝ) := by
            exact_mod_cast padicNorm.nonneg _
          have : (0 : ℝ) ≤ (((padicNorm 3 (x n κ)) : ℚ) : ℝ) := by
            exact_mod_cast padicNorm.nonneg _
          positivity) fun κ _ => hfac κ
      have hpivcard : V.card ≤ (Finset.univ.filter piv).card := by
        refine Finset.card_le_card_of_injOn
          (fun v => if hv : v + d ∈ B.Low M then ((r₁, ⟨v + d, hv⟩) : ι) else (r₁, ⟨0, B.zero_mem_Low hM0⟩)) ?_ ?_
        · intro v hv
          have hvd : v + d ∈ B.Low M := by
            have hv' := B.mem_Low.mp hv
            refine B.mem_Low.mpr ⟨B.Semi.add_mem hv'.1 hdS, ?_⟩
            rw [map_add]; linarith
          beta_reduce
          rw [dif_pos hvd, Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, rfl, ?_⟩
          simpa using Finset.mem_coe.mp hv
        · intro v hv v' hv' hvv
          have hvd : v + d ∈ B.Low M := by
            have hv1 := B.mem_Low.mp (Finset.mem_coe.mp hv)
            refine B.mem_Low.mpr ⟨B.Semi.add_mem hv1.1 hdS, ?_⟩
            rw [map_add]; linarith
          have hvd' : v' + d ∈ B.Low M := by
            have hv1 := B.mem_Low.mp (Finset.mem_coe.mp hv')
            refine B.mem_Low.mpr ⟨B.Semi.add_mem hv1.1 hdS, ?_⟩
            rw [map_add]; linarith
          have h2 := congrArg (fun κ : ι => κ.2.1) hvv
          simp only [dif_pos hvd, dif_pos hvd'] at h2
          exact add_right_cancel h2
      have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨0, B.zero_mem_Low (by linarith)⟩
      have hcardι : (Fintype.card ι : ℝ) ≤ Fintype.card R * 2 ^ s * V.card := by
        have := B.card_Low_le M
        have h2 : Fintype.card ι = Fintype.card R * (B.Low M).card := by
          rw [Fintype.card_prod, Fintype.card_coe]
        rw [h2]; push_cast
        have : ((B.Low M).card : ℝ) ≤ 2 ^ s * V.card := by exact_mod_cast this
        nlinarith [(Nat.cast_nonneg (Fintype.card R) : (0 : ℝ) ≤ _)]
      have hstep2 : ∏ κ, (Real.exp (CA * L n) * (if piv κ then sv else 1)) ≤ Real.exp (-L n) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const,
          Finset.prod_const_one, mul_one, Finset.card_univ]
        have hpow : sv ^ (Finset.univ.filter piv).card ≤ sv ^ V.card :=
          pow_le_pow_of_le_one hsv0.le hsv1 hpivcard
        have hsvexp : sv = Real.exp (-((M / 4 - 2) * L n) * ℓ) := by
          rw [hsv, Real.rpow_def_of_pos (by norm_num)]; congr 1; rw [hℓ]; ring
        calc Real.exp (CA * L n) ^ Fintype.card ι * sv ^ (Finset.univ.filter piv).card
            ≤ Real.exp (CA * L n) ^ Fintype.card ι * sv ^ V.card :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = Real.exp (Fintype.card ι * (CA * L n) + V.card * (-((M / 4 - 2) * L n) * ℓ)) := by
              rw [hsvexp, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          _ ≤ Real.exp (-L n) := by
              apply Real.exp_le_exp.mpr
              have hkey : (Fintype.card R * 2 ^ s * CA + 1) ≤ (M / 4 - 2) * ℓ := by
                have h4 : ((Fintype.card R : ℝ) * 2 ^ s * CA + 1) / ℓ ≤ M / 4 - 2 := by
                  linarith
                have := (div_le_iff₀ hℓ0).mp h4
                linarith
              have hVr : (1 : ℝ) ≤ V.card := by exact_mod_cast hVpos
              have hA : (Fintype.card ι : ℝ) * CA ≤ Fintype.card R * 2 ^ s * V.card * CA :=
                mul_le_mul_of_nonneg_right hcardι hCA0
              have h5 : (Fintype.card ι : ℝ) * CA + 1 ≤ V.card * ((M / 4 - 2) * ℓ) := by
                nlinarith
              have h6 := mul_le_mul_of_nonneg_right h5 hl
              nlinarith
      -- the height
      have hHbig : Hbig {2, 3} (x n) ≤ Real.exp (Kh * L n) := by
        have hxb : ∀ κ, max 1 |((x n κ : ℚ) : ℝ)| ≤ Real.exp (K1 * L n) ∧
            max 1 (((padicNorm 2 (x n κ)) : ℚ) : ℝ) ≤ Real.exp (K1 * L n) ∧
            max 1 (((padicNorm 3 (x n κ)) : ℚ) : ℝ) ≤ Real.exp (K1 * L n) := by
          intro κ
          obtain ⟨z, hz⟩ := hAint n κ.1
          have hA2 : (((padicNorm 2 (Acoef n κ.1)) : ℚ) : ℝ) ≤ 1 :=
            padicNorm_int_le 2 _ ⟨z, hz⟩
          have hA3 : (((padicNorm 3 (Acoef n κ.1)) : ℚ) : ℝ) ≤ 1 :=
            padicNorm_int_le 3 _ ⟨z, hz⟩
          obtain ⟨e1, e2, e3⟩ := hEn κ.2.1 κ.2.2
          have h1 : (1 : ℝ) ≤ Real.exp (K1 * L n) := Real.one_le_exp (by positivity)
          have hKe1 : Real.exp (Ke * L n) ≤ Real.exp (K1 * L n) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hl)
          refine ⟨max_le h1 ?_, max_le h1 ?_, max_le h1 ?_⟩
          · simp only [hx_def, Rat.cast_mul, abs_mul]
            calc _ ≤ Real.exp (CA * L n) * Real.exp (Ke * L n) :=
                  mul_le_mul (hAn κ.1) e1 (abs_nonneg _) (Real.exp_pos _).le
              _ = Real.exp (K1 * L n) := by rw [← Real.exp_add, hK1def]; ring_nf
          · simp only [hx_def, padicNorm.mul, Rat.cast_mul]
            calc _ ≤ 1 * Real.exp (Ke * L n) :=
                  mul_le_mul hA2 e2 (by exact_mod_cast padicNorm.nonneg _) zero_le_one
              _ ≤ _ := by rw [one_mul]; exact hKe1
          · simp only [hx_def, padicNorm.mul, Rat.cast_mul]
            calc _ ≤ 1 * Real.exp (Ke * L n) :=
                  mul_le_mul hA3 e3 (by exact_mod_cast padicNorm.nonneg _) zero_le_one
              _ ≤ _ := by rw [one_mul]; exact hKe1
        unfold Hbig
        rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
        have p1 : ∏ κ, max 1 |((x n κ : ℚ) : ℝ)| ≤ Real.exp (K1 * L n) ^ Fintype.card ι := by
          rw [← Finset.card_univ, ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun κ _ => (hxb κ).1
        have p2 : ∏ κ, max 1 (((padicNorm 2 (x n κ)) : ℚ) : ℝ) ≤
            Real.exp (K1 * L n) ^ Fintype.card ι := by
          rw [← Finset.card_univ, ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun κ _ => (hxb κ).2.1
        have p3 : ∏ κ, max 1 (((padicNorm 3 (x n κ)) : ℚ) : ℝ) ≤
            Real.exp (K1 * L n) ^ Fintype.card ι := by
          rw [← Finset.card_univ, ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun κ _ => (hxb κ).2.2
        calc _ ≤ Real.exp (K1 * L n) ^ Fintype.card ι *
              (Real.exp (K1 * L n) ^ Fintype.card ι * Real.exp (K1 * L n) ^ Fintype.card ι) :=
              mul_le_mul p1 (mul_le_mul p2 p3 (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = Real.exp (3 * Fintype.card ι * K1 * L n) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp (Kh * L n) := Real.exp_le_exp.mpr (by nlinarith)
      have hH1 : 0 < Hbig {2, 3} (x n) := by unfold Hbig; positivity
      calc _ ≤ Real.exp (-L n) := hstep1.trans hstep2
        _ = (Real.exp (Kh * L n)) ^ (-ε) := by
            rw [← Real.exp_mul]; congr 1; rw [hεdef]; field_simp
        _ ≤ (Hbig {2, 3} (x n)) ^ (-ε) :=
            Real.rpow_le_rpow_of_nonpos hH1 hHbig (by linarith)
  -- pigeonhole over the finitely many hyperplanes
  obtain ⟨l, hlΛ, hfreq⟩ : ∃ l ∈ Λ, ∃ᶠ n in F, ∑ i, l i * x n i = 0 := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ᶠ n in F, ∀ l ∈ Λ, ¬ ∑ i, l i * x n i = 0 :=
      (eventually_all_finset Λ).mpr fun l hl => by
        simpa [Filter.not_frequently] using hcon l hl
    obtain ⟨n, ⟨l, hl, h1⟩, h2⟩ := (hev.and hall).exists
    exact h2 l hl h1
  -- the polynomials Q
  let Q : R → Poly G := fun r =>
    (Finset.univ : Finset {u // u ∈ B.Low M}).toList.map fun u => (u.1, l (r, u))
  have hvalQ : ∀ (e' : Point G) r, value e' (Q r) = ∑ u : {u // u ∈ B.Low M}, l (r, u) * e'.val u.1 := by
    intro e' r
    rw [value_eq_sum, List.map_map]
    exact Finset.sum_map_toList _ _
  have hxsum : ∀ n, ∑ i, l i * x n i = D n * ∑ r, a n r * value (e n) (Q r) := by
    intro n
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hvalQ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hx_def, hAcoef]; ring
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (hΛ0 l hlΛ)
  refine ⟨F ⊓ 𝓟 {n | ∑ i, l i * x n i = 0}, frequently_iff_neBot.mp hfreq, inf_le_left,
    Q, i₀.1, fun r y hy => ?_, fun r y hy => ?_, ?_, ?_⟩
  · simp only [Q, List.mem_map, Finset.mem_toList] at hy
    obtain ⟨u, -, rfl⟩ := hy
    exact (B.mem_Low.mp u.2).1
  · simp only [Q, List.mem_map, Finset.mem_toList] at hy
    obtain ⟨u, -, rfl⟩ := hy
    exact (B.mem_Low.mp u.2).2
  · refine mem_inf_of_right (Filter.mem_principal.mpr fun n hn => ?_)
    have hn' : ∑ i, l i * x n i = 0 := hn
    rw [hxsum] at hn'
    exact (mul_eq_zero.mp hn').resolve_left (hDpos n).ne'
  · have hne := hind (B.Low M) (fun g => if hg : g ∈ B.Low M then l (i₀.1, ⟨g, hg⟩) else 0)
      ⟨i₀.2.1, i₀.2.2, by simpa using hi₀⟩
    refine mem_inf_of_left (hFF (hne.mono fun n hn => ?_))
    rw [hvalQ]
    rw [← Finset.sum_coe_sort (B.Low M)] at hn
    simpa using hn


end System

/-! ### Weight bookkeeping for the new rows -/

omit [DecidableEq G] in
theorem mem_shift {d : G} {v : ℚ} {p : Poly G} {y : G × ℚ} (hy : y ∈ shift d v p) :
    ∃ x ∈ p, y.1 = d + x.1 := by
  simp only [shift, List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, hx, rfl⟩

omit [DecidableEq G] in
theorem mem_pmul {p q : Poly G} {y : G × ℚ} (hy : y ∈ pmul p q) :
    ∃ x ∈ p, ∃ z ∈ q, y.1 = x.1 + z.1 := by
  simp only [pmul, List.mem_flatMap] at hy
  obtain ⟨x, hx, hy⟩ := hy
  obtain ⟨z, hz, h⟩ := mem_shift hy
  exact ⟨x, hx, z, hz, h⟩

omit [DecidableEq G] in
theorem mem_psub {p q : Poly G} {y : G × ℚ} (hy : y ∈ psub p q) : y ∈ p ∨ ∃ z ∈ q, y.1 = z.1 := by
  simp only [psub, List.mem_append] at hy
  rcases hy with h | h
  · exact .inl h
  · obtain ⟨z, hz, e⟩ := mem_shift h
    exact .inr ⟨z, hz, by rw [e, zero_add]⟩

namespace System

variable (B : System A G) [Fintype A]

theorem supported_of_mem {P : Row A G} (hP : ∀ o, InSub B.Semi (P o)) {D : ℝ}
    (hD : ∀ o, ∀ y ∈ P o, B.w y.1 ≤ D) : B.Supported P D := by
  intro o g hg
  obtain ⟨x, hx, rfl⟩ := exists_mem_of_coeff_ne hg
  exact ⟨B.w_nonneg (hP o x hx), hD o x hx⟩

theorem elimRow_weight {R : Type} [DecidableEq R] {P : R → Row A G} {Q : R → Poly G}
    {D M : ℝ} (hP : ∀ r o, InSub B.Semi (P r o)) (hQ : ∀ r, InSub B.Semi (Q r))
    (hD : ∀ r o, ∀ y ∈ P r o, B.w y.1 ≤ D) (hM : ∀ r, ∀ y ∈ Q r, B.w y.1 ≤ M)
    (j : R) (i : {r // r ≠ j}) (o : Option A) :
    ∀ y ∈ elimRow P Q j i o, B.w y.1 ≤ D + M := by
  intro y hy
  rcases mem_psub hy with h | ⟨z, hz, hzy⟩
  · obtain ⟨x, hx, u, hu, e⟩ := mem_pmul h
    rw [e, map_add]; linarith [hM j x hx, hD i o u hu]
  · obtain ⟨x, hx, u, hu, e⟩ := mem_pmul hz
    rw [hzy, e, map_add]; linarith [hM i x hx, hD j o u hu]

/-! ### The explicit stage recursion -/

/-- The truncation `M_t` of one stage: `m` rows of weight `≤ D`, coefficient
log-heights `≤ K·L`, letter weights `≤ Bw`, `s` letters. It dominates
`4 W_t` with `W_t = D + Bw·s^{D+1}`, the letter weights, and the height budget
of `relationStep_explicit`. -/
def stageM (s m D : ℕ) (Bw K : ℝ) : ℝ :=
  max (max (4 * ((D : ℝ) + Bw * ((s ^ (D + 1) : ℕ) : ℝ))) Bw)
    (4 * (2 + ((m : ℝ) * 2 ^ s * (2 * ((m : ℝ) * |K|)) + 1) / Real.log 2))

/-- **The explicit number of packets.** `need s Bw κ m D K` packets suffice to
run the remaining `m` eliminations from a configuration with `m` rows of weight
`≤ D` and coefficient log-heights `≤ K·L`; `κ` is the log-height slope of the
values of fixed polynomials (`ht(Q(z_n)) ≤ exp((κ M + 1) L)` for weights `≤ M`).
Each stage needs `s^{D+1} + D + 1` packets for the window (Case A) and
`⌊M⌋ + 1` for the tail valuation (Case B). -/
def need (s : ℕ) (Bw κ : ℝ) : ℕ → ℕ → ℝ → ℕ
  | 0, _, _ => 1
  | m + 1, D, K =>
    max (max (s ^ (D + 1) + D + 1) (⌊stageM s (m + 1) D Bw K⌋₊ + 1))
      (need s Bw κ m (D + ⌈stageM s (m + 1) D Bw K⌉₊) (K + κ * stageM s (m + 1) D Bw K + 1))

theorem need_succ_ge (s : ℕ) (Bw κ : ℝ) (m D : ℕ) (K : ℝ) :
    s ^ (D + 1) + D + 1 ≤ need s Bw κ (m + 1) D K ∧
    ⌊stageM s (m + 1) D Bw K⌋₊ + 1 ≤ need s Bw κ (m + 1) D K ∧
    need s Bw κ m (D + ⌈stageM s (m + 1) D Bw K⌉₊) (K + κ * stageM s (m + 1) D Bw K + 1) ≤
      need s Bw κ (m + 1) D K := by
  simp only [need]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem one_le_need (s : ℕ) (Bw κ : ℝ) (m D : ℕ) (K : ℝ) : 1 ≤ need s Bw κ m D K := by
  cases m with
  | zero => simp [need]
  | succ m => have := (need_succ_ge s Bw κ m D K).1; omega

/-- **The explicit elimination** (§3 with `H` fixed). Along a filter `F₀`, let the
boundary integers be tracked for `H` packets and pairwise distinct. Suppose a
spanning configuration of `m` rows of weight `≤ D` with coefficient log-heights
`≤ K L` holds on a nontrivial `F ≤ F₀`, and `H ≥ need s Bw κ m D K`. Then
`False`. Each stage either finds a repeated window (Case A, all rows vanish to
weight `W = D + Bw s^{D+1}` against `f^{[H]}`) or runs the relation step with
`M = stageM` (Case B) and removes one row. -/
theorem eliminate_explicit (hsub : SubspaceHyp) {e : ℕ → Point G} {L : ℕ → ℝ}
    {F₀ : Filter ℕ} (pl : Places B e L F₀) (hL : Tendsto L F₀ atTop)
    (hind : ClassIndep e F₀) {Hy : Type} [AddCommGroup Hy] [LinearOrder Hy]
    [IsOrderedAddMonoid Hy] (ρ : G →+ Hy) (hρ : Function.Injective ρ)
    (hcompat : ∀ g h, B.w g < B.w h → ρ g < ρ h)
    {Bw κ : ℝ} (hBw : 0 ≤ Bw) (hz : ∀ a, B.w (B.z a) ≤ Bw) (hκ : 0 ≤ κ)
    (hval : ∀ (Q : Poly G) (M : ℝ), 0 ≤ M → InSub B.Semi Q → (∀ y ∈ Q, B.w y.1 ≤ M) →
      ∀ᶠ n in F₀, ht (value (e n) Q) ≤ Real.exp ((κ * M + 1) * L n))
    {c : ℕ → A → ℚ} {X : ℕ → ℕ → ℕ} {H : ℕ}
    (hx : ∀ᶠ n in F₀, B.Tracks (e n) (c n) (X n) H)
    (hdist : ∀ᶠ n in F₀, ∀ i j, i < j → j ≤ H → X n i ≠ X n j) :
    ∀ (m : ℕ) (R : Type) [Fintype R] [DecidableEq R], Fintype.card R = m →
    ∀ (D : ℕ) (K : ℝ), 0 ≤ K → need (Fintype.card A) Bw κ m D K ≤ H →
    ∀ (P : R → Row A G) (a : ℕ → R → ℚ) (F : Filter ℕ), F.NeBot → F ≤ F₀ →
    (∀ r o, InSub B.Semi (P r o)) → (∀ r o, ∀ y ∈ P r o, B.w y.1 ≤ D) →
    (∀ r, ∀ᶠ n in F, ht (a n r) ≤ Real.exp (K * L n)) →
    (∀ᶠ n in F, Spans P (e n) (a n) (c n) (X n)) → False := by
  intro m
  induction m with
  | zero =>
    intro R _ _ hR D K hK hH P a F hF hFF hP hD ha hy
    have hxF : ∀ᶠ n in F, B.Tracks (e n) (c n) (X n) H := hFF hx
    have hdF : ∀ᶠ n in F, ∀ i j, i < j → j ≤ H → X n i ≠ X n j := hFF hdist
    have h1 : 1 ≤ H := (one_le_need _ _ _ _ _ _).trans hH
    have := hF
    obtain ⟨n, hyn, hxn, hdn⟩ := (hy.and (hxF.and hdF)).exists
    haveI : IsEmpty R := Fintype.card_eq_zero_iff.mp hR
    have hX0 : (X n 0 : ℚ) = 0 := by rw [← hyn.1]; simp
    have hc : c n (B.word 0) = 0 := by
      have := hyn.2 (B.word 0); simp at this; linarith
    have ht0 := hxn 0 (by omega)
    rw [hX0, hc, add_zero] at ht0
    have hne : B.u (B.word 0) * (e n).val (B.z (B.word 0)) ≠ 0 :=
      mul_ne_zero (B.nz _) (Point.val_ne_zero _ _)
    have hX1 : (X n 1 : ℚ) = 0 := by
      rcases mul_eq_zero.mp ht0.symm with h | h
      · exact absurd h hne
      · exact h
    apply hdn 0 1 (by omega) (by omega)
    exact_mod_cast hX0.trans hX1.symm
  | succ m ih =>
    intro R _ _ hR D K hK hH P a F hF hFF hP hD ha hy
    have hxF : ∀ᶠ n in F, B.Tracks (e n) (c n) (X n) H := hFF hx
    have hdF : ∀ᶠ n in F, ∀ i j, i < j → j ≤ H → X n i ≠ X n j := hFF hdist
    set s := Fintype.card A
    set M := stageM s (m + 1) D Bw K with hMdef
    obtain ⟨hHA, hHB, hHn⟩ := need_succ_ge s Bw κ m D K
    set J : ℕ := s ^ (D + 1)
    set Wt : ℝ := (D : ℝ) + Bw * (J : ℝ) with hWt
    have hM4 : 4 * Wt ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hMB : Bw ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hMbig : 4 * (2 + ((m + 1 : ℕ) * 2 ^ s * (2 * (((m + 1 : ℕ) : ℝ) * |K|)) + 1)
        / Real.log 2) ≤ M := le_max_right _ _
    have hWt0 : 0 ≤ Wt := by positivity
    have hM0 : 0 ≤ M := by linarith
    have hsupp : ∀ r, B.Supported (P r) (D : ℝ) := fun r => B.supported_of_mem (hP r) (hD r)
    by_cases hA : ∀ r, B.VanishTo (P r) H Wt
    · -- Case A: a repeated window
      have := hF
      obtain ⟨n, hyn, hxn, hdn⟩ := (hy.and (hxF.and hdF)).exists
      have hJ : Fintype.card A ^ (D + 1) = J := rfl
      have hT : Fintype.card A ^ (D + 1) + D + 1 ≤ H := by rw [hJ]; omega
      have hT' : Fintype.card A ^ (D + 1) ≤ H := by omega
      obtain ⟨i, j, hij, hjJ, heq⟩ := B.window_repeat_explicit hsupp hA hBw hz le_rfl
        hT hyn hxn hT'
      exact hdn i j hij (by omega) heq
    · -- Case B: the relation step with `M`
      push Not at hA
      obtain ⟨r₁, hr₁⟩ := hA
      obtain ⟨g₀, hg₀W, hg₀⟩ := B.exists_low_of_not_vanish hr₁
      have hfl : ⌊B.w g₀⌋₊ + 1 ≤ H := by
        have : ⌊B.w g₀⌋₊ ≤ ⌊M⌋₊ := Nat.floor_le_floor (by linarith)
        have h2 : ⌊M⌋₊ + 1 ≤ H := hHB.trans (le_trans (le_refl _) hH)
        omega
      rw [B.coeff_past_stable (hP r₁) g₀ hfl] at hg₀
      have hsumK : ∑ _r : R, |K| = ((m + 1 : ℕ) : ℝ) * |K| := by
        rw [Finset.sum_const, Finset.card_univ, hR, nsmul_eq_mul]
      obtain ⟨F', hF', hF'F, Q, j, hQ, hQM, hrel, hj⟩ :=
        B.relationStep_explicit hsub pl hL hind ρ hρ hcompat hx R P a F hF hFF hP
          (fun _ => K) ha hy M r₁ g₀ hg₀ (by linarith) (fun b => (hz b).trans hMB)
          (by rw [hsumK, hR]; exact hMbig)
          (Eventually.of_forall fun _ => hHB.trans hH)
      -- the new configuration
      have hcard : Fintype.card {r // r ≠ j} = m := by
        rw [Fintype.card_subtype_compl, hR, Fintype.card_unique]; rfl
      have hLF : ∀ᶠ n in F', 0 ≤ L n :=
        (hF'F.trans hFF) (hL.eventually (eventually_ge_atTop 0))
      have hQh := hval (Q j) M hM0 (hQ j) (hQM j)
      have ha' : ∀ i : {r // r ≠ j}, ∀ᶠ n in F', ht (a n i / value (e n) (Q j)) ≤
          Real.exp ((K + κ * M + 1) * L n) := by
        intro i
        filter_upwards [hF'F (ha i), (hF'F.trans hFF) hQh, hLF] with n h1 h2 hl
        rw [div_eq_mul_inv]
        calc ht (a n i * (value (e n) (Q j))⁻¹) ≤ ht (a n i) * ht (value (e n) (Q j))⁻¹ :=
              ht_mul _ _
          _ ≤ Real.exp (K * L n) * Real.exp ((κ * M + 1) * L n) :=
              mul_le_mul h1 ((ht_inv _).trans h2) (by linarith [one_le_ht (value (e n) (Q j))⁻¹])
                (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; ring_nf
      have hy' : ∀ᶠ n in F', Spans (elimRow P Q j) (e n)
          (fun i => a n i / value (e n) (Q j)) (c n) (X n) := by
        filter_upwards [hF'F hy, hrel, hj] with n hyn hreln hjn
        refine ⟨?_, fun b => ?_⟩
        · rw [elim_sum P Q j (e n) (a n) hreln hjn]; exact hyn.1
        · rw [elim_sum P Q j (e n) (a n) hreln hjn]; exact hyn.2 b
      have hP' : ∀ (i : {r // r ≠ j}) o, InSub B.Semi (elimRow P Q j i o) :=
        fun i o => ((hQ j).pmul (hP i o)).psub ((hQ i).pmul (hP j o))
      have hD' : ∀ (i : {r // r ≠ j}) o, ∀ y ∈ elimRow P Q j i o,
          B.w y.1 ≤ ((D + ⌈M⌉₊ : ℕ) : ℝ) := by
        intro i o y hy
        have := B.elimRow_weight hP hQ (fun r o y hy => hD r o y hy) hQM j i o y hy
        push_cast
        linarith [Nat.le_ceil M]
      exact ih {r // r ≠ j} hcard (D + ⌈M⌉₊) (K + κ * M + 1) (by positivity)
        (hHn.trans hH) (elimRow P Q j) (fun n i => a n i / value (e n) (Q j)) F' hF'
        (hF'F.trans hFF) hP' hD' ha' hy'

end System
end PacketWindow
end
