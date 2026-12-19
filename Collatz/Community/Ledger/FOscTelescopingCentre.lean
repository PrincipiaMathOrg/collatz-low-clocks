import Mathlib

/-!
# F-osc telescoping centre bound

Abstract finite-state algebra (consumer thinking-g a178, n-75698500ea).
For probability vectors `mu, nu` on `Fin n`, row-stochastic kernels `P, Q`,
and `f : Fin n -> Real`, with half-L1 total variation `TV(mu,nu) <= d0` and
row TV `TV(P_i,Q_i) <= eps` for all `i`,

  |mu P^m f - nu Q^m f| <= d0 * osc(Q^m f) + eps * sum_{k<m} osc(Q^k f)

where `osc h = max h - min h`.  Corollary: if `osc(Q^L h) <= rho * osc h`
for all `h` and `0 <= rho < 1`, then
`sum_{k<m} osc(Q^k f) <= L * osc f / (1 - rho)`, uniformly in `m`.

Persistence is NOT established; no census constants are used.
-/

namespace FOscCentre

open Finset

variable {n : ℕ} [NeZero n]

/-- Oscillation of a function on `Fin n`: max minus min. -/
noncomputable def osc (h : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ h -
    Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ h

/-- Expectation of `h` under weights `mu`. -/
def expect (mu : Fin n → ℝ) (h : Fin n → ℝ) : ℝ :=
  ∑ i, mu i * h i

/-- Action of a kernel `K` on functions: `(K h) i = sum_j K i j * h j`. -/
def act (K : Fin n → Fin n → ℝ) (h : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, K i j * h j

/-- Iterated kernel action `K^m h`. -/
def actIter (K : Fin n → Fin n → ℝ) (m : ℕ) (h : Fin n → ℝ) : Fin n → ℝ :=
  (act K)^[m] h

lemma actIter_succ (K : Fin n → Fin n → ℝ) (m : ℕ) (h : Fin n → ℝ) :
    actIter K (m + 1) h = act K (actIter K m h) :=
  Function.iterate_succ_apply' (act K) m h

lemma actIter_succ' (K : Fin n → Fin n → ℝ) (m : ℕ) (h : Fin n → ℝ) :
    actIter K (m + 1) h = actIter K m (act K h) :=
  Function.iterate_succ_apply (act K) m h

lemma osc_nonneg (h : Fin n → ℝ) : 0 ≤ osc h := by
  unfold osc
  have h1 : Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ h ≤ h 0 :=
    Finset.inf'_le h (Finset.mem_univ 0)
  have h2 : h 0 ≤ Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ h :=
    Finset.le_sup' h (Finset.mem_univ 0)
  linarith

lemma sub_le_osc (h : Fin n → ℝ) (i j : Fin n) : h i - h j ≤ osc h := by
  unfold osc
  have h1 : h i ≤ Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ h :=
    Finset.le_sup' h (Finset.mem_univ i)
  have h2 : Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ h ≤ h j :=
    Finset.inf'_le h (Finset.mem_univ j)
  linarith

lemma abs_sub_mid_le (h : Fin n → ℝ) (i : Fin n) :
    |h i - (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ h +
      Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ h) / 2| ≤ osc h / 2 := by
  have h1 : h i ≤ Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ h :=
    Finset.le_sup' h (Finset.mem_univ i)
  have h2 : Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ h ≤ h i :=
    Finset.inf'_le h (Finset.mem_univ i)
  unfold osc
  rw [abs_le]
  constructor <;> linarith

lemma osc_le_of_forall_sub_le {g : Fin n → ℝ} {C : ℝ}
    (hC : ∀ i j, g i - g j ≤ C) : osc g ≤ C := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ g ⟨0, Finset.mem_univ 0⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ g ⟨0, Finset.mem_univ 0⟩
  unfold osc
  have hsup : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ g ≤ g i :=
    Finset.sup'_le _ _ fun b _ => hi b (Finset.mem_univ b)
  have hinf : g j ≤ Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ g :=
    Finset.le_inf' _ _ fun b _ => hj b (Finset.mem_univ b)
  have := hC i j
  linarith

/-- Key weighted lemma: zero-sum weights with `sum |w| <= 2d` pair against
`h` with bound `d * osc h` (shift by the midpoint of the range). -/
lemma abs_sum_mul_le_of_sum_zero {w h : Fin n → ℝ} {d : ℝ}
    (hw : ∑ i, w i = 0) (habs : ∑ i, |w i| ≤ 2 * d) :
    |∑ i, w i * h i| ≤ d * osc h := by
  set c := (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ h +
    Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ h) / 2 with hc
  have hshift : ∑ i, w i * h i = ∑ i, w i * (h i - c) := by
    have hc0 : ∑ i, w i * c = 0 := by
      rw [← Finset.sum_mul, hw, zero_mul]
    have hexp : ∑ i, w i * (h i - c) = ∑ i, w i * h i - ∑ i, w i * c := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_sub]
    rw [hexp, hc0, sub_zero]
  rw [hshift]
  calc |∑ i, w i * (h i - c)|
      ≤ ∑ i, |w i * (h i - c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |w i| * (osc h / 2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_sub_mid_le h i) (abs_nonneg _)
    _ = (∑ i, |w i|) * (osc h / 2) := by rw [Finset.sum_mul]
    _ ≤ (2 * d) * (osc h / 2) := by
        apply mul_le_mul_of_nonneg_right habs
        have := osc_nonneg h
        linarith
    _ = d * osc h := by ring

lemma abs_expect_sub_le {mu nu h : Fin n → ℝ} {d : ℝ}
    (hmu : ∑ i, mu i = 1) (hnu : ∑ i, nu i = 1)
    (hTV : ∑ i, |mu i - nu i| ≤ 2 * d) :
    |expect mu h - expect nu h| ≤ d * osc h := by
  have hsum : ∑ i, (mu i - nu i) = 0 := by
    rw [Finset.sum_sub_distrib, hmu, hnu, sub_self]
  have heq : expect mu h - expect nu h = ∑ i, (mu i - nu i) * h i := by
    unfold expect
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq]
  exact abs_sum_mul_le_of_sum_zero hsum hTV

lemma abs_act_sub_le {P Q : Fin n → Fin n → ℝ} {h : Fin n → ℝ} {eps : ℝ}
    (hP : ∀ i, ∑ j, P i j = 1) (hQ : ∀ i, ∑ j, Q i j = 1)
    (hrow : ∀ i, ∑ j, |P i j - Q i j| ≤ 2 * eps) (i : Fin n) :
    |act P h i - act Q h i| ≤ eps * osc h :=
  abs_expect_sub_le (hP i) (hQ i) (hrow i)

lemma abs_expect_le_of_forall_abs_le {mu h : Fin n → ℝ} {B : ℝ}
    (hmu_nn : ∀ i, 0 ≤ mu i) (hmu : ∑ i, mu i = 1)
    (hB : ∀ i, |h i| ≤ B) : |expect mu h| ≤ B := by
  unfold expect
  calc |∑ i, mu i * h i| ≤ ∑ i, |mu i * h i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, mu i * B := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (hmu_nn i)]
        exact mul_le_mul_of_nonneg_left (hB i) (hmu_nn i)
    _ = B := by rw [← Finset.sum_mul, hmu, one_mul]

lemma abs_act_le_of_forall_abs_le {K : Fin n → Fin n → ℝ} {h : Fin n → ℝ}
    {B : ℝ} (hK_nn : ∀ i j, 0 ≤ K i j) (hK : ∀ i, ∑ j, K i j = 1)
    (hB : ∀ i, |h i| ≤ B) (i : Fin n) : |act K h i| ≤ B :=
  abs_expect_le_of_forall_abs_le (fun j => hK_nn i j) (hK i) hB

lemma abs_actIter_le_of_forall_abs_le {K : Fin n → Fin n → ℝ}
    {h : Fin n → ℝ} {B : ℝ} (hK_nn : ∀ i j, 0 ≤ K i j)
    (hK : ∀ i, ∑ j, K i j = 1) (hB : ∀ i, |h i| ≤ B) :
    ∀ m i, |actIter K m h i| ≤ B := by
  intro m
  induction m with
  | zero => intro i; exact hB i
  | succ m ih =>
      intro i
      rw [actIter_succ]
      exact abs_act_le_of_forall_abs_le hK_nn hK ih i

lemma osc_act_le {Q : Fin n → Fin n → ℝ} {h : Fin n → ℝ}
    (hQ_nn : ∀ i j, 0 ≤ Q i j) (hQ : ∀ i, ∑ j, Q i j = 1) :
    osc (act Q h) ≤ osc h := by
  apply osc_le_of_forall_sub_le
  intro i j
  have hsum : ∑ k, (Q i k - Q j k) = 0 := by
    rw [Finset.sum_sub_distrib, hQ i, hQ j, sub_self]
  have habs : ∑ k, |Q i k - Q j k| ≤ 2 * 1 := by
    calc ∑ k, |Q i k - Q j k| ≤ ∑ k, (Q i k + Q j k) := by
          apply Finset.sum_le_sum
          intro k _
          have := abs_sub (Q i k) (Q j k)
          have h1 := hQ_nn i k
          have h2 := hQ_nn j k
          rw [abs_of_nonneg h1, abs_of_nonneg h2] at this
          exact this
      _ = 2 * 1 := by
          rw [Finset.sum_add_distrib, hQ i, hQ j]; norm_num
  have heq : act Q h i - act Q h j = ∑ k, (Q i k - Q j k) * h k := by
    unfold act
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have := abs_sum_mul_le_of_sum_zero (w := fun k => Q i k - Q j k) (h := h) hsum habs
  rw [← heq] at this
  have := le_trans (le_abs_self _) this
  simpa using this

lemma osc_actIter_le {Q : Fin n → Fin n → ℝ} {h : Fin n → ℝ}
    (hQ_nn : ∀ i j, 0 ≤ Q i j) (hQ : ∀ i, ∑ j, Q i j = 1) :
    ∀ m, osc (actIter Q m h) ≤ osc h := by
  intro m
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
      rw [actIter_succ]
      exact le_trans (osc_act_le hQ_nn hQ) ih

lemma act_sub (K : Fin n → Fin n → ℝ) (g h : Fin n → ℝ) (i : Fin n) :
    act K (g - h) i = act K g i - act K h i := by
  unfold act
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [Pi.sub_apply, mul_sub]

lemma actIter_sub (K : Fin n → Fin n → ℝ) :
    ∀ m (g h : Fin n → ℝ) (i : Fin n),
      actIter K m (g - h) i = actIter K m g i - actIter K m h i := by
  intro m
  induction m with
  | zero => intro g h i; rfl
  | succ m ih =>
      intro g h i
      rw [actIter_succ, actIter_succ, actIter_succ]
      have hfun : actIter K m (g - h) = actIter K m g - actIter K m h := by
        funext j
        rw [ih g h j, Pi.sub_apply]
      rw [hfun, act_sub]

/-- Telescoping identity for the difference of iterated kernels. -/
lemma actIter_sub_eq_sum {P Q : Fin n → Fin n → ℝ} (f : Fin n → ℝ) :
    ∀ m i, actIter P m f i - actIter Q m f i =
      ∑ k ∈ Finset.range m,
        actIter P (m - 1 - k)
          (act P (actIter Q k f) - act Q (actIter Q k f)) i := by
  intro m
  induction m generalizing f with
  | zero => intro i; simp [actIter]
  | succ m ih =>
      intro i
      have hsplit : actIter P m (act P f) i - actIter Q m (act Q f) i =
          (actIter P m (act P f) i - actIter P m (act Q f) i) +
            (actIter P m (act Q f) i - actIter Q m (act Q f) i) := by ring
      rw [actIter_succ', actIter_succ', hsplit, ← actIter_sub P m (act P f) (act Q f) i, ih (act Q f) i]
      rw [Finset.sum_range_succ']
      have h0 : actIter P (m + 1 - 1 - 0)
            (act P (actIter Q 0 f) - act Q (actIter Q 0 f)) i =
          actIter P m (act P f - act Q f) i := by
        simp [actIter]
      rw [h0, add_comm _ (actIter P m (act P f - act Q f) i)]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k < m := Finset.mem_range.mp hk
      have e1 : m + 1 - 1 - (k + 1) = m - 1 - k := by omega
      have e2 : actIter Q (k + 1) f = actIter Q k (act Q f) :=
        actIter_succ' Q k f
      rw [e1, e2]

/-- Main bound: F-osc telescoping centre bound. -/
theorem centre_bound {mu nu : Fin n → ℝ} {P Q : Fin n → Fin n → ℝ}
    {f : Fin n → ℝ} {d0 eps : ℝ}
    (hmu_nn : ∀ i, 0 ≤ mu i) (hmu : ∑ i, mu i = 1)
    (hnu : ∑ i, nu i = 1)
    (hP_nn : ∀ i j, 0 ≤ P i j) (hP : ∀ i, ∑ j, P i j = 1)
    (hQ : ∀ i, ∑ j, Q i j = 1)
    (hTV : ∑ i, |mu i - nu i| ≤ 2 * d0)
    (hrow : ∀ i, ∑ j, |P i j - Q i j| ≤ 2 * eps)
    (m : ℕ) :
    |expect mu (actIter P m f) - expect nu (actIter Q m f)| ≤
      d0 * osc (actIter Q m f) +
        eps * ∑ k ∈ Finset.range m, osc (actIter Q k f) := by
  have heps : 0 ≤ eps := by
    have h := hrow 0
    have hnn : 0 ≤ ∑ j, |P 0 j - Q 0 j| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  have hdecomp : expect mu (actIter P m f) - expect nu (actIter Q m f) =
      (expect mu (actIter P m f) - expect mu (actIter Q m f)) +
        (expect mu (actIter Q m f) - expect nu (actIter Q m f)) := by ring
  have hsecond : |expect mu (actIter Q m f) - expect nu (actIter Q m f)| ≤
      d0 * osc (actIter Q m f) :=
    abs_expect_sub_le hmu hnu hTV
  have hfirst : |expect mu (actIter P m f) - expect mu (actIter Q m f)| ≤
      eps * ∑ k ∈ Finset.range m, osc (actIter Q k f) := by
    have hsum_eq : expect mu (actIter P m f) - expect mu (actIter Q m f) =
        ∑ k ∈ Finset.range m,
          expect mu (actIter P (m - 1 - k)
            (act P (actIter Q k f) - act Q (actIter Q k f))) := by
      unfold expect
      rw [← Finset.sum_sub_distrib, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_sub, actIter_sub_eq_sum f m i, Finset.mul_sum]
    rw [hsum_eq]
    calc |∑ k ∈ Finset.range m,
            expect mu (actIter P (m - 1 - k)
              (act P (actIter Q k f) - act Q (actIter Q k f)))|
        ≤ ∑ k ∈ Finset.range m,
            |expect mu (actIter P (m - 1 - k)
              (act P (actIter Q k f) - act Q (actIter Q k f)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range m, eps * osc (actIter Q k f) := by
          apply Finset.sum_le_sum
          intro k _
          apply abs_expect_le_of_forall_abs_le hmu_nn hmu
          intro i
          apply abs_actIter_le_of_forall_abs_le hP_nn hP _ (m - 1 - k) i
          intro j
          rw [Pi.sub_apply]
          exact abs_act_sub_le hP hQ hrow j
      _ = eps * ∑ k ∈ Finset.range m, osc (actIter Q k f) := by
          rw [Finset.mul_sum]
  rw [hdecomp]
  exact le_trans (abs_add_le _ _) (add_le_add hfirst hsecond) |>.trans_eq (by ring)

/-- Shift-telescoping: `sum_{k<m} (a k - a (k+L)) <= sum_{r<L} a r`. -/
lemma sum_sub_shift_le {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (L m : ℕ) :
    ∑ k ∈ Finset.range m, (a k - a (k + L)) ≤
      ∑ r ∈ Finset.range L, a r := by
  set B : ℕ → ℕ → ℝ := fun L t => ∑ r ∈ Finset.range L, a (t + r) with hB
  have hBsucc : ∀ L t, B L (t + 1) = B L t - a t + a (t + L) := by
    intro L
    induction L with
    | zero => intro t; simp [hB]
    | succ L ih =>
        intro t
        have e1 : B (L + 1) (t + 1) = B L (t + 1) + a (t + 1 + L) := by
          simp [hB, Finset.sum_range_succ]
        have e2 : B (L + 1) t = B L t + a (t + L) := by
          simp [hB, Finset.sum_range_succ]
        rw [e1, e2, ih t]
        have e3 : t + 1 + L = t + (L + 1) := by omega
        rw [e3]
        ring
  have htele : ∑ k ∈ Finset.range m, (a k - a (k + L)) = B L 0 - B L m := by
    have hterm : ∀ k, a k - a (k + L) = B L k - B L (k + 1) := by
      intro k
      rw [hBsucc L k]
      ring
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    exact Finset.sum_range_sub' (B L) m
  rw [htele]
  have hBm : 0 ≤ B L m :=
    Finset.sum_nonneg fun r _ => ha (m + r)
  have hB0 : B L 0 = ∑ r ∈ Finset.range L, a r := by
    simp [hB]
  linarith

/-- Corollary: uniform-in-`m` bound on the oscillation sum under
`L`-step contraction by `rho < 1`. -/
theorem osc_sum_le {Q : Fin n → Fin n → ℝ} {f : Fin n → ℝ}
    {rho : ℝ} {L : ℕ}
    (hQ_nn : ∀ i j, 0 ≤ Q i j) (hQ : ∀ i, ∑ j, Q i j = 1)
    (hrho : rho < 1)
    (hcontract : ∀ h, osc (actIter Q L h) ≤ rho * osc h)
    (m : ℕ) :
    ∑ k ∈ Finset.range m, osc (actIter Q k f) ≤
      L * osc f / (1 - rho) := by
  set a : ℕ → ℝ := fun k => osc (actIter Q k f) with ha
  have ha_nn : ∀ k, 0 ≤ a k := fun k => osc_nonneg _
  have hstep : ∀ k, a (k + L) ≤ rho * a k := by
    intro k
    have e : actIter Q (k + L) f = actIter Q L (actIter Q k f) := by
      unfold actIter
      rw [add_comm k L, Function.iterate_add_apply]
    simp only [ha]
    rw [e]
    exact hcontract _
  have hkey : (1 - rho) * ∑ k ∈ Finset.range m, a k ≤
      ∑ r ∈ Finset.range L, a r := by
    calc (1 - rho) * ∑ k ∈ Finset.range m, a k
        = ∑ k ∈ Finset.range m, (a k - rho * a k) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ ≤ ∑ k ∈ Finset.range m, (a k - a (k + L)) := by
          apply Finset.sum_le_sum
          intro k _
          have := hstep k
          linarith
      _ ≤ ∑ r ∈ Finset.range L, a r := sum_sub_shift_le ha_nn L m
  have hblock : ∑ r ∈ Finset.range L, a r ≤ L * osc f := by
    calc ∑ r ∈ Finset.range L, a r
        ≤ ∑ _r ∈ Finset.range L, osc f := by
          apply Finset.sum_le_sum
          intro r _
          exact osc_actIter_le hQ_nn hQ r
      _ = L * osc f := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpos : 0 < 1 - rho := by linarith
  rw [le_div_iff₀ hpos]
  calc (∑ k ∈ Finset.range m, a k) * (1 - rho)
      = (1 - rho) * ∑ k ∈ Finset.range m, a k := by ring
    _ ≤ L * osc f := le_trans hkey hblock

end FOscCentre
