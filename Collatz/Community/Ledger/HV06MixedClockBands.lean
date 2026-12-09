import Collatz.Community.Ledger.HV06SeparatedClockBatches

/-! Actual-word defect bounds, local excess-clock obstruction, scarce edits in a long first-crossing band, and joint subsequence extraction for the all-constant HV06 argument. -/

namespace CollatzConjecture.BridgeSubspace

open Filter

private theorem val_pow_mul (p : ℤ) (t : ℕ) {x : ℤ} (hp : p ≠ 0) (hx : x ≠ 0) :
    padicValInt 3 (p^t * x) = t * padicValInt 3 p + padicValInt 3 x := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, padicValInt.mul hp (mul_ne_zero (pow_ne_zero _ hp) hx), ih, Nat.succ_mul]
    omega

/-- The clock exponent at the input and then at each chronological defect. -/
def Batch.baseOdds {k : ℕ} (b : Batch k) : Fin (k+1) → ℕ :=
  Fin.cases b.J b.remainingOdds

/-- The true valuation contribution of an input or bridge coefficient. -/
noncomputable def Batch.coeffVal {k : ℕ} (b : Batch k) : Fin (k+1) → ℕ :=
  Fin.cases (padicValInt 3 b.input) (fun i => padicValInt 3 (b.coeff i))

theorem Batch.point_val_eq {k : ℕ} (b : Batch k) (hi : b.input ≠ 0)
    (hc : ∀ i, b.coeff i ≠ 0) (i : Fin (k+1)) :
    padicValInt 3 (b.point i) = b.baseOdds i + b.coeffVal i := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : padicValInt 3 (3:ℤ) = 1 := padicValInt_self (p := 3)
  have h2 : padicValInt 3 (2:ℤ) = 0 := padicValInt.eq_zero_of_not_dvd (by decide)
  cases i using Fin.cases with
  | zero =>
    simpa [Batch.point,Batch.baseOdds,Batch.coeffVal,h3] using val_pow_mul 3 b.J (by decide) hi
  | succ i =>
    have hi' : (3:ℤ)^(b.remainingOdds i)*b.coeff i ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by decide)) (hc i)
    simp only [Batch.point,Batch.baseOdds,Batch.coeffVal,Fin.cases_succ,mul_assoc]
    rw [val_pow_mul 2 _ (by decide) hi', val_pow_mul 3 _ (by decide) (hc i)]
    simp [h2,h3]

/-- It suffices to compare each consecutive gap in the suffix odd counts
with the later coefficient's ternary valuation. No bound on the input
difference's ternary valuation is required. -/
theorem Batch.gaps_of_adjacent {k : ℕ} (b : Batch k) (hi : b.input ≠ 0)
    (hc : ∀ i, b.coeff i ≠ 0) (B : ℕ)
    (hgap : ∀ i : Fin k, b.remainingOdds i + padicValInt 3 (b.coeff i) + B <
      b.baseOdds i.castSucc) :
    ∀ i j : Fin (k+1), i < j →
      padicValInt 3 (b.point j) + B < padicValInt 3 (b.point i) := by
  have hadj (i : Fin k) : padicValInt 3 (b.point i.succ) + B <
      padicValInt 3 (b.point i.castSucc) := by
    rw [b.point_val_eq hi hc, b.point_val_eq hi hc]
    simpa [Batch.baseOdds,Batch.coeffVal] using (hgap i).trans_le
      (Nat.le_add_right (b.baseOdds i.castSucc) (b.coeffVal i.castSucc))
  have hanti : Antitone (fun i => padicValInt 3 (b.point i)) :=
    Fin.antitone_iff_succ_le.mpr (fun i => by have h := hadj i; omega)
  intro i j hij
  cases j using Fin.cases with
  | zero => exact (Fin.not_lt_zero i hij).elim
  | succ j =>
    have hij' : i ≤ j.castSucc := by
      apply Fin.le_iff_val_le_val.mpr
      simpa only [Fin.val_castSucc] using
        (Nat.lt_succ_iff.mp (show i.val < j.val+1 from hij))
    exact (hadj j).trans_le (hanti hij')

/-- Bounding the coefficient valuation by the logarithm of its absolute
value turns the adjacent margins into the full cofinal separation hypothesis
for the Subspace Theorem argument. -/
theorem eventually_gaps_of_coeff_sizes {k : ℕ} (b : ℕ → Batch k)
    (hi : ∀ᶠ n in atTop, (b n).input ≠ 0 ∧ ∀ i, (b n).coeff i ≠ 0)
    (hgap : ∀ B : ℕ, ∀ᶠ n in atTop, ∀ i : Fin k,
      (b n).remainingOdds i + Nat.log 3 ((b n).coeff i).natAbs + B < (b n).baseOdds i.castSucc) :
    ∀ B : ℕ, ∀ᶠ n in atTop, ∀ i j : Fin (k+1), i < j →
      padicValInt 3 ((b n).point j) + B < padicValInt 3 ((b n).point i) := by
  intro B
  filter_upwards [hi, hgap B] with n h hn
  apply (b n).gaps_of_adjacent h.1 h.2 B
  intro i
  have hc : padicValInt 3 ((b n).coeff i) ≤ Nat.log 3 ((b n).coeff i).natAbs :=
    multiplicity_le_nat_log _
  have hh := hn i
  omega

/-- A positive normalized gap and a sublinear coefficient logarithm
imply the required absolute gap for every fixed margin. -/
theorem eventually_gaps_of_positive_normalized_spacing {k : ℕ} (b : ℕ → Batch k)
    (H : ℕ → ℝ) (hH : Tendsto H atTop atTop) {δ : ℝ} (hδ : 0 < δ)
    (hi : ∀ᶠ n in atTop, (b n).input ≠ 0 ∧ ∀ i, (b n).coeff i ≠ 0)
    (hs : ∀ᶠ n in atTop, ∀ i : Fin k,
      ((b n).remainingOdds i : ℝ) + δ * H n ≤ ((b n).baseOdds i.castSucc : ℝ))
    (hc : ∀ᶠ n in atTop, ∀ i : Fin k,
      (Nat.log 3 ((b n).coeff i).natAbs : ℝ) ≤ (δ / 2) * H n) :
    ∀ B : ℕ, ∀ᶠ n in atTop, ∀ i j : Fin (k+1), i < j →
      padicValInt 3 ((b n).point j) + B < padicValInt 3 ((b n).point i) := by
  apply eventually_gaps_of_coeff_sizes b hi
  intro B
  have hδ2 : 0 < δ / 2 := by linarith
  filter_upwards [hs, hc, (tendsto_atTop.mp hH) (((B:ℝ)+1) / (δ/2))] with n hn hm hcut i
  have hh := (div_le_iff₀ hδ2).mp hcut
  have h1 := hn i
  have h2 := hm i
  exact_mod_cast (by linarith only [hh,h1,h2] :
    ((b n).remainingOdds i : ℝ) + (Nat.log 3 ((b n).coeff i).natAbs : ℝ) + (B:ℝ) <
      ((b n).baseOdds i.castSucc : ℝ))

theorem Batch.point_ne_zero {k : ℕ} (b : Batch k) (hi : b.input ≠ 0)
    (hc : ∀ i, b.coeff i ≠ 0) (i : Fin (k+1)) : b.point i ≠ 0 := by
  cases i using Fin.cases with
  | zero => exact mul_ne_zero (pow_ne_zero _ (by decide)) hi
  | succ j => exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide))
      (pow_ne_zero _ (by decide))) (hc j)

end CollatzConjecture.BridgeSubspace

namespace CollatzConjecture.BridgeSubspace

open Filter

/-- Every actual equal-slope short word pair has a ternary coefficient
logarithm bounded by twice its clock, even with arbitrary odd counts. -/
theorem log_short_bridge_le (u v : List ℕ) (hs : u.sum = v.sum)
    (hj : u.length = v.length) (hu : u.length ≤ u.sum) :
    Nat.log 3 ((wordNumerator u : ℤ) - wordNumerator v).natAbs ≤ 2*u.sum := by
  have hb := EqualSlopeDefect.signed_defect_le_six_pow u v hs hj hu
  have hn : ((wordNumerator u : ℤ) - wordNumerator v).natAbs ≤ (6:ℕ)^u.sum := by
    exact_mod_cast (show ((((wordNumerator u : ℤ) - wordNumerator v).natAbs:ℕ):ℤ) ≤ (6:ℤ)^u.sum by
      simpa only [Int.natCast_natAbs] using hb)
  have hpow : (6:ℕ)^u.sum ≤ 3^(2*u.sum) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact (Nat.log_monotone (b:=3) (hn.trans hpow)).trans_eq (Nat.log_pow (by decide) _)

/-- For coefficients provided by actual short word pairs, linear odd-count
spacing and sublinear clock duration imply chronological hyperplane escape. -/
theorem eventually_gaps_of_short_bridge_words {k : ℕ} (b : ℕ → Batch k)
    (u v : ℕ → Fin k → List ℕ) (H : ℕ → ℝ) (hH : Tendsto H atTop atTop)
    {δ : ℝ} (hδ : 0 < δ)
    (hi : ∀ᶠ n in atTop, (b n).input ≠ 0 ∧ ∀ i, (b n).coeff i ≠ 0)
    (hs : ∀ᶠ n in atTop, ∀ i : Fin k,
      ((b n).remainingOdds i : ℝ) + δ * H n ≤ ((b n).baseOdds i.castSucc : ℝ))
    (hw : ∀ᶠ n in atTop, ∀ i : Fin k, (u n i).sum = (v n i).sum ∧
      (u n i).length = (v n i).length ∧ (u n i).length ≤ (u n i).sum ∧
      (b n).coeff i = (wordNumerator (u n i) : ℤ) - wordNumerator (v n i) ∧
      ((u n i).sum : ℝ) ≤ (δ / 4) * H n) :
    ∀ B : ℕ, ∀ᶠ n in atTop, ∀ i j : Fin (k+1), i < j →
      padicValInt 3 ((b n).point j) + B < padicValInt 3 ((b n).point i) := by
  apply eventually_gaps_of_positive_normalized_spacing b H hH hδ hi hs
  filter_upwards [hw] with n hn i
  obtain ⟨h1,h2,h3,h4,h5⟩ := hn i
  rw [h4]
  have h := log_short_bridge_le (u n i) (v n i) h1 h2 h3
  have h' : (Nat.log 3 ((wordNumerator (u n i) : ℤ) - wordNumerator (v n i)).natAbs : ℝ) ≤
      2 * ((u n i).sum : ℝ) := by exact_mod_cast h
  linarith

end CollatzConjecture.BridgeSubspace

namespace CollatzConjecture.BridgeSubspace

open Filter

private theorem real_natAbs (a : ℤ) : (a.natAbs : ℝ) = |(a:ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem exp_clock (p : ℝ) (hp : 0 < p) (t : ℕ) :
    Real.exp ((t:ℝ)*Real.log p) = p^t := by
  rw [Real.exp_nat_mul,Real.exp_log hp]

private theorem log_three_bound {z : ℤ} (hz : z ≠ 0) {r : ℝ}
    (h : |(z:ℝ)| ≤ Real.exp (r*Real.log 3)) : (Nat.log 3 z.natAbs:ℝ) ≤ r := by
  have ha : (3:ℝ) ^ Nat.log 3 z.natAbs ≤ (z.natAbs:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 3 (Int.natAbs_ne_zero.mpr hz)
  rw [real_natAbs] at ha
  rw [← exp_clock 3 (by norm_num) _] at ha
  have hb := Real.exp_le_exp.mp (ha.trans h)
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < Real.log 3)).mp hb

/-- The sup-norm height of the batch vector follows from its explicit
coordinates when the two exponents and the coefficient sizes are bounded. -/
theorem Batch.height_le_of_clock {k : ℕ} (b : Batch k) {H A : ℝ}
    (ht : (b.T:ℝ) ≤ A * H) (hj : b.J ≤ b.T)
    (hx : |(b.input:ℝ)| ≤ Real.exp H)
    (he : ∀ i, b.time i ≤ b.T ∧ b.remainingOdds i ≤ b.T ∧ |(b.coeff i:ℝ)| ≤ Real.exp H) :
    (height b.point:ℝ) ≤ Real.exp ((A*(Real.log 2+Real.log 3)+1)*H) := by
  have h2 : 0 ≤ Real.log 2 := by positivity
  have h3 : 0 ≤ Real.log 3 := by positivity
  have ht0 : 0 ≤ A*H := (Nat.cast_nonneg _).trans ht
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
    (fun i => (b.point i).natAbs)
  rw [height,hi,real_natAbs]
  cases i using Fin.cases with
  | zero =>
    change |(((3:ℤ)^b.J * b.input : ℤ):ℝ)| ≤ _
    push_cast
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 3^b.J)]
    have hj' : (b.J:ℝ) ≤ A*H := (by exact_mod_cast hj : (b.J:ℝ) ≤ b.T).trans ht
    have hpow := mul_le_mul_of_nonneg_right hj' h3
    have hpos := mul_nonneg ht0 h2
    calc
      _ ≤ 3^b.J * Real.exp H := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = Real.exp ((b.J:ℝ)*Real.log 3 + H) := by rw [Real.exp_add,exp_clock 3 (by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hpow,hpos])
  | succ i =>
    change |(((2:ℤ)^b.time i * 3^b.remainingOdds i * b.coeff i : ℤ):ℝ)| ≤ _
    push_cast
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^b.time i),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 3^b.remainingOdds i)]
    obtain ⟨hti,hsi,hc⟩ := he i
    have ht' : (b.time i:ℝ) ≤ A*H := (by exact_mod_cast hti : (b.time i:ℝ) ≤ b.T).trans ht
    have hs' : (b.remainingOdds i:ℝ) ≤ A*H :=
      (by exact_mod_cast hsi : (b.remainingOdds i:ℝ) ≤ b.T).trans ht
    have hpow2 := mul_le_mul_of_nonneg_right ht' h2
    have hpow3 := mul_le_mul_of_nonneg_right hs' h3
    calc
      _ ≤ 2^b.time i * 3^b.remainingOdds i * Real.exp H :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = Real.exp ((b.time i:ℝ)*Real.log 2 + (b.remainingOdds i:ℝ)*Real.log 3 + H) := by
        rw [Real.exp_add,Real.exp_add,exp_clock 2 (by norm_num),exp_clock 3 (by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hpow2,hpow3])

/-- A subexponential coefficient bound charged across a fixed number of
coordinates converts the excess clock into an exponentially small product. -/
theorem Batch.budget_le_of_excess_clock {k : ℕ} (b : Batch k) {H ε η : ℝ}
    (hH : 0 ≤ H) (ht : (1+ε)*H ≤ (b.T:ℝ)*Real.log 2)
    (hη : (k:ℝ)*η ≤ ε/2) (hx : |(b.input:ℝ)| ≤ Real.exp H)
    (hc : ∀ i, |(b.coeff i:ℝ)| ≤ Real.exp (η*H)) :
    b.budget ≤ Real.exp (-(ε/2*H)) := by
  have hw : (∏ i, |(b.coeff i:ℝ)|) ≤ Real.exp ((k:ℝ)*(η*H)) := by
    have hh := Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => abs_nonneg (b.coeff i:ℝ))
      (fun i _ => hc i)
    simpa [Real.exp_nat_mul] using hh
  have hηH := mul_le_mul_of_nonneg_right hη hH
  calc
    b.budget ≤ Real.exp H / 2^b.T * Real.exp ((k:ℝ)*(η*H)) := by
      exact mul_le_mul (div_le_div_of_nonneg_right hx (by positivity)) hw
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    _ = Real.exp (H - (b.T:ℝ)*Real.log 2 + (k:ℝ)*(η*H)) := by
      rw [Real.exp_add,Real.exp_sub,exp_clock 2 (by norm_num)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [ht,hηH])

/-- No fixed-dimensional sequence of integer batches can have simultaneously
a positive fractional excess of its shortcut clock above the input height,
subexponential defect coefficients, and positive gaps of successive suffix
odd counts. All hypotheses here are on the integer batch data and its scale.
The external p-adic Subspace Theorem remains an explicit input. -/
theorem no_typical_excess_batches (hST : ∀ k : ℕ, 0 < k → SubspaceInput k)
    {k : ℕ} (b : ℕ → Batch k) (H : ℕ → ℝ) (hH : Tendsto H atTop atTop)
    {A ε δ : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hδ : 0 < δ)
    (hn : ∀ᶠ n in atTop, (b n).input ≠ 0 ∧ ∀ i, (b n).coeff i ≠ 0)
    (hx : ∀ᶠ n in atTop, |((b n).input:ℝ)| ≤ Real.exp (H n))
    (hclock : ∀ᶠ n in atTop, (1+ε)*H n ≤ ((b n).T:ℝ)*Real.log 2 ∧
      ((b n).T:ℝ) ≤ A*H n ∧ (b n).J ≤ (b n).T ∧
      ∀ i, (b n).time i ≤ (b n).T ∧ (b n).remainingOdds i ≤ (b n).T)
    (hc : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i, |((b n).coeff i:ℝ)| ≤ Real.exp (η*H n))
    (hgap : ∀ᶠ n in atTop, ∀ i : Fin k,
      ((b n).remainingOdds i:ℝ) + δ*H n ≤ ((b n).baseOdds i.castSucc:ℝ)) : False := by
  have hp : ∀ᶠ n in atTop, 0 < H n := hH.eventually_gt_atTop 0
  let η := ε/(2*((k:ℝ)+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : (k:ℝ)*η ≤ ε/2 := by
    dsimp [η]
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    nlinarith
  apply no_long_batches_all_dimensions hST b H (α:=ε/2)
    (β:=A*(Real.log 2+Real.log 3)+1) (by positivity) (by positivity) hp
  · filter_upwards [hn] with n h
    exact (b n).point_ne_zero h.1 h.2
  · filter_upwards [hclock,hx,hc 1 (by norm_num)] with n he hinput hcoeff
    apply (b n).height_le_of_clock he.2.1 he.2.2.1 hinput
    intro i
    exact ⟨(he.2.2.2 i).1,(he.2.2.2 i).2,by simpa using hcoeff i⟩
  · filter_upwards [hp,hclock,hx,hc η hη] with n hpos he hinput hcoeff
    exact (b n).budget_le_of_excess_clock hpos.le he.1 hη' hinput hcoeff
  · apply eventually_gaps_of_positive_normalized_spacing b H hH hδ hn hgap
    filter_upwards [hn,hc ((δ/2)*Real.log 3) (by positivity)] with n h hcoeff i
    apply log_three_bound (h.2 i)
    convert hcoeff i using 2
    ring

end CollatzConjecture.BridgeSubspace

namespace CollatzConjecture.MixedScaleExtraction

open Filter Topology

/-- From a sequence of batches with a fixed number of slots, select one subsequence
on which the macroscopic runs have a common positive lower bound and the total
normalized length of every other run tends to zero. The macroscopic runs retain
the entire limiting duration, including the original lower bound. -/
theorem normalized_run_extraction {q : ℕ} (x : ℕ → Fin q → ℝ) {M c : ℝ}
    (hb : ∀ n i, 0 ≤ x n i ∧ x n i ≤ M)
    (hc : 0 < c) (hl : ∀ n, c ≤ ∑ i, x n i) :
    ∃ (φ : ℕ → ℕ) (a : Fin q → ℝ) (s : Finset (Fin q)) (δ : ℝ),
      StrictMono φ ∧ s.Nonempty ∧ 0 < δ ∧
      (∀ i, Tendsto (fun n => x (φ n) i) atTop (𝓝 (a i))) ∧
      (∀ i, i ∈ s ↔ 0 < a i) ∧
      (∀ᶠ n in atTop, ∀ i ∈ s, δ ≤ x (φ n) i) ∧
      Tendsto (fun n => ∑ i ∈ sᶜ, x (φ n) i) atTop (𝓝 0) ∧
      c ≤ ∑ i ∈ s, a i := by
  classical
  let low : Fin q → ℝ := fun _ => 0
  let high : Fin q → ℝ := fun _ => M
  have hbox (n : ℕ) : x n ∈ Set.Icc low high :=
    ⟨fun i => (hb n i).1, fun i => (hb n i).2⟩
  obtain ⟨a,ham,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq hbox
  have hcoord (i : Fin q) : Tendsto (fun n => x (φ n) i) atTop (𝓝 (a i)) :=
    tendsto_pi_nhds.mp ha i
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hcoord i)
  have hac : c ≤ ∑ i, a i := ge_of_tendsto hsum (Eventually.of_forall fun n => hl (φ n))
  let s := Finset.univ.filter (fun i => 0 < a i)
  have hs (i : Fin q) : i ∈ s ↔ 0 < a i := by simp [s]
  have hzero {i : Fin q} (hi : i ∉ s) : a i = 0 := by
    have hlo : 0 ≤ a i := ham.1 i
    have hhi : ¬ 0 < a i := fun h => hi ((hs i).2 h)
    linarith
  have hsum_eq : (∑ i ∈ s, a i) = ∑ i, a i :=
    Finset.sum_subset (Finset.subset_univ s) fun i _ h => hzero h
  have hsm : s.Nonempty := by
    by_contra! he
    rw [he] at hsum_eq
    simp only [Finset.sum_empty] at hsum_eq
    linarith
  let δ := s.inf' hsm a / 2
  have hinf : 0 < s.inf' hsm a := (Finset.lt_inf'_iff hsm).2 fun i hi => (hs i).1 hi
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hret : ∀ᶠ n in atTop, ∀ i ∈ s, δ ≤ x (φ n) i := by
    apply (Filter.eventually_all_finset s).2
    intro i hi
    have hmin := Finset.inf'_le a hi
    have hlt : δ < a i := by dsimp [δ]; linarith
    exact ((hcoord i).eventually_const_lt hlt).mono fun _ h => h.le
  have hdiscard : Tendsto (fun n => ∑ i ∈ sᶜ, x (φ n) i) atTop (𝓝 0) := by
    have he : (∑ i ∈ sᶜ, a i) = 0 := Finset.sum_eq_zero fun i hi => hzero (Finset.mem_compl.mp hi)
    simpa only [he] using tendsto_finsetSum sᶜ (fun i _ => hcoord i)
  exact ⟨φ,a,s,δ,hφ,hsm,hd,hcoord,hs,hret,hdiscard,hsum_eq.symm ▸ hac⟩

end CollatzConjecture.MixedScaleExtraction

namespace CollatzConjecture.MixedBandWitness

open Filter Topology

/-- A common bound on all intervening first- or second-clock pieces after
keeping a set of runs. Actual paid durations can be summed over the entire
band, since they are nonnegative. All lengths here are divided by the band
entry budget. -/
def omitted {q : ℕ} (x : ℕ → Fin q → ℝ) (e : ℕ → ℝ)
    (keep : Finset (Fin q)) (n : ℕ) : ℝ :=
  e n + ∑ i ∈ keepᶜ, x n i

/-- A positive fraction of the mass in this statement means a fraction of
normalized clock length. Paired physical mass is controlled separately by
the two marginal estimates. For every fixed relative witness threshold, the
entire omitted duration is eventually below that threshold times *each*
retained run, while the retained duration still exceeds the fixed-block cap. -/
theorem extract_relative_witness_band {q : ℕ} (x : ℕ → Fin q → ℝ)
    (paid : ℕ → ℝ) {M c boundary ratio : ℝ}
    (hx : ∀ n i, 0 ≤ x n i ∧ x n i ≤ M)
    (hbound : 0 < boundary) (hgap : boundary < c)
    (hl : ∀ n, c ≤ ∑ i, x n i)
    (hp : Tendsto paid atTop (𝓝 0)) (hr : 0 < ratio) :
    ∃ (φ : ℕ → ℕ) (s : Finset (Fin q)) (δ : ℝ),
      StrictMono φ ∧ s.Nonempty ∧ 0 < δ ∧
      Tendsto (fun n => omitted x paid s (φ n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, boundary < ∑ i ∈ s, x (φ n) i ∧
        ∀ i ∈ s, δ ≤ x (φ n) i ∧ omitted x paid s (φ n) < ratio * x (φ n) i := by
  classical
  obtain ⟨φ,a,s,δ,hφ,hs,hδ,hcoord,_,hkeep,hdrop,ht⟩ :=
    MixedScaleExtraction.normalized_run_extraction x hx (lt_trans hbound hgap) hl
  have hp' : Tendsto (fun n => paid (φ n)) atTop (𝓝 0) := hp.comp hφ.tendsto_atTop
  have ho : Tendsto (fun n => omitted x paid s (φ n)) atTop (𝓝 0) := by
    simpa [omitted] using hp'.add hdrop
  have hsum := tendsto_finsetSum s (fun i _ => hcoord i)
  have hb : boundary < ∑ i ∈ s, a i := hgap.trans_le ht
  have her := ho.eventually_lt_const (mul_pos hr hδ)
  refine ⟨φ,s,δ,hφ,hs,hδ,ho,?_⟩
  filter_upwards [hsum.eventually_const_lt hb, hkeep, her] with n hn hk he
  exact ⟨hn,fun i hi => ⟨hk i hi,he.trans_le (mul_le_mul_of_nonneg_left (hk i hi) hr.le)⟩⟩

/-- Disjoint column bands whose total edit count is at most `Q * number`
contain a band with at most Q paid columns. -/
theorem sparse_band {k Q : ℕ} (hk : 0 < k) (edits : Fin k → ℕ)
    (h : ∑ i, edits i ≤ k * Q) : ∃ i, edits i ≤ Q := by
  by_contra! hh
  have he : (∑ _ : Fin k, (Q+1)) ≤ ∑ i, edits i := by
    apply Finset.sum_le_sum
    intro i _
    exact Nat.succ_le_of_lt (hh i)
  simp [Nat.mul_add] at he
  omega

/-- In any band for which these (overshoot-inclusive) estimates hold, even
the weaker duration bounds [2.2b,2.7b] follow. -/
theorem duration_of_half_drop {b S loss e : ℝ} (hb : 0 < b)
    (he : e ≤ b/1000)
    (hcrosslo : b/2 - e ≤ loss) (hcrosshi : loss ≤ b/2 + e)
    (hlo : (19/100)*S-e ≤ loss) (hhi : loss ≤ (224/1000)*S+e) :
    (22/10)*b < S ∧ S < (27/10)*b := by
  constructor <;> linarith

end CollatzConjecture.MixedBandWitness

namespace CollatzConjecture.MixedGeometricBands

open Classical

/-- The first completed alignment column at or below the given residual level. -/
noncomputable def firstBelow (h : ℕ → ℝ) (b : ℝ) : ℕ :=
  if e : ∃ n, h n ≤ b then Nat.find e else 0

theorem firstBelow_spec {h : ℕ → ℝ} {b : ℝ} (e : ∃ n, h n ≤ b) :
    h (firstBelow h b) ≤ b := by
  classical
  simpa only [firstBelow, dite_eq_left e] using Nat.find_spec e

theorem firstBelow_order {h : ℕ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (ea : ∃ n, h n ≤ a) (eb : ∃ n, h n ≤ b) : firstBelow h b ≤ firstBelow h a := by
  classical
  simp only [firstBelow, dite_eq_left ea, dite_eq_left eb]
  exact Nat.find_min' eb ((Nat.find_spec ea).trans hab)

/-- The residual may rise after crossing. A one-column lower bound on its change
still bounds the overshoot at its first crossing. -/
theorem firstBelow_bracket {h : ℕ → ℝ} {b E : ℝ}
    (e : ∃ n, h n ≤ b) (he : 0 ≤ E) (h0 : b ≤ h 0)
    (hstep : ∀ n, h n - h (n+1) ≤ E) :
    b-E ≤ h (firstBelow h b) ∧ h (firstBelow h b) ≤ b := by
  classical
  refine ⟨?_,firstBelow_spec e⟩
  by_cases hz : Nat.find e = 0
  · simp only [firstBelow, dite_eq_left e, hz]
    linarith
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hprev := Nat.find_min e (show k < Nat.find e by omega)
    have hcur := hstep k
    simp only [firstBelow, dite_eq_left e, hk]
    push Not at hprev
    linarith

/-- Pigeonhole for the increments of a cumulative paid-column count along a
finite list of cuts. It also holds if the list has repeated cuts. -/
theorem exists_sparse_increment (p : ℕ → ℕ) {q Q : ℕ} (hq : 0 < q)
    (hbudget : p q ≤ p 0 + q*Q) : ∃ i < q, p (i+1) ≤ p i + Q := by
  by_contra! h
  have hb : ∀ n, n ≤ q → p 0 + n*(Q+1) ≤ p n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := h n (by omega)
      have hp := ih (by omega)
      rw [Nat.succ_mul]
      omega
  have := hb q (by rfl)
  rw [Nat.mul_add,Nat.mul_one] at this
  omega

/-- A band between successive half-height first crossings has duration comparable
to its entrance residual and contains at most the mean paid-column budget. This
uses no monotonicity of the residual between crossing columns. -/
theorem exists_sparse_band {q Q : ℕ} (hq : 0 < q) (b h t : ℕ → ℝ)
    (paid : Finset ℕ) (cap : paid.card ≤ q*Q) {E : ℝ} (hE : 0 ≤ E)
    (hhalf : ∀ i < q, b (i+1) = b i/2)
    (hstart : ∀ i ≤ q, b i ≤ h 0) (hscale : ∀ i < q, E ≤ b i/1000)
    (hcross : ∀ i ≤ q, ∃ n, h n ≤ b i)
    (hstep : ∀ n, h n - h (n+1) ≤ E)
    (hdrift : ∀ m n : ℕ, m ≤ n →
      (19/100:ℝ)*(t n-t m)-E ≤ h m-h n ∧ h m-h n ≤ (224/1000:ℝ)*(t n-t m)+E) :
    ∃ i < q, ∃ m n : ℕ,
      m = firstBelow h (b i) ∧ n = firstBelow h (b (i+1)) ∧ m ≤ n ∧
      b i-E ≤ h m ∧ h m ≤ b i ∧ b i/2-E ≤ h n ∧ h n ≤ b i/2 ∧
      (22/10:ℝ)*b i ≤ t n-t m ∧ t n-t m ≤ (27/10:ℝ)*b i ∧
      (paid.filter (fun a => m ≤ a ∧ a < n)).card ≤ Q := by
  classical
  let cut := fun i => firstBelow h (b i)
  let p := fun i => (paid.filter (fun a => a < cut i)).card
  have hp : p q ≤ p 0 + q*Q := by
    have hl : p q ≤ paid.card := Finset.card_filter_le _ _
    omega
  obtain ⟨i,hi,hpaid⟩ := exists_sparse_increment p hq hp
  have hi' : i+1 ≤ q := by omega
  have hhal := hhalf i hi
  have hsc := hscale i hi
  have hlev : b (i+1) ≤ b i := by linarith
  have hmn : cut i ≤ cut (i+1) := firstBelow_order hlev (hcross _ hi') (hcross _ hi.le)
  obtain ⟨hl₁,hu₁⟩ := firstBelow_bracket (hcross i hi.le) hE (hstart _ hi.le) hstep
  obtain ⟨hl₂,hu₂⟩ := firstBelow_bracket (hcross (i+1) hi') hE (hstart _ hi') hstep
  change b i-E ≤ h (cut i) at hl₁
  change h (cut i) ≤ b i at hu₁
  change b (i+1)-E ≤ h (cut (i+1)) at hl₂
  change h (cut (i+1)) ≤ b (i+1) at hu₂
  rw [hhal] at hl₂ hu₂
  obtain ⟨hd₁,hd₂⟩ := hdrift _ _ hmn
  refine ⟨i,hi,cut i,cut (i+1),rfl,rfl,hmn,hl₁,hu₁,hl₂,hu₂,by linarith,by linarith,?_⟩
  have hsub : paid.filter (fun a => a < cut i) ⊆ paid.filter (fun a => a < cut (i+1)) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2.trans_le hmn⟩
  have heq : paid.filter (fun a => cut i ≤ a ∧ a < cut (i+1)) =
      paid.filter (fun a => a < cut (i+1)) \ paid.filter (fun a => a < cut i) := by
    ext a
    by_cases ha : a ∈ paid
    · simp [ha]
      omega
    · simp [ha]
  rw [heq, Finset.card_sdiff_of_subset hsub]
  change p (i+1) - p i ≤ Q
  omega

end CollatzConjecture.MixedGeometricBands
