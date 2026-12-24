import Collatz.Community.Ledger.CycleLemmaSurvivors
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.TriplingFullHorizonOddSaturation
import Collatz.Ledger.ShortcutHeightCap
import Collatz.Ledger.SignedShortcutClock

/-! A lower bound for occupied phase residues from one viable paper ray.
The endpoint word starts after the forced prefix. The witnesses use
the full source horizon, including the last step. See n-072c94887a. -/

namespace CollatzConjecture.OccupiedRayBallot

open Finset Function CycleLemmaSurvivors FullHorizonOccupancy
open TriplingOneFamilySparseRequests TriplingMersenneSupport

/-- A residue of the phase parameter has arbitrarily large physical parents in S. -/
def Occupied (P Q j z : ℕ) : Prop :=
  ∀ K : ℕ, ∃ t : ℕ, K < P + Q * (z + 2^j * t) ∧ S (P + Q * (z + 2^j * t))

noncomputable def classes (P Q j : ℕ) : Finset ℕ := by
  classical
  exact (range (2^j)).filter (Occupied P Q j)

private def bits (j y : ℕ) : Finset ℕ :=
  (range j).filter (fun i => ¬ Even (shortcutStep^[i] y))

private theorem bits_count (j y k : ℕ) (hk : k ≤ j) :
    pc (bits j y) k = shortcutOddCount k y := by
  induction k with
  | zero => simp [pc, shortcutOddCount]
  | succ k ih =>
    have h : k < j := hk
    have prev := ih h.le
    unfold pc at prev ⊢
    rw [sum_range_succ, prev, shortcutOddCount_add k 1 y]
    by_cases he : Even (shortcutStep^[k] y) <;>
      simp [bits, h, shortcutOddCount, he]

/-- Each word occurs on the odd-stride progression of post-prefix states. -/
private theorem all_words (j a b : ℕ) (hb : Odd b) :
    (range (2^j)).image (fun z => bits j (a + b*z)) = (range j).powerset := by
  have inj : Set.InjOn (fun z => bits j (a + b*z)) ↑(range (2^j)) := by
    intro z hz w hw eq
    change bits j (a + b*z) = bits j (a + b*w) at eq
    have modEq : a + b*z ≡ a + b*w [MOD 2^j] := by
      apply shortcut_modEq_of_agreeing_parity
      intro i hi
      have test : i ∈ bits j (a + b*z) ↔ i ∈ bits j (a + b*w) := by rw [eq]
      have hn : (¬ Even (shortcutStep^[i] (a + b*z))) ↔
          (¬ Even (shortcutStep^[i] (a + b*w))) := by
        simpa only [bits, mem_filter, mem_range, hi, true_and] using test
      exact not_iff_not.mp hn
    have e : z ≡ w [MOD 2^j] :=
      Nat.ModEq.cancel_left_of_coprime (hb.coprime_two_left.pow_left j)
        (Nat.ModEq.add_left_cancel' a modEq)
    exact e.eq_of_lt_of_lt (mem_range.mp hz) (mem_range.mp hw)
  apply Finset.eq_of_subset_of_card_le
  · intro R hR
    obtain ⟨z, _, rfl⟩ := mem_image.mp hR
    exact mem_powerset.mpr (filter_subset _ _)
  · rw [card_image_of_injOn inj, card_powerset, card_range, card_range]

private theorem tail_pass {j y : ℕ} (good : Survive j (bits j y)) :
    ∀ k ≤ j, 2^k ≤ shortcutSlope k y := by
  intro k hk
  rw [shortcutSlope_eq_three_pow, ← bits_count j y k hk]
  by_cases h : k = 0
  · simp [h, pc]
  · exact (good k (mem_Icc.mpr ⟨by omega, hk⟩)).le

private theorem extend_pass {x u j z : ℕ} (hu : 0 < u)
    (pre : ∀ i ≤ u.factorization 2, 2^i ≤ shortcutSlope i x)
    (post : ∀ k ≤ j, 2^k ≤ shortcutSlope k
      (shortcutStep^[u.factorization 2] (x + u*z))) :
    ∀ i ≤ (u * 2^j).factorization 2, 2^i ≤ shortcutSlope i (x + u*z) := by
  let h := u.factorization 2
  have hv : (u * 2^j).factorization 2 = h + j := by
    simp [h, Nat.factorization_mul hu.ne' (by positivity : (2:ℕ)^j ≠ 0),
      Nat.factorization_pow, Nat.Prime.factorization Nat.prime_two]
  obtain ⟨v, hvu, _⟩ := odd_factor u hu
  have hd : 2^h ∣ u := ⟨v, hvu⟩
  have shift : x + u*z ≡ x [MOD u] := by simp [Nat.ModEq]
  have fixed (i : ℕ) (hi : i ≤ h) : 2^i ≤ shortcutSlope i (x + u*z) := by
    rw [slope_eq_of_modEq (shift.of_dvd ((pow_dvd_pow 2 hi).trans hd))]
    exact pre i hi
  rw [hv]
  intro i hi
  by_cases small : i ≤ h
  · exact fixed i small
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show h ≤ i by omega)
    have tail : 2^k ≤ shortcutSlope k (shortcutStep^[h] (x + u*z)) :=
      post k (by omega)
    have base := fixed h le_rfl
    rw [shortcutSlope_eq_three_pow] at base tail
    rw [pow_add, shortcutSlope_eq_three_pow, shortcutOddCount_add, pow_add]
    exact Nat.mul_le_mul base tail

/-- The odd suffix construction gives arbitrarily large parameters in this
particular class. No choice among different request rays is needed. -/
private theorem lift_class {r : RequestRay} (hr : r ∈ paperRequests)
    {t₀ d j z : ℕ} (hd : 0 < d)
    (pass : ∀ i ≤ (r.sourceStride*d * 2^j).factorization 2,
      2^i ≤ shortcutSlope i (source r t₀ + r.sourceStride*d*z)) :
    Occupied (parent r t₀) (r.parentStride*d) j z := by
  obtain ⟨hs, hp, hb, hdiv⟩ := physical_profile r hr
  let N := source r t₀ + r.sourceStride*d*z
  let q := r.sourceStride*d * 2^j
  have hq : 0 < q := by dsimp [q]; positivity
  intro K
  obtain ⟨k, hk, growth⟩ := exists_odd_tail_length (Nat.log2 (N+2*q)+1) K
  obtain ⟨t, ht, _, alive⟩ := witness_window N q k hq pass growth
  let a := t₀ + d * (z + 2^j*t)
  have src : source r a = N + q*t := by
    dsimp [a, N, q, source]
    ring
  have par : parent r t₀ + r.parentStride*d * (z + 2^j*t) = parent r a := by
    dsimp [a, parent]
    ring
  have big : K < t := hk.trans (lt_of_lt_of_le Nat.lt_two_pow_self ht)
  have mul_ge (b c : ℕ) (h : 0 < b) : c ≤ b*c := by
    simpa using Nat.mul_le_mul_right c (show 1 ≤ b from h)
  refine ⟨t, ?_, ?_⟩
  · have h1 : t ≤ 2^j*t := mul_ge _ _ (by positivity)
    have h2 : z + 2^j*t ≤ r.parentStride*d * (z + 2^j*t) :=
      mul_ge _ _ (Nat.mul_pos hp hd)
    omega
  · rw [par]
    have prof : parent r a % 144 = 10 := by
      obtain ⟨v, hv⟩ := hdiv
      simp [parent, hv, Nat.add_mod, Nat.mul_assoc, hb]
    have live : Live (source r a) := by rw [src]; exact alive
    unfold S
    rw [sparse_size_eq_log2]
    exact sparse_of_request (fuel := fun n => n.log2+1) hr hp prof
      ((live_iff_drops live.1).mp live)

/-- In a viable phase every surviving word gives an occupied class.
The witness ray can be chosen once for all words and all thresholds. -/
theorem survivors_le_classes {r : RequestRay} (hr : r ∈ paperRequests)
    {t₀ d : ℕ} (hd : 0 < d)
    (pre : ∀ i ≤ (r.sourceStride*d).factorization 2,
      2^i ≤ shortcutSlope i (source r t₀)) (j n : ℕ) :
    W j n ≤ (classes (parent r t₀) (r.parentStride*d) j).card := by
  classical
  let x := source r t₀
  let u := r.sourceStride*d
  let h := u.factorization 2
  have hu : 0 < u := Nat.mul_pos (physical_profile r hr).1 hd
  obtain ⟨v, hv, oddv⟩ := odd_factor u hu
  let a := shortcutStep^[h] x
  let b := shortcutSlope h x * v
  have oddb : Odd b := by
    dsimp only [b]
    rw [shortcutSlope_eq_three_pow]
    exact (Odd.pow ⟨1, rfl⟩).mul oddv
  let f := fun z => bits j (a + b*z)
  have cover : Wset j n ⊆ (classes (parent r t₀) (r.parentStride*d) j).image f := by
    intro R hR
    obtain ⟨mem, good⟩ := mem_filter.mp hR
    have inRange : R ∈ (range (2^j)).image f := by
      rw [show (range (2^j)).image f = (range j).powerset from all_words j a b oddb]
      exact mem_powerset.mpr (mem_powersetCard.mp mem).1
    obtain ⟨z, hz, he⟩ := mem_image.mp inRange
    refine mem_image.mpr ⟨z, ?_, he⟩
    unfold classes
    refine mem_filter.mpr ⟨hz, lift_class hr hd (extend_pass hu pre ?_)⟩
    have endpoint : shortcutStep^[h] (x + u*z) = a + b*z :=
      shortcutIterate_add_mul_of_eq hv x z
    change ∀ k ≤ j, 2^k ≤ shortcutSlope k (shortcutStep^[h] (x + u*z))
    rw [endpoint]
    apply tail_pass
    rw [← he] at good
    exact good
  exact (card_le_card cover).trans card_image_le

/-- The ballot lower bound for genuinely occupied physical phase residues.
It suffices that P and Q align with one ray. The rest of the table can
only increase the number of occupied residues. -/
theorem occupied_class_lower {P Q : ℕ} {r : RequestRay} (hr : r ∈ paperRequests)
    {t₀ d : ℕ} (hd : 0 < d) (hP : P = parent r t₀) (hQ : Q = r.parentStride*d)
    (pre : ∀ i ≤ (r.sourceStride*d).factorization 2,
      2^i ≤ shortcutSlope i (source r t₀))
    (j n : ℕ) (hj : 1 ≤ j) (_hn : n ≤ j) (gain : 2^j ≤ 3^n) :
    j.choose n ≤ j * (classes P Q j).card := by
  have strict : 2^j < 3^n := by
    refine lt_of_le_of_ne gain ?_
    intro eq
    have odd3 : Odd ((3:ℕ)^n) := (show Odd (3:ℕ) from ⟨1, rfl⟩).pow
    apply odd3.not_two_dvd_nat
    rw [← eq]
    simpa using (pow_dvd_pow (2:ℕ) hj)
  rw [hP, hQ]
  exact (cycle_lemma j n strict).trans
    (Nat.mul_le_mul_left j (survivors_le_classes hr hd pre j n))

#print axioms occupied_class_lower

end CollatzConjecture.OccupiedRayBallot
