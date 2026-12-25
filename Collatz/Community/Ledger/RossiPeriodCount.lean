import Mathlib
import Collatz.Community.Ledger.NinefoldCompare
import Collatz.Community.Ledger.NinefoldSeparation
import Collatz.Community.Ledger.SteepCycleMin

/-!
# Rossi's period count for cycles of bounded height ratio

Rossi, part 34 §3 (n-bbcd8f9aa0), assembled from `NinefoldCompare`, `NinefoldSeparation` and
`SteepCycleMin`. Let `C 0, …, C (n-1)` be finite sets of odd naturals (for example the odd states
of `n` cycles), each mapped into itself by `f` with `3z+1 = 2^(e z) f z`, with `f` injective on
their union. Assume
* minima `m i ≤ z` and peaks `ρd z ≤ ρn (m i)` on `C i`, with `0 < ρd` and `ρn ≤ 9 ρd`;
* `m 0 ≤ m 1 ≤ …` (sorted by minimum);
* each reduced pair `(K_i, S_i)` is coprime and consecutive pairs differ;
* all `K_i ≤ X`.

Then `3 (9 ρd)^(n-2) m_0 < 2 X^2 ρn^(n-2)`. For `ρ = ρn/ρd < 9` this bounds `n` by
`2 + log_{9/ρ} (2X²/(3 m_0))`: only logarithmically many distinct periods up to `X`.
-/

namespace CollatzConjecture.RossiPeriodCount

open Finset

/-- Hypotheses on one consecutive pair, packaged. -/
theorem step_pair {A B : Finset ℕ} {mA mB ρn ρd : ℕ} {f e : ℕ → ℕ} (hd : 0 < ρd)
    (hρ : ρn ≤ 9 * ρd)
    (hAo : ∀ x ∈ A, x % 2 = 1 ∧ mA ≤ x ∧ ρd * x ≤ ρn * mA)
    (hBo : ∀ y ∈ B, y % 2 = 1 ∧ mB ≤ y ∧ ρd * y ≤ ρn * mB) (hm : mA ≤ mB)
    (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ y ∈ B, f y ∈ B)
    (he : ∀ z ∈ A ∪ B, 3 * z + 1 = 2 ^ e z * f z)
    (hinj : ∀ z ∈ A ∪ B, ∀ w ∈ A ∪ B, f z = f w → z = w)
    (hcA : Nat.Coprime (∑ x ∈ A, e x) A.card) (hcB : Nat.Coprime (∑ y ∈ B, e y) B.card)
    (hne : A.card ≠ B.card ∨ ∑ x ∈ A, e x ≠ ∑ y ∈ B, e y) :
    9 * ρd * mA < ρn * mB ∧ (∑ y ∈ B, e y) * A.card < (∑ x ∈ A, e x) * B.card := by
  have hA9 : ∀ x ∈ A, x ≤ 9 * mA := by
    intro x hx
    have h1 := (hAo x hx).2.2
    have : ρd * x ≤ ρd * (9 * mA) :=
      calc ρd * x ≤ ρn * mA := h1
        _ ≤ (9 * ρd) * mA := Nat.mul_le_mul_right _ hρ
        _ = ρd * (9 * mA) := by ring
    exact Nat.le_of_mul_le_mul_left this hd
  have hAo' : ∀ x ∈ A, x % 2 = 1 ∧ mA ≤ x ∧ x ≤ 9 * mA :=
    fun x hx => ⟨(hAo x hx).1, (hAo x hx).2.1, hA9 x hx⟩
  have hBo' : ∀ y ∈ B, y % 2 = 1 ∧ mA ≤ y :=
    fun y hy => ⟨(hBo y hy).1, le_trans hm (hBo y hy).2.1⟩
  refine ⟨NinefoldSeparation.min_growth hd hAo' hBo' (fun y hy => (hBo y hy).2.2) hA hB he
    hinj hcA hcB hne, ?_⟩
  have injA : Set.InjOn f A := fun z hz w hw h =>
    hinj z (mem_union_left _ hz) w (mem_union_left _ hw) h
  have injB : Set.InjOn f B := fun z hz w hw h =>
    hinj z (mem_union_right _ hz) w (mem_union_right _ hw) h
  have hle := NinefoldCompare.slope_le_of_low_high (fun x hx => (hAo x hx).1) hA9
    (fun y hy => (hBo y hy).1) (fun y hy => le_trans hm (hBo y hy).2.1) hA hB he injA injB
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have := NinefoldPeriod.pair_eq_of_coprime hcA hcB heq.symm
    rcases hne with h | h
    · exact h this.1
    · exact h this.2

/-- **Rossi's period count.** -/
theorem period_count {n ρn ρd X : ℕ} {C : ℕ → Finset ℕ} {m : ℕ → ℕ} {f e : ℕ → ℕ}
    (hn : 2 ≤ n) (hd : 0 < ρd) (hρ : ρn ≤ 9 * ρd)
    (hC : ∀ i < n, ∀ z ∈ C i, z % 2 = 1 ∧ m i ≤ z ∧ ρd * z ≤ ρn * m i)
    (hne : ∀ i < n, (C i).Nonempty)
    (hsort : ∀ i, i + 1 < n → m i ≤ m (i + 1))
    (hf : ∀ i < n, ∀ z ∈ C i, f z ∈ C i ∧ 3 * z + 1 = 2 ^ e z * f z)
    (hinj : ∀ i < n, ∀ j < n, ∀ z ∈ C i, ∀ w ∈ C j, f z = f w → z = w)
    (hcop : ∀ i < n, Nat.Coprime (∑ x ∈ C i, e x) (C i).card)
    (hdist : ∀ i, i + 1 < n →
      (C i).card ≠ (C (i + 1)).card ∨ ∑ x ∈ C i, e x ≠ ∑ x ∈ C (i + 1), e x)
    (hX : ∀ i < n, (C i).card ≤ X) :
    3 * (9 * ρd) ^ (n - 2) * m 0 < 2 * X ^ 2 * ρn ^ (n - 2) := by
  -- the pair facts for consecutive indices
  have pair : ∀ i, i + 1 < n →
      9 * ρd * m i < ρn * m (i + 1) ∧
      (∑ y ∈ C (i + 1), e y) * (C i).card < (∑ x ∈ C i, e x) * (C (i + 1)).card := by
    intro i hi
    have hi0 : i < n := by omega
    apply step_pair hd hρ (hC i hi0) (hC (i + 1) hi) (hsort i hi)
      (fun x hx => (hf i hi0 x hx).1) (fun y hy => (hf (i + 1) hi y hy).1)
    · intro z hz
      rcases mem_union.1 hz with h | h
      · exact (hf i hi0 z h).2
      · exact (hf (i + 1) hi z h).2
    · intro z hz w hw h
      rcases mem_union.1 hz with hz' | hz' <;> rcases mem_union.1 hw with hw' | hw'
      · exact hinj i hi0 i hi0 z hz' w hw' h
      · exact hinj i hi0 (i + 1) hi z hz' w hw' h
      · exact hinj (i + 1) hi i hi0 z hz' w hw' h
      · exact hinj (i + 1) hi (i + 1) hi z hz' w hw' h
    · exact hcop i hi0
    · exact hcop (i + 1) hi
    · exact hdist i hi
  -- geometric growth: (9ρd)^k m 0 ≤ ρn^k m k for k ≤ n - 1
  have grow : ∀ k, k + 1 ≤ n → (9 * ρd) ^ k * m 0 ≤ ρn ^ k * m k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := (pair k (by omega)).1
      calc (9 * ρd) ^ (k + 1) * m 0 = (9 * ρd) * ((9 * ρd) ^ k * m 0) := by ring
        _ ≤ (9 * ρd) * (ρn ^ k * m k) := Nat.mul_le_mul_left _ h1
        _ = ρn ^ k * (9 * ρd * m k) := by ring
        _ ≤ ρn ^ k * (ρn * m (k + 1)) := Nat.mul_le_mul_left _ h2.le
        _ = ρn ^ (k + 1) * m (k + 1) := by ring
  -- the last steep pair bounds m (n-2)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hk1 : k + 1 < k + 2 := by omega
  have hsteep : 3 * m k < 2 * ((C k).card * (C (k + 1)).card) := by
    have hk0 : k < k + 2 := by omega
    apply SteepCycleMin.steep_min_small (A := C k) (B := C (k + 1)) (f := f) (e := e)
      (fun x hx => (hf k hk0 x hx).1) (fun y hy => (hf (k + 1) hk1 y hy).1)
    · intro z hz
      rcases mem_union.1 hz with h | h
      · exact (hf k hk0 z h).2
      · exact (hf (k + 1) hk1 z h).2
    · exact fun z hz w hw h => hinj k hk0 k hk0 z hz w hw h
    · exact fun z hz w hw h => hinj (k + 1) hk1 (k + 1) hk1 z hz w hw h
    · intro z hz
      rcases mem_union.1 hz with h | h
      · have := (hC k hk0 z h).1; omega
      · have := (hC (k + 1) hk1 z h).1; omega
    · exact hne (k + 1) hk1
    · exact fun x hx => (hC k hk0 x hx).2.1
    · exact (pair k hk1).2
  have hKK : (C k).card * (C (k + 1)).card ≤ X ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (hX k (by omega)) (hX (k + 1) hk1)
  have hg := grow k (by omega)
  have hρn : 0 < ρn := by
    obtain ⟨z, hz⟩ := hne 0 (by omega)
    obtain ⟨hzo, -, hzρ⟩ := hC 0 (by omega) z hz
    rcases Nat.eq_zero_or_pos ρn with h | h
    · rw [h, zero_mul] at hzρ
      have : 0 < ρd * z := Nat.mul_pos hd (by omega)
      omega
    · exact h
  have h3 : 3 * m k < 2 * X ^ 2 := lt_of_lt_of_le hsteep (Nat.mul_le_mul_left 2 hKK)
  simp only [Nat.add_sub_cancel]
  calc 3 * (9 * ρd) ^ k * m 0 = 3 * ((9 * ρd) ^ k * m 0) := by ring
    _ ≤ 3 * (ρn ^ k * m k) := Nat.mul_le_mul_left _ hg
    _ = ρn ^ k * (3 * m k) := by ring
    _ < ρn ^ k * (2 * X ^ 2) := Nat.mul_lt_mul_of_pos_left h3 (pow_pos hρn k)
    _ = 2 * X ^ 2 * ρn ^ k := by ring

end CollatzConjecture.RossiPeriodCount
