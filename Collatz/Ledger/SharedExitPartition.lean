import Collatz.Ledger.SharedExitPrimeTransfer

namespace CollatzConjecture.SharedExitPrime

open Finset Function
open scoped Classical

private theorem share_symm {X H x y : ℕ} (h : sharesExitCandidate X H x y) :
    sharesExitCandidate X H y x := by
  obtain ⟨z, hz, hx, hy⟩ := h
  exact ⟨z, hz, hy, hx⟩

/-- Sharing an exit candidate is transitive. Two candidates on the middle
orbit are ordered in time, so the outside starts both reach the later one. -/
theorem sharedExit_trans {X H x y z : ℕ}
    (hxy : sharesExitCandidate X H x y) (hyz : sharesExitCandidate X H y z) :
    sharesExitCandidate X H x z := by
  obtain ⟨a, ha, hxa, i, hia⟩ := hxy
  obtain ⟨b, hb, ⟨j, hjb⟩, hzb⟩ := hyz
  have follow {u v n : ℕ} (h₁ : reachesTarget u n) (h₂ : reachesTarget v u) :
      reachesTarget v n := by
    obtain ⟨k, hk⟩ := h₁
    obtain ⟨l, hl⟩ := h₂
    exact ⟨l + k, by rw [iterate_add_apply, hk, hl]⟩
  rcases le_total i j with hij | hji
  · have hab : reachesTarget b a := ⟨j - i, by
      rw [← hia, ← iterate_add_apply, Nat.sub_add_cancel hij, hjb]⟩
    exact ⟨b, hb, follow hxa hab, hzb⟩
  · have hba : reachesTarget a b := ⟨i - j, by
      rw [← hjb, ← iterate_add_apply, Nat.sub_add_cancel hji, hia]⟩
    exact ⟨a, ha, hxa, follow hzb hba⟩

/-- The least partner identifies a shared-exit class. A start having no
partner has no class. -/
noncomputable def exitClassKey (X H x : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ y, sharesExitCandidate X H x y then some (Nat.find h) else none

private theorem exitClassKey_eq_none {X H x : ℕ}
    (hx : ¬∃ y, sharesExitCandidate X H x y) :
    exitClassKey X H x = none := by
  classical
  simp [exitClassKey, hx]

private theorem exitClassKey_eq_some {X H x : ℕ}
    (hx : ∃ y, sharesExitCandidate X H x y) :
    exitClassKey X H x = some (Nat.find hx) := by
  classical
  simp [exitClassKey, hx]

theorem shares_iff_same_exitClass {X H x y : ℕ} :
    sharesExitCandidate X H x y ↔
      exitClassKey X H x ≠ none ∧ exitClassKey X H x = exitClassKey X H y := by
  classical
  constructor
  · intro hxy
    have hx := Exists.intro y hxy
    have hy := Exists.intro x (share_symm hxy)
    have hle := Nat.find_min' hx (sharedExit_trans hxy (Nat.find_spec hy))
    have hge := Nat.find_min' hy (sharedExit_trans (share_symm hxy) (Nat.find_spec hx))
    simp [exitClassKey_eq_some hx, exitClassKey_eq_some hy, Nat.le_antisymm hle hge]
  · rintro ⟨hne, heq⟩
    have hx : ∃ z, sharesExitCandidate X H x z := by
      by_contra h
      exact hne (exitClassKey_eq_none h)
    have hy : ∃ z, sharesExitCandidate X H y z := by
      by_contra h
      exact hne (heq.trans (exitClassKey_eq_none h))
    have hfind : Nat.find hx = Nat.find hy :=
      Option.some.inj ((exitClassKey_eq_some hx).symm.trans
        (heq.trans (exitClassKey_eq_some hy)))
    exact sharedExit_trans (Nat.find_spec hx)
      (share_symm (show sharesExitCandidate X H y (Nat.find hx) by
        rw [hfind]; exact Nat.find_spec hy))

/-- All active classes having a representative in the sample. -/
noncomputable def sampleExitClasses (X H N : ℕ) : Finset (Option ℕ) :=
  ((range N).image fun i => exitClassKey X H (i + 1)).erase none

/-- The shared-exit mass is the sum of products of the individual class
masses. The two source populations can have different weights. -/
theorem sharedMass_eq_sum_exitClasses (X H N : ℕ) (w v : ℕ → ℝ) :
    sharedMass X H N w v =
      ∑ c ∈ sampleExitClasses X H N,
        startMass N w (fun n => exitClassKey X H n = c) *
          startMass N v (fun n => exitClassKey X H n = c) := by
  classical
  let k (i : ℕ) := exitClassKey X H (i + 1)
  let S := (range N).filter (fun i => k i ≠ none)
  let C := sampleExitClasses X H N
  have hm (i : ℕ) (hi : i ∈ S) : k i ∈ C := by
    obtain ⟨hri, hni⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨hni, mem_image.mpr ⟨i, hri, rfl⟩⟩
  have hrow (i : ℕ) : startMass N v (sharesExitCandidate X H (i + 1)) =
      if k i = none then 0 else startMass N v (fun n => exitClassKey X H n = k i) := by
    by_cases h : k i = none
    · have he : sharesExitCandidate X H (i + 1) = fun _ => False := by
        funext n
        exact propext ⟨fun hn => (shares_iff_same_exitClass.mp hn).1 h, False.elim⟩
      simp [he, h, startMass]
    · have he : sharesExitCandidate X H (i + 1) =
          fun n => exitClassKey X H n = k i := by
        funext n
        exact propext ⟨fun hn => (shares_iff_same_exitClass.mp hn).2.symm,
          fun hn => shares_iff_same_exitClass.mpr ⟨h, hn.symm⟩⟩
      simp [he, h]
  have hf (c : Option ℕ) (hc : c ∈ C) :
      S.filter (fun i => k i = c) = (range N).filter (fun i => k i = c) := by
    have hne := (mem_erase.mp hc).1
    ext i
    simp only [S, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_ne hne⟩, h.2⟩⟩
  calc
    _ = ∑ i ∈ S, w (i + 1) * startMass N v (fun n => exitClassKey X H n = k i) := by
      rw [sharedMass]
      simp only [hrow, S, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : k i = none <;> simp [h]
    _ = ∑ c ∈ C, ∑ i ∈ S.filter (fun i => k i = c),
        w (i + 1) * startMass N v (fun n => exitClassKey X H n = k i) :=
      (sum_fiberwise_of_maps_to hm _).symm
    _ = _ := by
      refine sum_congr rfl fun c hc => ?_
      rw [hf c hc, show startMass N w (fun n => exitClassKey X H n = c) =
          ∑ i ∈ (range N).filter (fun i => k i = c), w (i + 1) by
            unfold startMass
            exact sum_congr (by ext i; simp [k]) (fun _ _ => rfl), sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2]

/-- A mixture can only decrease the shared-exit probability relative to the
weighted mean of the within-population probabilities. This requires no
arithmetic or uniformity assumptions on the constituent populations. -/
theorem sharedMass_mixture_le {ι : Type*} (X H N : ℕ) (I : Finset ι)
    (a : ι → ℝ) (w : ι → ℕ → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (ht : ∑ i ∈ I, a i = 1)
    (hw : ∀ i ∈ I, ∀ n, 0 ≤ w i n) :
    sharedMass X H N (fun n => ∑ i ∈ I, a i * w i n) (fun n => ∑ i ∈ I, a i * w i n)
      ≤ ∑ i ∈ I, a i * sharedMass X H N (w i) (w i) := by
  classical
  let m (i : ι) (c : Option ℕ) := startMass N (w i) (fun n => exitClassKey X H n = c)
  simp_rw [sharedMass_eq_sum_exitClasses]
  have hm (c : Option ℕ) :
      startMass N (fun n => ∑ i ∈ I, a i * w i n) (fun n => exitClassKey X H n = c)
      = ∑ i ∈ I, a i * m i c := by
    simp only [startMass, m, mul_sum]
    rw [sum_comm]
  simp_rw [hm, ← pow_two, mul_sum]
  rw [sum_comm (s := I)]
  refine sum_le_sum fun c _ => ?_
  simpa only [smul_eq_mul] using (convexOn_pow (𝕜 := ℝ) 2).map_sum_le
    (t := I) (w := a) (p := fun i => m i c) ha ht
    (fun i hi => Set.mem_Ici.mpr (sum_nonneg fun _ _ => hw i hi _))

#print axioms sharedExit_trans
#print axioms shares_iff_same_exitClass
#print axioms sharedMass_eq_sum_exitClasses
#print axioms sharedMass_mixture_le

end CollatzConjecture.SharedExitPrime
