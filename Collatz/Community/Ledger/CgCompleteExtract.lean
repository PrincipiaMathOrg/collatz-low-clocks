import Mathlib
import Collatz.Community.Ledger.CgCompleteCommon

/-! c_g completeness extraction (lean-5307cbdbf72e stage 3). Turns a per-ra
completeCheckRa decide fact into membership of the key tuple in the
distinct-data list (or tot-empty), matching the regimes, the
tot-empty exemption, and the g=1 vOf gate exactly. -/

namespace CgCompleteExtract

open CgCompleteCommon

theorem mem_or_empty_of_completeCheckRa {g : ℤ}
    {distinctData :
      List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ))}
    {ra rh da dh sa sh d4a d4h : ℕ} {ends : List (Option ℤ)}
    (h : completeCheckRa g distinctData ra = true)
    (hrh : rh < 16)
    (hda : da ∈ [1, 3, 5, 7])
    (hdh : dh ∈ [1, 3, 5, 7])
    (hregime : (sa, sh, ends) ∈
      [(2, 2, [some 2, some 3]), (2, 3, [some 2, some 3]),
       (3, 2, [some 3, none]), (3, 3, [some 3, none])])
    (hd4a : d4a ∈ [2, 3])
    (hd4h : d4h ∈ [2, 3])
    (hgate : ¬ (g = 1 ∧ 2 < vOf ra rh)) :
    (canon (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h
        false)).isEmpty
      ∨ keyTupleOf g (keyPaths g ra rh da dh) sa sh d4a d4h ends
          ∈ distinctData := by
  unfold completeCheckRa at h
  rw [List.all_eq_true] at h
  have h1 := h rh (List.mem_range.mpr hrh)
  rw [List.all_eq_true] at h1
  have h2 := h1 da hda
  rw [List.all_eq_true] at h2
  have h3 := h2 dh hdh
  rw [Bool.and_eq_true] at h3
  have h4 := h3.2
  rw [List.all_eq_true] at h4
  have h5 := h4 (sa, sh, ends) hregime
  rw [List.all_eq_true] at h5
  have h6 := h5 d4a hd4a
  rw [List.all_eq_true] at h6
  have h7 := h6 d4h hd4h
  rw [if_neg hgate] at h7
  rw [Bool.or_eq_true] at h7
  rcases h7 with hempty | hcontains
  · exact Or.inl (by simpa [keyTupleOf] using hempty)
  · exact Or.inr (by simpa using hcontains)

/-- k-bounds half of completeCheckRa, extracted separately: every
path of the key has `0 <= k <= 4`. -/
theorem k_bounds_of_completeCheckRa {g : ℤ}
    {distinctData :
      List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ))}
    {ra rh da dh : ℕ}
    (h : completeCheckRa g distinctData ra = true)
    (hrh : rh < 16)
    (hda : da ∈ [1, 3, 5, 7])
    (hdh : dh ∈ [1, 3, 5, 7]) :
    ∀ r ∈ keyPaths g ra rh da dh, 0 ≤ r.2.2 ∧ r.2.2 ≤ 4 := by
  unfold completeCheckRa at h
  rw [List.all_eq_true] at h
  have h1 := h rh (List.mem_range.mpr hrh)
  rw [List.all_eq_true] at h1
  have h2 := h1 da hda
  rw [List.all_eq_true] at h2
  have h3 := h2 dh hdh
  rw [Bool.and_eq_true] at h3
  have h4 := h3.1
  rw [List.all_eq_true] at h4
  intro r hr
  have := h4 r hr
  simpa using this

/-- Membership in a concatenation of shard data lists, each with a
landed `data_check`, gives the Bernstein check for the tuple. -/
theorem checkTuple_of_mem_append {cgnum : ℤ}
    {l1 l2 :
      List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ))}
    (h1 : l1.all (CgShardCommon.checkTuple cgnum) = true)
    (h2 : l2.all (CgShardCommon.checkTuple cgnum) = true)
    {tup : List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ)}
    (h : tup ∈ l1 ++ l2) :
    CgShardCommon.checkTuple cgnum tup = true := by
  rw [List.mem_append] at h
  rw [List.all_eq_true] at h1 h2
  rcases h with h | h
  · exact h1 tup h
  · exact h2 tup h

/-- `mass` only sums over `k, oa < 5`, so `cntOf_canon` rewrites it. -/
theorem mass_cntOf_canon (cnt : ℕ → ℕ → ℕ) (p : ℝ) :
    CgEnumeration.mass (CgShardCommon.cntOf (canon cnt)) p =
      CgEnumeration.mass cnt p := by
  unfold CgEnumeration.mass
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro oa hoa
  rw [cntOf_canon cnt (Finset.mem_range.mp hk) (Finset.mem_range.mp hoa)]

theorem moment_cntOf_canon (cnt : ℕ → ℕ → ℕ) (p : ℝ) :
    CgEnumeration.moment (CgShardCommon.cntOf (canon cnt)) p =
      CgEnumeration.moment cnt p := by
  unfold CgEnumeration.moment
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro oa hoa
  rw [cntOf_canon cnt (Finset.mem_range.mp hk) (Finset.mem_range.mp hoa)]

/-- Consumer, compact regime `ends = [some (2 : ℤ), some 3]`: a complete
`ra` slice + checked distinct data gives `cg g <= cond` for the key's
own tot/good count functions, `2 + p <= m <= 3 + p`. -/
theorem cg_le_cond_of_key_compact {g cgnum : ℤ}
    {distinctData :
      List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ))}
    {ra rh da dh sa sh d4a d4h : ℕ} {p m : ℝ}
    (hcomplete : completeCheckRa g distinctData ra = true)
    (hcheck : distinctData.all (CgShardCommon.checkTuple cgnum) = true)
    (hcg : CgCertificateBridge.cg g = (cgnum : ℝ) / 1000000)
    (hrh : rh < 16) (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7])
    (hregime : (sa, sh, [some (2 : ℤ), some 3]) ∈
      [(2, 2, [some (2 : ℤ), some 3]), (2, 3, [some (2 : ℤ), some 3]),
       (3, 2, [some (3 : ℤ), none]), (3, 3, [some (3 : ℤ), none])])
    (hd4a : d4a ∈ [2, 3]) (hd4h : d4h ∈ [2, 3])
    (hgate : ¬ (g = 1 ∧ 2 < vOf ra rh))
    (hp0 : 0 < p) (hp1 : p < 1) (hp23 : p < 2 / 3)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hcnt : ∃ k ≤ 4, ∃ oa ≤ 4,
      0 < keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h false k oa)
    (hm1 : 2 + p ≤ m) (hm2 : m ≤ 3 + p) :
    CgCertificateBridge.cg g ≤ CgMobius.cond
      (CgEnumeration.mass
        (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.moment
        (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.mass
        (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h false) p)
      (CgEnumeration.moment
        (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h false) p)
      m := by
  rcases mem_or_empty_of_completeCheckRa hcomplete hrh hda hdh hregime
      hd4a hd4h hgate with hempty | hmem
  · exfalso
    obtain ⟨k, hk, oa, hoa, hpos⟩ := hcnt
    have hcanon : canon (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h
        false) = [] := List.isEmpty_iff.mp hempty
    have := cntOf_canon (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h
      false) (by omega : k < 5) (by omega : oa < 5)
    rw [hcanon] at this
    simp [CgShardCommon.cntOf] at this
    omega
  · have htup : CgShardCommon.checkTuple cgnum
        (keyTupleOf g (keyPaths g ra rh da dh) sa sh d4a d4h
          [some (2 : ℤ), some 3]) = true :=
      List.all_eq_true.mp hcheck _ hmem
    have h := CgShardCommon.cg_le_cond_of_checkTuple_compact hcg hp0 hp1
      hp23 hlo hhi
      (tot := canon (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h
        false))
      (good := canon (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h
        true))
      (ends := [some (2 : ℤ), some 3])
      (by
        obtain ⟨k, hk, oa, hoa, hpos⟩ := hcnt
        exact ⟨k, hk, oa, hoa, by
          rw [cntOf_canon _ (by omega : k < 5) (by omega : oa < 5)]
          exact hpos⟩)
      hm1 hm2 htup (by simp) (by simp)
    rwa [mass_cntOf_canon, moment_cntOf_canon, mass_cntOf_canon,
      moment_cntOf_canon] at h

/-- Consumer, ray regime `ends = [some (3 : ℤ), none]`, `3 + p <= m`. -/
theorem cg_le_cond_of_key_ray {g cgnum : ℤ}
    {distinctData :
      List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ))}
    {ra rh da dh sa sh d4a d4h : ℕ} {p m : ℝ}
    (hcomplete : completeCheckRa g distinctData ra = true)
    (hcheck : distinctData.all (CgShardCommon.checkTuple cgnum) = true)
    (hcg : CgCertificateBridge.cg g = (cgnum : ℝ) / 1000000)
    (hrh : rh < 16) (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7])
    (hregime : (sa, sh, [some (3 : ℤ), none]) ∈
      [(2, 2, [some (2 : ℤ), some 3]), (2, 3, [some (2 : ℤ), some 3]),
       (3, 2, [some (3 : ℤ), none]), (3, 3, [some (3 : ℤ), none])])
    (hd4a : d4a ∈ [2, 3]) (hd4h : d4h ∈ [2, 3])
    (hgate : ¬ (g = 1 ∧ 2 < vOf ra rh))
    (hp0 : 0 < p) (hp1 : p < 1) (hp23 : p < 2 / 3)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hcnt : ∃ k ≤ 4, ∃ oa ≤ 4,
      0 < keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h false k oa)
    (hm1 : 3 + p ≤ m) :
    CgCertificateBridge.cg g ≤ CgMobius.cond
      (CgEnumeration.mass
        (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.moment
        (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h true) p)
      (CgEnumeration.mass
        (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h false) p)
      (CgEnumeration.moment
        (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h false) p)
      m := by
  rcases mem_or_empty_of_completeCheckRa hcomplete hrh hda hdh hregime
      hd4a hd4h hgate with hempty | hmem
  · exfalso
    obtain ⟨k, hk, oa, hoa, hpos⟩ := hcnt
    have hcanon : canon (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h
        false) = [] := List.isEmpty_iff.mp hempty
    have := cntOf_canon (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h
      false) (by omega : k < 5) (by omega : oa < 5)
    rw [hcanon] at this
    simp [CgShardCommon.cntOf] at this
    omega
  · have htup : CgShardCommon.checkTuple cgnum
        (keyTupleOf g (keyPaths g ra rh da dh) sa sh d4a d4h
          [some (3 : ℤ), none]) = true :=
      List.all_eq_true.mp hcheck _ hmem
    have h := CgShardCommon.cg_le_cond_of_checkTuple_ray hcg hp0 hp1
      hp23 hlo hhi
      (tot := canon (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h
        false))
      (good := canon (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h
        true))
      (ends := [some (3 : ℤ), none])
      (by
        obtain ⟨k, hk, oa, hoa, hpos⟩ := hcnt
        exact ⟨k, hk, oa, hoa, by
          rw [cntOf_canon _ (by omega : k < 5) (by omega : oa < 5)]
          exact hpos⟩)
      hm1 htup (by simp) (by simp)
    rwa [mass_cntOf_canon, moment_cntOf_canon, mass_cntOf_canon,
      moment_cntOf_canon] at h


end CgCompleteExtract
