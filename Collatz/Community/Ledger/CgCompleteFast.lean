import Mathlib
import Collatz.Community.Ledger.CgCompleteExtract

/-! c_g completeness fast check (lean-b, lean-5307cbdbf72e stage 3).
Deduplicated decide check: keyCntOf depends on (sa, sh, d4a, d4h) only
through the effective thresholds d4a - sa, d4h - sh (clamped at 0), so
the 16 regime/d4 combinations per key give only 6 distinct tuples
(4 with ends [some 2, some 3], 2 with ends [some 3, none]).
fastCheckRa checks those 6 representatives; extraction below recovers
membership / tot-empty for every original regime combination, and the
consumer wrappers match CgCompleteExtract exactly. cg unchanged. -/

namespace CgCompleteFast

open CgCompleteCommon

/-- Representative (sa, sh, d4a, d4h, ends) combinations: effective
thresholds (0,0), (1,0), (0,1), (1,1) for ends [some 2, some 3];
(0,0), (0,1) for ends [some 3, none] (sa = 3 forces threshold 0). -/
def reps : List (ℕ × ℕ × ℕ × ℕ × List (Option ℤ)) :=
  [(2, 2, 2, 2, [some 2, some 3]),
   (2, 2, 3, 2, [some 2, some 3]),
   (2, 2, 2, 3, [some 2, some 3]),
   (2, 2, 3, 3, [some 2, some 3]),
   (3, 2, 3, 2, [some 3, none]),
   (3, 2, 3, 3, [some 3, none])]

/-- Deduplicated Bool completeness check for one ra slice. -/
def fastCheckRa (g : ℤ)
    (distinctData :
      List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ)))
    (ra : ℕ) : Bool :=
  (List.range 16).all fun rh =>
  [1, 3, 5, 7].all fun da =>
  [1, 3, 5, 7].all fun dh =>
    let paths := keyPaths g ra rh da dh
    (paths.all fun r => decide (0 ≤ r.2.2 ∧ r.2.2 ≤ 4)) &&
    (if g = 1 ∧ 2 < vOf ra rh then true
     else reps.all fun rep =>
       let tup := keyTupleOf g paths rep.1 rep.2.1 rep.2.2.1 rep.2.2.2.1
         rep.2.2.2.2
       tup.1.isEmpty || distinctData.contains tup)

/-- keyCntOf depends only on the effective thresholds. -/
theorem keyCntOf_congr {g : ℤ} {paths : List (ℕ × ℕ × ℤ)}
    {sa sh d4a d4h sa' sh' d4a' d4h' : ℕ} {goodOnly : Bool} {k oa : ℕ}
    (hta : ∀ x : ℕ, d4a ≤ x + sa ↔ d4a' ≤ x + sa')
    (hth : ∀ x : ℕ, d4h ≤ x + sh ↔ d4h' ≤ x + sh') :
    keyCntOf g paths sa sh d4a d4h goodOnly k oa =
      keyCntOf g paths sa' sh' d4a' d4h' goodOnly k oa := by
  unfold keyCntOf
  congr 1
  apply List.filter_congr
  intro r _
  simp only [hta r.1, hth r.2.1]

theorem canon_keyCntOf_congr {g : ℤ} {paths : List (ℕ × ℕ × ℤ)}
    {sa sh d4a d4h sa' sh' d4a' d4h' : ℕ} {goodOnly : Bool}
    (hta : ∀ x : ℕ, d4a ≤ x + sa ↔ d4a' ≤ x + sa')
    (hth : ∀ x : ℕ, d4h ≤ x + sh ↔ d4h' ≤ x + sh') :
    canon (keyCntOf g paths sa sh d4a d4h goodOnly) =
      canon (keyCntOf g paths sa' sh' d4a' d4h' goodOnly) := by
  congr 1
  funext k oa
  exact keyCntOf_congr hta hth

theorem keyTupleOf_congr {g : ℤ} {paths : List (ℕ × ℕ × ℤ)}
    {sa sh d4a d4h sa' sh' d4a' d4h' : ℕ} {ends : List (Option ℤ)}
    (hta : ∀ x : ℕ, d4a ≤ x + sa ↔ d4a' ≤ x + sa')
    (hth : ∀ x : ℕ, d4h ≤ x + sh ↔ d4h' ≤ x + sh') :
    keyTupleOf g paths sa sh d4a d4h ends =
      keyTupleOf g paths sa' sh' d4a' d4h' ends := by
  unfold keyTupleOf
  rw [canon_keyCntOf_congr hta hth, canon_keyCntOf_congr hta hth]

/-- Membership / tot-empty for one original regime combination,
via its representative in reps. -/
theorem mem_or_empty_of_fastCheckRa_rep {g : ℤ}
    {distinctData :
      List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ))}
    {ra rh da dh sa sh d4a d4h sa' sh' d4a' d4h' : ℕ}
    {ends : List (Option ℤ)}
    (h : fastCheckRa g distinctData ra = true)
    (hrh : rh < 16) (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7])
    (hgate : ¬ (g = 1 ∧ 2 < vOf ra rh))
    (hrep : (sa', sh', d4a', d4h', ends) ∈ reps)
    (hta : ∀ x : ℕ, d4a ≤ x + sa ↔ d4a' ≤ x + sa')
    (hth : ∀ x : ℕ, d4h ≤ x + sh ↔ d4h' ≤ x + sh') :
    (canon (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h
        false)).isEmpty
      ∨ keyTupleOf g (keyPaths g ra rh da dh) sa sh d4a d4h ends
          ∈ distinctData := by
  unfold fastCheckRa at h
  rw [List.all_eq_true] at h
  have h1 := h rh (List.mem_range.mpr hrh)
  rw [List.all_eq_true] at h1
  have h2 := h1 da hda
  rw [List.all_eq_true] at h2
  have h3 := h2 dh hdh
  rw [Bool.and_eq_true] at h3
  have h4 := h3.2
  rw [if_neg hgate] at h4
  rw [List.all_eq_true] at h4
  have h5 := h4 (sa', sh', d4a', d4h', ends) hrep
  rw [Bool.or_eq_true] at h5
  rcases h5 with hempty | hcontains
  · exact Or.inl (by
      rw [canon_keyCntOf_congr hta hth]
      simpa [keyTupleOf] using hempty)
  · exact Or.inr (by
      rw [keyTupleOf_congr hta hth]
      simpa using hcontains)

/-- Membership / tot-empty for every original regime combination. -/
theorem mem_or_empty_of_fastCheckRa {g : ℤ}
    {distinctData :
      List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ))}
    {ra rh da dh sa sh d4a d4h : ℕ} {ends : List (Option ℤ)}
    (h : fastCheckRa g distinctData ra = true)
    (hrh : rh < 16) (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7])
    (hregime : (sa, sh, ends) ∈
      [(2, 2, [some 2, some 3]), (2, 3, [some 2, some 3]),
       (3, 2, [some 3, none]), (3, 3, [some 3, none])])
    (hd4a : d4a ∈ [2, 3]) (hd4h : d4h ∈ [2, 3])
    (hgate : ¬ (g = 1 ∧ 2 < vOf ra rh)) :
    (canon (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h
        false)).isEmpty
      ∨ keyTupleOf g (keyPaths g ra rh da dh) sa sh d4a d4h ends
          ∈ distinctData := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hregime
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd4a hd4h
  rcases hregime with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hd4a with rfl | rfl <;> rcases hd4h with rfl | rfl <;>
    first
      | exact mem_or_empty_of_fastCheckRa_rep h hrh hda hdh hgate
          (by decide : (2, 2, 2, 2, [some (2 : ℤ), some 3]) ∈ reps)
          (by intro x; omega) (by intro x; omega)
      | exact mem_or_empty_of_fastCheckRa_rep h hrh hda hdh hgate
          (by decide : (2, 2, 3, 2, [some (2 : ℤ), some 3]) ∈ reps)
          (by intro x; omega) (by intro x; omega)
      | exact mem_or_empty_of_fastCheckRa_rep h hrh hda hdh hgate
          (by decide : (2, 2, 2, 3, [some (2 : ℤ), some 3]) ∈ reps)
          (by intro x; omega) (by intro x; omega)
      | exact mem_or_empty_of_fastCheckRa_rep h hrh hda hdh hgate
          (by decide : (2, 2, 3, 3, [some (2 : ℤ), some 3]) ∈ reps)
          (by intro x; omega) (by intro x; omega)
      | exact mem_or_empty_of_fastCheckRa_rep h hrh hda hdh hgate
          (by decide : (3, 2, 3, 2, [some (3 : ℤ), none]) ∈ reps)
          (by intro x; omega) (by intro x; omega)
      | exact mem_or_empty_of_fastCheckRa_rep h hrh hda hdh hgate
          (by decide : (3, 2, 3, 3, [some (3 : ℤ), none]) ∈ reps)
          (by intro x; omega) (by intro x; omega)

/-- k-bounds half of fastCheckRa. -/
theorem k_bounds_of_fastCheckRa {g : ℤ}
    {distinctData :
      List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ))}
    {ra rh da dh : ℕ}
    (h : fastCheckRa g distinctData ra = true)
    (hrh : rh < 16) (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7]) :
    ∀ r ∈ keyPaths g ra rh da dh, 0 ≤ r.2.2 ∧ r.2.2 ≤ 4 := by
  unfold fastCheckRa at h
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

/-- Consumer, compact regime `ends = [some (2 : ℤ), some 3]`: a fast-complete
`ra` slice + checked distinct data gives `cg g <= cond` for the key's
own tot/good count functions, `2 + p <= m <= 3 + p`. -/
theorem cg_le_cond_of_key_compact {g cgnum : ℤ}
    {distinctData :
      List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ))}
    {ra rh da dh sa sh d4a d4h : ℕ} {p m : ℝ}
    (hcomplete : fastCheckRa g distinctData ra = true)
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
  rcases mem_or_empty_of_fastCheckRa hcomplete hrh hda hdh hregime
      hd4a hd4h hgate with hempty | hmem
  · exfalso
    obtain ⟨k, hk, oa, hoa, hpos⟩ := hcnt
    have hcanon : canon (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h
        false) = [] := List.isEmpty_iff.mp hempty
    have := CgCompleteCommon.cntOf_canon (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h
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
          rw [CgCompleteCommon.cntOf_canon _ (by omega : k < 5) (by omega : oa < 5)]
          exact hpos⟩)
      hm1 hm2 htup (by simp) (by simp)
    rwa [CgCompleteExtract.mass_cntOf_canon, CgCompleteExtract.moment_cntOf_canon, CgCompleteExtract.mass_cntOf_canon,
      CgCompleteExtract.moment_cntOf_canon] at h

/-- Consumer, ray regime `ends = [some (3 : ℤ), none]`, `3 + p <= m`. -/
theorem cg_le_cond_of_key_ray {g cgnum : ℤ}
    {distinctData :
      List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ))}
    {ra rh da dh sa sh d4a d4h : ℕ} {p m : ℝ}
    (hcomplete : fastCheckRa g distinctData ra = true)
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
  rcases mem_or_empty_of_fastCheckRa hcomplete hrh hda hdh hregime
      hd4a hd4h hgate with hempty | hmem
  · exfalso
    obtain ⟨k, hk, oa, hoa, hpos⟩ := hcnt
    have hcanon : canon (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h
        false) = [] := List.isEmpty_iff.mp hempty
    have := CgCompleteCommon.cntOf_canon (keyCntOf g (keyPaths g ra rh da dh) sa sh d4a d4h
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
          rw [CgCompleteCommon.cntOf_canon _ (by omega : k < 5) (by omega : oa < 5)]
          exact hpos⟩)
      hm1 htup (by simp) (by simp)
    rwa [CgCompleteExtract.mass_cntOf_canon, CgCompleteExtract.moment_cntOf_canon, CgCompleteExtract.mass_cntOf_canon,
      CgCompleteExtract.moment_cntOf_canon] at h



end CgCompleteFast
