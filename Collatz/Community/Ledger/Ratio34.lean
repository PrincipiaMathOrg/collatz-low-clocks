import Collatz.Community.Ledger.TriplingSparseFirstContact

/-
Ratio34 helper exclusion at both ends (part lean-602ecaa8bac1).

For the endpoint progressions `c(t) = 33888682 + 71663616t` and
`B(t) = 45184906 + 95551488t`, neither end is an `oorWitness`
(definition from `CollatzConjecture.TriplingSparseObstruction`,
landed in TriplingSparseFirstContact.lean): the helper sources
`s_c(t) = 4c(t) - 1 = 135554727 + 286654464t` and
`s_B(t) = 4B(t) - 1 = 180739623 + 382205952t` drop strictly below
themselves at clocks 12 and 8 respectively, componentwise in `t`
(both affine coefficients decrease), while `Nat.size s >= 28` for
all `t`, so the drops lie inside the survival horizon that
`oorWitness` requires.  The parity pattern along each orbit is
constant in `t` (every slope stays even), so each iterate is an
explicit affine function of `t`, proved step by step.

`Connection to Collatz:` excluding these two helper ends removes
oorWitness support at the Ratio34 staircase cell; together with
the landed gate-free payment of such cells (`Q(B)` on `S` via
Remaining/`open_steps_iff`) this serves StepOnS toward
`noDivergentOrbit` and `noNontrivialCycle`.  Unproved links: the
residual `S` intersection and hard loci on other cells, the Paid
assembly, and StepOnS itself.
-/

namespace CollatzConjecture.Ratio34Helper

lemma ss_even {n : ℕ} (hn : Even n) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  exact ite_eq_left hn

lemma ss_odd {n : ℕ} (hn : Odd n) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  exact ite_eq_right (Nat.not_even_iff_odd.mpr hn)

/-- c-end orbit: `T^[12] s_c(t) = 72377488 + 153055008t` (pattern
odd, odd, odd, even, odd, odd, even, odd, odd, even, even, even). -/
lemma cs1 (t : ℕ) : shortcutStep (135554727 + 286654464 * t) = 203332091 + 429981696 * t := by
  have hodd : Odd (135554727 + 286654464 * t) := ⟨67777363 + 143327232 * t, by omega⟩
  rw [ss_odd hodd]; omega

lemma cs2 (t : ℕ) : shortcutStep (203332091 + 429981696 * t) = 304998137 + 644972544 * t := by
  have hodd : Odd (203332091 + 429981696 * t) := ⟨101666045 + 214990848 * t, by omega⟩
  rw [ss_odd hodd]; omega

lemma cs3 (t : ℕ) : shortcutStep (304998137 + 644972544 * t) = 457497206 + 967458816 * t := by
  have hodd : Odd (304998137 + 644972544 * t) := ⟨152499068 + 322486272 * t, by omega⟩
  rw [ss_odd hodd]; omega

lemma cs4 (t : ℕ) : shortcutStep (457497206 + 967458816 * t) = 228748603 + 483729408 * t := by
  have hev : Even (457497206 + 967458816 * t) := ⟨228748603 + 483729408 * t, by omega⟩
  rw [ss_even hev]; omega

lemma cs5 (t : ℕ) : shortcutStep (228748603 + 483729408 * t) = 343122905 + 725594112 * t := by
  have hodd : Odd (228748603 + 483729408 * t) := ⟨114374301 + 241864704 * t, by omega⟩
  rw [ss_odd hodd]; omega

lemma cs6 (t : ℕ) : shortcutStep (343122905 + 725594112 * t) = 514684358 + 1088391168 * t := by
  have hodd : Odd (343122905 + 725594112 * t) := ⟨171561452 + 362797056 * t, by omega⟩
  rw [ss_odd hodd]; omega

lemma cs7 (t : ℕ) : shortcutStep (514684358 + 1088391168 * t) = 257342179 + 544195584 * t := by
  have hev : Even (514684358 + 1088391168 * t) := ⟨257342179 + 544195584 * t, by omega⟩
  rw [ss_even hev]; omega

lemma cs8 (t : ℕ) : shortcutStep (257342179 + 544195584 * t) = 386013269 + 816293376 * t := by
  have hodd : Odd (257342179 + 544195584 * t) := ⟨128671089 + 272097792 * t, by omega⟩
  rw [ss_odd hodd]; omega

lemma cs9 (t : ℕ) : shortcutStep (386013269 + 816293376 * t) = 579019904 + 1224440064 * t := by
  have hodd : Odd (386013269 + 816293376 * t) := ⟨193006634 + 408146688 * t, by omega⟩
  rw [ss_odd hodd]; omega

lemma cs10 (t : ℕ) : shortcutStep (579019904 + 1224440064 * t) = 289509952 + 612220032 * t := by
  have hev : Even (579019904 + 1224440064 * t) := ⟨289509952 + 612220032 * t, by omega⟩
  rw [ss_even hev]; omega

lemma cs11 (t : ℕ) : shortcutStep (289509952 + 612220032 * t) = 144754976 + 306110016 * t := by
  have hev : Even (289509952 + 612220032 * t) := ⟨144754976 + 306110016 * t, by omega⟩
  rw [ss_even hev]; omega

lemma cs12 (t : ℕ) : shortcutStep (144754976 + 306110016 * t) = 72377488 + 153055008 * t := by
  have hev : Even (144754976 + 306110016 * t) := ⟨72377488 + 153055008 * t, by omega⟩
  rw [ss_even hev]; omega

set_option maxHeartbeats 1600000 in
lemma c_orbit (t : ℕ) : shortcutStep^[12] (135554727 + 286654464 * t) = 72377488 + 153055008 * t := by
  have h : shortcutStep^[12] (135554727 + 286654464 * t) = shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (135554727 + 286654464 * t)))))))))))) := rfl
  rw [h, cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9, cs10, cs11, cs12]

/-- c-end drop at clock 12, inside the size horizon. -/
lemma c_drop (t : ℕ) : shortcutStep^[12] (135554727 + 286654464 * t)
    < 135554727 + 286654464 * t := by
  rw [c_orbit]; omega

/-- B-end orbit: `T^[8] s_B(t) = 171561440 + 362797056t` (pattern
odd, odd, odd, even, odd, odd, even, even). -/
lemma bs1 (t : ℕ) : shortcutStep (180739623 + 382205952 * t) = 271109435 + 573308928 * t := by
  have hodd : Odd (180739623 + 382205952 * t) := ⟨90369811 + 191102976 * t, by omega⟩
  rw [ss_odd hodd]; omega

lemma bs2 (t : ℕ) : shortcutStep (271109435 + 573308928 * t) = 406664153 + 859963392 * t := by
  have hodd : Odd (271109435 + 573308928 * t) := ⟨135554717 + 286654464 * t, by omega⟩
  rw [ss_odd hodd]; omega

lemma bs3 (t : ℕ) : shortcutStep (406664153 + 859963392 * t) = 609996230 + 1289945088 * t := by
  have hodd : Odd (406664153 + 859963392 * t) := ⟨203332076 + 429981696 * t, by omega⟩
  rw [ss_odd hodd]; omega

lemma bs4 (t : ℕ) : shortcutStep (609996230 + 1289945088 * t) = 304998115 + 644972544 * t := by
  have hev : Even (609996230 + 1289945088 * t) := ⟨304998115 + 644972544 * t, by omega⟩
  rw [ss_even hev]; omega

lemma bs5 (t : ℕ) : shortcutStep (304998115 + 644972544 * t) = 457497173 + 967458816 * t := by
  have hodd : Odd (304998115 + 644972544 * t) := ⟨152499057 + 322486272 * t, by omega⟩
  rw [ss_odd hodd]; omega

lemma bs6 (t : ℕ) : shortcutStep (457497173 + 967458816 * t) = 686245760 + 1451188224 * t := by
  have hodd : Odd (457497173 + 967458816 * t) := ⟨228748586 + 483729408 * t, by omega⟩
  rw [ss_odd hodd]; omega

lemma bs7 (t : ℕ) : shortcutStep (686245760 + 1451188224 * t) = 343122880 + 725594112 * t := by
  have hev : Even (686245760 + 1451188224 * t) := ⟨343122880 + 725594112 * t, by omega⟩
  rw [ss_even hev]; omega

lemma bs8 (t : ℕ) : shortcutStep (343122880 + 725594112 * t) = 171561440 + 362797056 * t := by
  have hev : Even (343122880 + 725594112 * t) := ⟨171561440 + 362797056 * t, by omega⟩
  rw [ss_even hev]; omega

set_option maxHeartbeats 1600000 in
lemma b_orbit (t : ℕ) : shortcutStep^[8] (180739623 + 382205952 * t) = 171561440 + 362797056 * t := by
  have h : shortcutStep^[8] (180739623 + 382205952 * t) = shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (180739623 + 382205952 * t)))))))) := rfl
  rw [h, bs1, bs2, bs3, bs4, bs5, bs6, bs7, bs8]

/-- B-end drop at clock 8, inside the size horizon. -/
lemma b_drop (t : ℕ) : shortcutStep^[8] (180739623 + 382205952 * t)
    < 180739623 + 382205952 * t := by
  rw [b_orbit]; omega

/-- The c-end source has bit size at least 28 for every `t`. -/
lemma c_size (t : ℕ) : 28 ≤ (135554727 + 286654464 * t).size := by
  by_contra hlt
  push_neg at hlt
  have h := Nat.size_le.mp (show (135554727 + 286654464 * t).size ≤ 27 by omega)
  norm_num at h
  omega

/-- The B-end source has bit size at least 28 for every `t`. -/
lemma b_size (t : ℕ) : 28 ≤ (180739623 + 382205952 * t).size := by
  by_contra hlt
  push_neg at hlt
  have h := Nat.size_le.mp (show (180739623 + 382205952 * t).size ≤ 27 by omega)
  norm_num at h
  omega

/-- The c-end `33888682 + 71663616t` is never an `oorWitness`: any
witness parameter `j` forces the source `615 + 576j` to equal
`s_c(t)`, whose clock-12 value drops below it inside the horizon. -/
theorem not_oorWitness_c (t : ℕ) :
    ¬ CollatzConjecture.TriplingSparseObstruction.oorWitness (33888682 + 71663616 * t) := by
  intro h
  obtain ⟨j, hj, -, hsurv⟩ := h
  have hsrc : 615 + 576 * j = 135554727 + 286654464 * t := by omega
  have h28 : 28 ≤ (615 + 576 * j).size := by rw [hsrc]; exact c_size t
  have h12 := hsurv 12 (by omega)
  rw [hsrc] at h12
  have hd := c_drop t
  omega

/-- The B-end `45184906 + 95551488t` is never an `oorWitness`: any
witness parameter `j` forces the source `615 + 576j` to equal
`s_B(t)`, whose clock-8 value drops below it inside the horizon. -/
theorem not_oorWitness_B (t : ℕ) :
    ¬ CollatzConjecture.TriplingSparseObstruction.oorWitness (45184906 + 95551488 * t) := by
  intro h
  obtain ⟨j, hj, -, hsurv⟩ := h
  have hsrc : 615 + 576 * j = 180739623 + 382205952 * t := by omega
  have h28 : 28 ≤ (615 + 576 * j).size := by rw [hsrc]; exact b_size t
  have h8 := hsurv 8 (by omega)
  rw [hsrc] at h8
  have hd := b_drop t
  omega

end CollatzConjecture.Ratio34Helper
