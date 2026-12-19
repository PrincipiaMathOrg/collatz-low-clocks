import Mathlib
import Collatz.Community.Ledger.CgCompleteG1Assembly
import Collatz.Community.Ledger.CgCompleteG0Assembly
import Collatz.Community.Ledger.CgCompleteGm1Assembly
import Collatz.Community.Ledger.CgCompleteGm2Assembly

/-! c_g completeness all-g consumer dispatch (lean-5307cbdbf72e stage 3).
All four per-g assemblies landed before submission.
cg constants unchanged; hypotheses exactly as in the per-g assemblies. -/

namespace CgCompleteAll

open CgCompleteCommon

theorem k_bounds_all {g : ℤ} (hg : g = -2 ∨ g = -1 ∨ g = 0 ∨ g = 1)
    {ra rh da dh : ℕ} (hra : ra < 16)
    (hrh : rh < 16) (hda : da ∈ [1, 3, 5, 7]) (hdh : dh ∈ [1, 3, 5, 7]) :
    ∀ r ∈ keyPaths g ra rh da dh, 0 ≤ r.2.2 ∧ r.2.2 ≤ 4 := by
  rcases hg with rfl | rfl | rfl | rfl
  · exact CgCompleteGm2Assembly.k_bounds_of_ra_lt hra hrh hda hdh
  · exact CgCompleteGm1Assembly.k_bounds_of_ra_lt hra hrh hda hdh
  · exact CgCompleteG0Assembly.k_bounds_of_ra_lt hra hrh hda hdh
  · exact CgCompleteG1Assembly.k_bounds_of_ra_lt hra hrh hda hdh

theorem cg_le_cond_of_key_compact_all {g : ℤ}
    (hg : g = -2 ∨ g = -1 ∨ g = 0 ∨ g = 1)
    {ra rh da dh sa sh d4a d4h : ℕ} {p m : ℝ}
    (hra : ra < 16)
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
  rcases hg with rfl | rfl | rfl | rfl
  · exact CgCompleteGm2Assembly.cg_le_cond_of_key_compact hra hrh hda hdh
      hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteGm1Assembly.cg_le_cond_of_key_compact hra hrh hda hdh
      hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteG0Assembly.cg_le_cond_of_key_compact hra hrh hda hdh
      hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2
  · exact CgCompleteG1Assembly.cg_le_cond_of_key_compact hra hrh hda hdh
      hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1 hm2

theorem cg_le_cond_of_key_ray_all {g : ℤ}
    (hg : g = -2 ∨ g = -1 ∨ g = 0 ∨ g = 1)
    {ra rh da dh sa sh d4a d4h : ℕ} {p m : ℝ}
    (hra : ra < 16)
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
  rcases hg with rfl | rfl | rfl | rfl
  · exact CgCompleteGm2Assembly.cg_le_cond_of_key_ray hra hrh hda hdh
      hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteGm1Assembly.cg_le_cond_of_key_ray hra hrh hda hdh
      hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteG0Assembly.cg_le_cond_of_key_ray hra hrh hda hdh
      hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1
  · exact CgCompleteG1Assembly.cg_le_cond_of_key_ray hra hrh hda hdh
      hregime hd4a hd4h hgate hp0 hp1 hp23 hlo hhi hcnt hm1

end CgCompleteAll
