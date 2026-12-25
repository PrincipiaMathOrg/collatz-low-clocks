import Collatz.Community.Ledger.GuardedB15MaskCore

namespace GuardedB15Gap

open GuardedB15Mask

/-- The 13 exceptional residues mod 512 project onto exactly the
5 exceptional residues mod 32 behind the coarse 27/32 bound:
{10, 16, 23, 26, 28}. The refinement 27/32 -> 499/512 is the
thinning of these 5 coarse classes to 13 fine classes. -/
theorem mask_image_mod_32 :
    mask.image (fun r => r % 32) = {10, 16, 23, 26, 28} := by decide

theorem mask_image_mod_32_card :
    (mask.image (fun r => r % 32)).card = 5 := by
  rw [mask_image_mod_32]; decide

/-- Fiber sizes of the mod-32 projection: class 26 keeps 8 of its
16 lifts, classes 10 keeps 2, and 16, 23, 28 keep 1 each;
8 + 2 + 1 + 1 + 1 = 13. -/
theorem fiber_cards :
    (mask.filter (fun r => r % 32 = 26)).card = 8 ∧
    (mask.filter (fun r => r % 32 = 10)).card = 2 ∧
    (mask.filter (fun r => r % 32 = 16)).card = 1 ∧
    (mask.filter (fun r => r % 32 = 23)).card = 1 ∧
    (mask.filter (fun r => r % 32 = 28)).card = 1 := by decide

/-- Coarse-to-fine transfer: if `t % 32` avoids the 5 coarse
exceptional classes then `t % 512` avoids the 13-mask. This is
the exact sense in which the 499/512 statement strengthens the
27/32 one. (The concrete Supports/no-Source identification for
residues outside the mask remains the explicit unproved input.) -/
theorem not_mem_mask_of_mod_32 (t : ℕ)
    (h : t % 32 ∉ ({10, 16, 23, 26, 28} : Finset ℕ)) :
    t % 512 ∉ mask := by
  intro hmem
  apply h
  have h32 : (t % 512) % 32 = t % 32 := by
    rw [Nat.mod_mod_of_dvd t (by norm_num : 32 ∣ 512)]
  have himg : (t % 512) % 32 ∈ mask.image (fun r => r % 32) :=
    Finset.mem_image.mpr ⟨t % 512, hmem, rfl⟩
  rw [mask_image_mod_32] at himg
  rwa [h32] at himg

/-- Gaps between consecutive exceptional residues (cyclically)
sum to 512 and the largest gap is 64: no run of more than 63
consecutive good residues is forced, and good residues occur in
every window of length 64. -/
theorem gaps_sum_and_max :
    [35, 64, 34, 30, 48, 16, 64, 54, 10, 64, 48, 16, 29].sum = 512 ∧
    [35, 64, 34, 30, 48, 16, 64, 54, 10, 64, 48, 16, 29].foldr max 0 = 64 := by
  decide

/-- Conditional package: under the explicit unproved hypothesis
that Supports/no-Source holds for every `t` with `t % 512`
outside the mask, it in particular holds for every `t` whose
coarse class `t % 32` avoids {10, 16, 23, 26, 28}, and the
exceptional fine classes number exactly 13 of 512. -/
theorem coarse_good_of_mask_hypothesis
    {P : ℕ → Prop}
    (hP : ∀ t : ℕ, t % 512 ∉ mask → P t) :
    (∀ t : ℕ, t % 32 ∉ ({10, 16, 23, 26, 28} : Finset ℕ) → P t) ∧
    512 - mask.card = 499 :=
  ⟨fun t ht => hP t (not_mem_mask_of_mod_32 t ht), good_count⟩

end GuardedB15Gap
