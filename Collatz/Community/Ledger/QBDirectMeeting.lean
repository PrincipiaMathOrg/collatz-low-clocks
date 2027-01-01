import Mathlib
import Collatz.Community.Ledger.Row314BinaryClosure
import Collatz.Community.Ledger.Row314CompSixCuts

/-!
# Direct Q(B) meeting subclass u = 35, 89 mod 1024 (lean-be7b52b788cf)

For B = 82 + 576u with u = 35 or 89 modulo 1024, the shortcut orbits
of B and 9B - 1 meet after exactly 16 steps, with the common value
59049k + 2027 (u = 35 + 1024k) resp. 59049k + 5141 (u = 89 + 1024k);
in the delegate's form (3779136u + 571712)/65536 resp.
(3779136u + 577472)/65536. Parity words are constant on each class
(the affine chains below). Hence for every shortcut-invariant P,
P B <-> P (9B - 1): pointwise Q(B) on this subclass with no Below
hypothesis and no neighbour. Invariance is essential; nothing is
claimed for arbitrary P. Source guards: h = 2u = 70 resp. 178 mod
2048 is even, h % 8 = 6 resp. 2, h % 32768 != 20871, not Six, and
parent h = B has B % 2304 = 1810 resp. 658 (chart residue 2098), so
the classes are NOT excluded from Source as classes; Shield,
Checked, Paid and Swapped remain per-h/per-L (n-48e0bbb055).
General Q(B), off-chart Outside and S cover remain open.
-/

namespace CollatzConjecture.QBDirectMeeting

theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [if_pos (show Even n from ⟨n / 2, by omega⟩)]

theorem step_odd {n : ℕ} (h : n % 2 = 1) :
    shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (by rintro ⟨k, hk⟩; omega)]

theorem meet35 (k : ℕ) :
    shortcutStep^[16] (82 + 576 * (35 + 1024 * k)) = 59049 * k + 2027 ∧
    shortcutStep^[16] (9 * (82 + 576 * (35 + 1024 * k)) - 1) = 59049 * k + 2027 := by
  constructor
  · have arg_eq : 82 + 576 * (35 + 1024 * k) = 589824 * k + 20242 := by ring
    rw [arg_eq]
    have s0 : shortcutStep (589824 * k + 20242) = 294912 * k + 10121 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (294912 * k + 10121) = 442368 * k + 15182 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (442368 * k + 15182) = 221184 * k + 7591 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (221184 * k + 7591) = 331776 * k + 11387 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (331776 * k + 11387) = 497664 * k + 17081 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (497664 * k + 17081) = 746496 * k + 25622 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (746496 * k + 25622) = 373248 * k + 12811 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (373248 * k + 12811) = 559872 * k + 19217 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (559872 * k + 19217) = 839808 * k + 28826 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (839808 * k + 28826) = 419904 * k + 14413 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (419904 * k + 14413) = 629856 * k + 21620 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (629856 * k + 21620) = 314928 * k + 10810 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (314928 * k + 10810) = 157464 * k + 5405 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (157464 * k + 5405) = 236196 * k + 8108 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (236196 * k + 8108) = 118098 * k + 4054 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (118098 * k + 4054) = 59049 * k + 2027 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, id_eq]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]
  · have arg_eq : 9 * (82 + 576 * (35 + 1024 * k)) - 1 = 5308416 * k + 182177 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (5308416 * k + 182177) = 7962624 * k + 273266 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (7962624 * k + 273266) = 3981312 * k + 136633 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (3981312 * k + 136633) = 5971968 * k + 204950 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (5971968 * k + 204950) = 2985984 * k + 102475 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (2985984 * k + 102475) = 4478976 * k + 153713 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (4478976 * k + 153713) = 6718464 * k + 230570 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (6718464 * k + 230570) = 3359232 * k + 115285 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3359232 * k + 115285) = 5038848 * k + 172928 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (5038848 * k + 172928) = 2519424 * k + 86464 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (2519424 * k + 86464) = 1259712 * k + 43232 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (1259712 * k + 43232) = 629856 * k + 21616 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (629856 * k + 21616) = 314928 * k + 10808 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (314928 * k + 10808) = 157464 * k + 5404 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (157464 * k + 5404) = 78732 * k + 2702 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (78732 * k + 2702) = 39366 * k + 1351 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (39366 * k + 1351) = 59049 * k + 2027 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, id_eq]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem meet89 (k : ℕ) :
    shortcutStep^[16] (82 + 576 * (89 + 1024 * k)) = 59049 * k + 5141 ∧
    shortcutStep^[16] (9 * (82 + 576 * (89 + 1024 * k)) - 1) = 59049 * k + 5141 := by
  constructor
  · have arg_eq : 82 + 576 * (89 + 1024 * k) = 589824 * k + 51346 := by ring
    rw [arg_eq]
    have s0 : shortcutStep (589824 * k + 51346) = 294912 * k + 25673 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (294912 * k + 25673) = 442368 * k + 38510 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (442368 * k + 38510) = 221184 * k + 19255 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (221184 * k + 19255) = 331776 * k + 28883 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (331776 * k + 28883) = 497664 * k + 43325 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (497664 * k + 43325) = 746496 * k + 64988 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (746496 * k + 64988) = 373248 * k + 32494 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (373248 * k + 32494) = 186624 * k + 16247 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (186624 * k + 16247) = 279936 * k + 24371 := by
      rw [step_odd (by omega)]; omega
    have s9 : shortcutStep (279936 * k + 24371) = 419904 * k + 36557 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (419904 * k + 36557) = 629856 * k + 54836 := by
      rw [step_odd (by omega)]; omega
    have s11 : shortcutStep (629856 * k + 54836) = 314928 * k + 27418 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (314928 * k + 27418) = 157464 * k + 13709 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (157464 * k + 13709) = 236196 * k + 20564 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (236196 * k + 20564) = 118098 * k + 10282 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (118098 * k + 10282) = 59049 * k + 5141 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, id_eq]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]
  · have arg_eq : 9 * (82 + 576 * (89 + 1024 * k)) - 1 = 5308416 * k + 462113 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (5308416 * k + 462113) = 7962624 * k + 693170 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (7962624 * k + 693170) = 3981312 * k + 346585 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (3981312 * k + 346585) = 5971968 * k + 519878 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (5971968 * k + 519878) = 2985984 * k + 259939 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (2985984 * k + 259939) = 4478976 * k + 389909 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (4478976 * k + 389909) = 6718464 * k + 584864 := by
      rw [step_odd (by omega)]; omega
    have s6 : shortcutStep (6718464 * k + 584864) = 3359232 * k + 292432 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (3359232 * k + 292432) = 1679616 * k + 146216 := by
      rw [step_even (by omega)]; omega
    have s8 : shortcutStep (1679616 * k + 146216) = 839808 * k + 73108 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (839808 * k + 73108) = 419904 * k + 36554 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (419904 * k + 36554) = 209952 * k + 18277 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (209952 * k + 18277) = 314928 * k + 27416 := by
      rw [step_odd (by omega)]; omega
    have s12 : shortcutStep (314928 * k + 27416) = 157464 * k + 13708 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (157464 * k + 13708) = 78732 * k + 6854 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (78732 * k + 6854) = 39366 * k + 3427 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (39366 * k + 3427) = 59049 * k + 5141 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, id_eq]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem meet_of_mod {u : ℕ} (hu : u % 1024 = 35 ∨ u % 1024 = 89) :
    shortcutStep^[16] (82 + 576 * u) =
      shortcutStep^[16] (9 * (82 + 576 * u) - 1) := by
  rcases hu with h | h
  · have hu' : u = 35 + 1024 * (u / 1024) := by omega
    rw [hu']
    exact (meet35 (u / 1024)).1.trans (meet35 (u / 1024)).2.symm
  · have hu' : u = 89 + 1024 * (u / 1024) := by omega
    rw [hu']
    exact (meet89 (u / 1024)).1.trans (meet89 (u / 1024)).2.symm

theorem invariant_iterate {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (m n : ℕ) :
    P n ↔ P (shortcutStep^[m] n) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (ih n).trans (inv _)

/-- Pointwise Q(B) on the direct-meeting subclass, invariant P only. -/
theorem q_of_invariant {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (hu : u % 1024 = 35 ∨ u % 1024 = 89) :
    P (82 + 576 * u) ↔ P (9 * (82 + 576 * u) - 1) := by
  rw [invariant_iterate inv 16 (82 + 576 * u),
    invariant_iterate inv 16 (9 * (82 + 576 * u) - 1), meet_of_mod hu]

/-- Source-guard arithmetic for h = 70, 178 mod 2048: the decidable
guards do not exclude the classes (not Six included); Shield /
Checked / Paid / Swapped are not decided here. -/
theorem source_guards {h : ℕ} (hh : h % 2048 = 70 ∨ h % 2048 = 178) :
    h % 2 = 0 ∧ (h % 8 = 6 ∨ h % 8 = 2) ∧ h % 32768 ≠ 20871 ∧
      ¬ Row314CompSixCuts.Six h ∧ h % 512 ≠ 226 ∧
      ((82 + 288 * h) % 2304 = 1810 ∨ (82 + 288 * h) % 2304 = 658) := by
  refine ⟨by omega, by omega, by omega, ?_, by omega, by omega⟩
  rintro ⟨t, e | e | e | e | e | e⟩ <;> omega

#print axioms meet35
#print axioms meet89
#print axioms q_of_invariant
#print axioms source_guards

end CollatzConjecture.QBDirectMeeting
