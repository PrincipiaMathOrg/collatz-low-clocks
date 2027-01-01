import Collatz.Community.Ledger.PairChainHeightCore

/- Pair-chain tower-jump, parity/mod slice
   (lean-7fc5e44b7429), deepening
   PairChainHeightCore: parent and target are odd
   with fixed mod-9 classes, the height source is
   2 mod 3, and height zero is exactly even k.
   NOT established: pair-chain rule, absorption,
   shortcut identification, StepOnS. Collatz is not
   proved; remainder released open. -/

namespace PairChainParityCore

theorem parent_odd (k : ℕ) : Odd (576 * k + 39) := by
  refine ⟨288 * k + 19, by omega⟩

theorem target_odd (k : ℕ) : Odd (486 * k + 33) := by
  refine ⟨243 * k + 16, by omega⟩

theorem parent_mod_nine (k : ℕ) :
    (576 * k + 39) % 9 = 3 := by
  have h : 576 * k + 39 = 9 * (64 * k + 4) + 3 := by ring
  rw [h]
  omega

theorem target_mod_nine (k : ℕ) :
    (486 * k + 33) % 9 = 6 := by
  have h : 486 * k + 33 = 9 * (54 * k + 3) + 6 := by ring
  rw [h]
  omega

theorem source_mod_three (k : ℕ) :
    (243 * k + 17) % 3 = 2 := by
  have h : 243 * k + 17 = 3 * (81 * k + 5) + 2 := by ring
  rw [h]
  omega

theorem source_odd_iff_even (k : ℕ) :
    Odd (243 * k + 17) ↔ Even k := by
  constructor
  · rintro ⟨m, hm⟩
    rcases Nat.even_or_odd k with hk | hk
    · exact hk
    · obtain ⟨n, hn⟩ := hk
      exfalso
      omega
  · rintro ⟨m, hm⟩
    refine ⟨243 * m + 8, by omega⟩

theorem height_zero_iff_even {k h w : ℕ}
    (hw : Odd w) (hsrc : 243 * k + 17 = 2 ^ h * w) :
    h = 0 ↔ Even k := by
  constructor
  · intro hh
    rw [hh] at hsrc
    simp at hsrc
    rw [← source_odd_iff_even]
    rw [hsrc]
    exact hw
  · intro hk
    by_contra hh
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 :=
      ⟨h - 1, by omega⟩
    rw [pow_succ] at hsrc
    have hodd : Odd (243 * k + 17) :=
      (source_odd_iff_even k).mpr hk
    have heven : Even (243 * k + 17) := by
      rw [hsrc]
      exact ⟨2 ^ h' * w, by ring⟩
    exact (Nat.not_even_iff_odd.mpr hodd) heven

theorem not_dvd_three_source (k : ℕ) :
    ¬ 3 ∣ 243 * k + 17 := by
  intro hd
  obtain ⟨m, hm⟩ := hd
  have := source_mod_three k
  omega

theorem classes_package (k : ℕ) :
    Odd (576 * k + 39) ∧ Odd (486 * k + 33) ∧
    (576 * k + 39) % 9 = 3 ∧
    (486 * k + 33) % 9 = 6 ∧
    (243 * k + 17) % 3 = 2 :=
  ⟨parent_odd k, target_odd k, parent_mod_nine k,
   target_mod_nine k, source_mod_three k⟩

end PairChainParityCore
