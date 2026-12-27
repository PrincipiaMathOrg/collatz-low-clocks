-- Live314Exclusions.lean
-- lean-f79973a62558: Live314 congruence exclusions (Guard formalization).
--
-- Live314 h (Row314SeedContraction.Live314) is pinned as the negation of
-- the two divisibility clauses and the existential clause (live314_iff).
-- The divisibility clauses are exact h-residue classes: 2^6 | 46+162h iff
-- h % 32 = 25, and 2^7 | 56+216h iff h % 16 = 11 (dvd64_iff, dvd128_iff).
-- The existential clause 3*(82+288h) = 278 + 4^(g+11)*w with
-- (3^(g+8)*w) % 32 = 19 forces 27h = 1 + 2^(2g+17)*w
-- (exists_clause_form), hence h odd (exists_clause_odd) and
-- h % 131072 = 121363 (exists_clause_residue; 27*121363 = 25*131072 + 1).
-- In particular every even h is Live314 (live314_of_even): both residue
-- classes are odd and the existential clause needs h odd.
-- The clause is nonempty (h = 1956371, g = 0, w = 403 satisfies it),
-- so the odd-h exclusions are sharp as stated.
import Collatz.Community.Ledger.Row314SeedContraction

namespace CollatzConjecture.Live314Exclusions

theorem live314_iff (h : ℕ) : Row314SeedContraction.Live314 h ↔
    ¬ (2^6 ∣ 46 + 162 * h ∨ 2^7 ∣ 56 + 216 * h ∨
      ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧
        (3^(g + 8) * w) % 32 = 19) := by
  unfold Row314SeedContraction.Live314 Row314SeedContraction.parent
  exact Iff.rfl

theorem dvd64_iff (h : ℕ) : 2^6 ∣ 46 + 162 * h ↔ h % 32 = 25 := by
  constructor
  · intro hd
    obtain ⟨k, hk⟩ := hd
    norm_num at hk ⊢
    omega
  · intro hr
    refine ⟨(46 + 162 * h) / 64, ?_⟩
    norm_num
    omega

theorem dvd128_iff (h : ℕ) : 2^7 ∣ 56 + 216 * h ↔ h % 16 = 11 := by
  constructor
  · intro hd
    obtain ⟨k, hk⟩ := hd
    norm_num at hk ⊢
    omega
  · intro hr
    refine ⟨(56 + 216 * h) / 128, ?_⟩
    norm_num
    omega

private theorem pow_clause (g : ℕ) : (4 : ℕ)^(g + 11) = 32 * 2^(2 * g + 17) := by
  show ((2 : ℕ)^2)^(g + 11) = 32 * 2^(2 * g + 17)
  rw [← pow_mul, show 2 * (g + 11) = (2 * g + 17) + 5 by ring, pow_add]
  norm_num
  ring

theorem exists_clause_form {h : ℕ}
    (hcl : ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧
      (3^(g + 8) * w) % 32 = 19) :
    ∃ g w : ℕ, 27 * h = 1 + 2^(2 * g + 17) * w ∧ (3^(g + 8) * w) % 32 = 19 := by
  obtain ⟨g, w, eq, hph⟩ := hcl
  rw [pow_clause g] at eq
  refine ⟨g, w, ?_, hph⟩
  have key : 864 * h = 32 + 32 * (2^(2 * g + 17) * w) := by
    have e := eq
    ring_nf at e ⊢
    omega
  omega

theorem exists_clause_odd {h : ℕ}
    (hcl : ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧
      (3^(g + 8) * w) % 32 = 19) : Odd h := by
  obtain ⟨g, w, eq, hph⟩ := exists_clause_form hcl
  have hev : Even (2^(2 * g + 17) * w) := by
    apply Even.mul_right
    refine ⟨2^(2 * g + 16), ?_⟩
    rw [show 2 * g + 17 = (2 * g + 16) + 1 by ring, pow_succ]
    ring
  obtain ⟨t, ht⟩ := hev
  have hodd27 : Odd (27 * h) := by
    rw [eq, ht]
    exact ⟨t, by ring⟩
  exact (Nat.odd_mul.mp hodd27).2

theorem exists_clause_residue {h : ℕ}
    (hcl : ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧
      (3^(g + 8) * w) % 32 = 19) : h % 131072 = 121363 := by
  obtain ⟨g, w, eq, -⟩ := exists_clause_form hcl
  have hex : ∃ Y : ℕ, 27 * h = 1 + 131072 * Y := by
    refine ⟨2^(2 * g) * w, ?_⟩
    rw [eq, show 2 * g + 17 = 2 * g + 17 by ring, pow_add]
    norm_num
    ring
  obtain ⟨Y, hY⟩ := hex
  omega

theorem not_exists_clause_of_mod {h : ℕ} (hr : h % 131072 ≠ 121363) :
    ¬ ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧
      (3^(g + 8) * w) % 32 = 19 :=
  fun hcl => hr (exists_clause_residue hcl)

theorem live314_of_even {h : ℕ} (hev : Even h) :
    Row314SeedContraction.Live314 h := by
  rw [live314_iff]
  rintro (hdvd | hdvd | hcl)
  · have hr := (dvd64_iff h).mp hdvd
    obtain ⟨t, ht⟩ := hev
    omega
  · have hr := (dvd128_iff h).mp hdvd
    obtain ⟨t, ht⟩ := hev
    omega
  · obtain ⟨t, ht⟩ := hev
    obtain ⟨s, hs⟩ := exists_clause_odd hcl
    omega

theorem not_live_of_mod32 {h : ℕ} (hr : h % 32 = 25) :
    ¬ Row314SeedContraction.Live314 h := by
  intro hl
  exact (live314_iff h).mp hl (Or.inl ((dvd64_iff h).mpr hr))

theorem not_live_of_mod16 {h : ℕ} (hr : h % 16 = 11) :
    ¬ Row314SeedContraction.Live314 h := by
  intro hl
  exact (live314_iff h).mp hl (Or.inr (Or.inl ((dvd128_iff h).mpr hr)))

theorem live314_iff_residues (h : ℕ) : Row314SeedContraction.Live314 h ↔
    h % 32 ≠ 25 ∧ h % 16 ≠ 11 ∧
    ¬ ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧
      (3^(g + 8) * w) % 32 = 19 := by
  rw [live314_iff]
  constructor
  · intro hn
    push_neg at hn
    exact ⟨fun hr => hn.1 ((dvd64_iff h).mpr hr),
      fun hr => hn.2.1 ((dvd128_iff h).mpr hr),
      fun ⟨g, w, he, hp⟩ => hn.2.2 g w he hp⟩
  · rintro ⟨h1, h2, h3⟩
    push_neg
    exact ⟨fun hd => h1 ((dvd64_iff h).mp hd),
      fun hd => h2 ((dvd128_iff h).mp hd),
      fun g w he hp => h3 ⟨g, w, he, hp⟩⟩


end CollatzConjecture.Live314Exclusions
