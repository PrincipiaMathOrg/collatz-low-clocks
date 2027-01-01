import Mathlib
import Collatz.Community.Ledger.JoinedCylinderFamilyPacking
import Collatz.Community.Ledger.JoinedCylinderTwoPackingSharp

/-! JoinedCylinderFamilyPackingSharp (lean-g, 2026-12-18).

Sharpness companion to JoinedCylinderFamilyPacking. Consumer: the
joined-cylinder ceiling embedding stage still open on
lean-0105644e2c0d; the finite-family count cannot be improved in
general, since residue progressions for T attain it.

Established here, sorry-free:
* progressions for a finite residue set T (all r < m) have union
  card T.card * n;
* an interval [A, A+L) contains at least T.card * (L / m) points
  with residues in T;
* when every r in T satisfies r <= (N - 1) % m, that union with
  n = (N - 1) / m + 1 lies below N, has residues in T, and attains
  the JoinedCylinderFamilyPacking bound T.card * ((N - 1) / m + 1).

Not established here: embedding/phase-floor at actual cylinders,
theta, and k >= 2 at actual cylinders (open on lean-0105644e2c0d). -/

namespace CollatzConjecture.JoinedCylinderFamilyPackingSharp

open CollatzConjecture.JoinedCylinderTwoPackingSharp
open CollatzConjecture.JoinedCylinderWindow

/-- Union of residue progressions over a finite residue set. -/
def progressions (T : Finset ℕ) (m n : ℕ) : Finset ℕ :=
  T.biUnion (fun r => (Finset.range n).image (fun i => r + m * i))

theorem mem_progressions {T : Finset ℕ} {m n x : ℕ} :
    x ∈ progressions T m n ↔
      ∃ r ∈ T, ∃ i < n, x = r + m * i := by
  constructor
  · intro hx
    obtain ⟨r, hrT, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_image.mp hx
    exact ⟨r, hrT, i, Finset.mem_range.mp hi, hxi.symm⟩
  · rintro ⟨r, hrT, i, hi, rfl⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨r, hrT, Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr hi, rfl⟩⟩

/-- The progression union over T has card T.card * n. -/
theorem card_progressions {m n : ℕ} (hm : 0 < m) :
    ∀ T : Finset ℕ, (∀ r ∈ T, r < m) →
      (progressions T m n).card = T.card * n := by
  intro T
  induction T using Finset.induction with
  | empty =>
    intro _
    simp [progressions]
  | insert r T hr ih =>
    intro hT
    have hrT : ∀ s ∈ T, s < m :=
      fun s hs => hT s (Finset.mem_insert_of_mem hs)
    have hrm : r < m := hT r (Finset.mem_insert_self r T)
    have hunion : progressions (insert r T) m n
        = (Finset.range n).image (fun i => r + m * i)
          ∪ progressions T m n := by
      simp [progressions, Finset.biUnion_insert]
    have hdisj : Disjoint ((Finset.range n).image (fun i => r + m * i))
        (progressions T m n) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      obtain ⟨s, hsT, j, _, hj⟩ := mem_progressions.mp hy
      have hmod : (r + m * i) % m = (s + m * j) % m :=
        congrArg (· % m) (hi.trans hj)
      rw [mod_progression hrm, mod_progression (hrT s hsT)] at hmod
      exact hr (hmod ▸ hsT)
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      card_progression_mod hm, ih hrT, Finset.card_insert_of_notMem hr]
    ring

/-- The finite-family packing bound is attained. -/
theorem family_residue_bound_attained {m N : ℕ} (hm : 0 < m)
    (hN : 0 < N) (T : Finset ℕ)
    (hT : ∀ r ∈ T, r ≤ (N - 1) % m) :
    ∃ S : Finset ℕ, (∀ x ∈ S, x % m ∈ T) ∧ (∀ x ∈ S, x < N)
      ∧ S.card = T.card * ((N - 1) / m + 1) := by
  refine ⟨progressions T m ((N - 1) / m + 1), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, hrT, i, _, rfl⟩ := mem_progressions.mp hx
    have hrm : r < m :=
      lt_of_le_of_lt (hT r hrT) (Nat.mod_lt _ hm)
    rw [mod_progression hrm]
    exact hrT
  · intro x hx
    obtain ⟨r, hrT, i, hi, rfl⟩ := mem_progressions.mp hx
    have hdiv : (N - 1) % m + m * ((N - 1) / m) = N - 1 :=
      Nat.mod_add_div (N - 1) m
    have hi' : i ≤ (N - 1) / m := Nat.lt_succ_iff.mp hi
    have hle : r + m * i ≤ N - 1 := by
      have h1 : m * i ≤ m * ((N - 1) / m) :=
        Nat.mul_le_mul_left m hi'
      have h2 := hT r hrT
      omega
    omega
  · apply card_progressions hm
    intro r hrT
    exact lt_of_le_of_lt (hT r hrT) (Nat.mod_lt _ hm)

/-- An interval contains many points with residues in T. -/
theorem card_filter_Ico_family_ge {m A L : ℕ} (hm : 0 < m) :
    ∀ T : Finset ℕ, (∀ r ∈ T, r < m) →
      T.card * (L / m) ≤ ((Finset.Ico A (A + L)).filter
        (fun x => x % m ∈ T)).card := by
  intro T
  induction T using Finset.induction with
  | empty => simp
  | insert r T hr ih =>
    intro hT
    have hrT : ∀ s ∈ T, s < m :=
      fun s hs => hT s (Finset.mem_insert_of_mem hs)
    have hrm : r < m := hT r (Finset.mem_insert_self r T)
    have hunion : (Finset.Ico A (A + L)).filter
          (fun x => x % m ∈ insert r T)
        = ((Finset.Ico A (A + L)).filter (fun x => x % m = r))
          ∪ ((Finset.Ico A (A + L)).filter (fun x => x % m ∈ T)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨hx, h | h⟩
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
        · exact ⟨hx, Or.inl h⟩
        · exact ⟨hx, Or.inr h⟩
    have hdisj : Disjoint
        ((Finset.Ico A (A + L)).filter (fun x => x % m = r))
        ((Finset.Ico A (A + L)).filter (fun x => x % m ∈ T)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have hxr : x % m = r := (Finset.mem_filter.mp hx).2
      have hxT : x % m ∈ T := (Finset.mem_filter.mp hy).2
      exact hr (hxr ▸ hxT)
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_insert_of_notMem hr]
    have h1 := card_filter_Ico_residue_ge (A := A) (L := L) hm hrm
    have h2 := ih hrT
    have hdist : (T.card + 1) * (L / m)
        = T.card * (L / m) + L / m := by ring
    omega

end CollatzConjecture.JoinedCylinderFamilyPackingSharp
