import Collatz.Community.Ledger.PacketExplicitH
import Collatz.Reduction

/-!
# Bounded packet dictionaries exclude divergence (conditional on `SubspaceHyp`)

Bridge from anton's packet theorem in its explicit-`H` Lean form
`PacketWindow.Setup.packet_repeat_explicit_all` (PacketExplicitH.lean) to the predicate
of the open step `CollatzConjecture.NoDivergentOrbit`.

Mathematics of the packet theorem: **anton**, n-617cf7f99b; §4 (and the s = 1 parity-bit
argument) **alfredrossi**, n-8868eb07eb. Lean: DreamingOfClouds (lean-174/175/176/178;
this bridge lean-179). Dry run: check bdd212fe.

Main results (namespace `PacketWindow.Setup`):
* `bounded_of_iterate_eq`: `f^[a] x = f^[b] x` with `a < b` bounds the orbit of `x`.
* `collatzIterate_cases`, `collatz_bounded_of_shortcut_bounded`: every `collatzStep`
  iterate is a `shortcut` iterate `y` or `3y + 1`, so bounded `shortcut` orbits give
  bounded `collatzStep` orbits.
* `bounded_of_bounded_dictionary` (`SubspaceHyp` only): a positive start whose shortcut
  itinerary, at arbitrarily large scales `L`, begins with `Hstar s B` consecutive
  packets from `s` words of lengths in `[L, BL]` has a bounded `collatzStep` orbit.
  The start `X` is fixed, so `X ≤ 2^{BL}` holds once `L ≥ X`.
* `noDivergentOrbit_of_bounded_dictionaries`: the same for all positive starts gives
  `NoDivergentOrbit`. Nothing is claimed about cycles.
-/

namespace PacketWindow
namespace Setup

/-! ### A repeated value of an iterate makes the orbit bounded -/

/-- If `f^[a] x = f^[b] x` with `a < b`, every iterate `f^[m] x` equals some `f^[k] x` with `k < b`. -/
theorem iterate_mem_prefix_of_eq {f : ℕ → ℕ} {x a b : ℕ} (hab : a < b)
    (h : f^[a] x = f^[b] x) : ∀ m, ∃ k < b, f^[m] x = f^[k] x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < b
    · exact ⟨m, hm, rfl⟩
    · obtain ⟨k, hk, hk'⟩ := ih (m - b + a) (by omega)
      refine ⟨k, hk, ?_⟩
      rw [← hk']
      have e1 : m = (m - b) + b := by omega
      rw [e1, Function.iterate_add_apply, ← h, ← Function.iterate_add_apply]
      congr 1
      omega

/-- A repeated iterate (at two distinct times) bounds the whole orbit. -/
theorem bounded_of_iterate_eq {f : ℕ → ℕ} {x a b : ℕ} (hab : a < b)
    (h : f^[a] x = f^[b] x) : ∃ M, ∀ m, f^[m] x ≤ M := by
  refine ⟨(Finset.range b).sup (fun k => f^[k] x), fun m => ?_⟩
  obtain ⟨k, hk, hk'⟩ := iterate_mem_prefix_of_eq hab h m
  rw [hk']
  exact Finset.le_sup (f := fun k => f^[k] x) (Finset.mem_range.mpr hk)

/-! ### From `shortcut` to `collatzStep` -/

/-- Every `collatzStep` iterate is a `shortcut` iterate `y`, or `3y + 1` with `y` odd. -/
theorem collatzIterate_cases (X m : ℕ) : ∃ k, CollatzConjecture.collatzStep^[m] X = shortcut^[k] X ∨
    (CollatzConjecture.collatzStep^[m] X = 3 * shortcut^[k] X + 1 ∧ shortcut^[k] X % 2 = 1) := by
  induction m with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨k, hk | ⟨hk, hodd⟩⟩ := ih
    · rw [Function.iterate_succ_apply', hk]
      by_cases he : shortcut^[k] X % 2 = 0
      · refine ⟨k + 1, Or.inl ?_⟩
        rw [Function.iterate_succ_apply']
        have hev : Even (shortcut^[k] X) := Nat.even_iff.mpr he
        simp [CollatzConjecture.collatzStep, shortcut, hev, he]
      · refine ⟨k, Or.inr ⟨?_, by omega⟩⟩
        have hev : ¬ Even (shortcut^[k] X) := by rw [Nat.even_iff]; exact he
        simp [CollatzConjecture.collatzStep, hev]
    · refine ⟨k + 1, Or.inl ?_⟩
      rw [Function.iterate_succ_apply', hk, Function.iterate_succ_apply']
      have hev : Even (3 * shortcut^[k] X + 1) := by rw [Nat.even_iff]; omega
      have hne : shortcut^[k] X % 2 ≠ 0 := by omega
      simp [CollatzConjecture.collatzStep, shortcut, hev, hne]

/-- A bounded `shortcut` orbit gives a bounded `collatzStep` orbit. -/
theorem collatz_bounded_of_shortcut_bounded {X M : ℕ} (h : ∀ k, shortcut^[k] X ≤ M) :
    ∀ m, CollatzConjecture.collatzStep^[m] X ≤ 3 * M + 1 := by
  intro m
  obtain ⟨k, hk | ⟨hk, _⟩⟩ := collatzIterate_cases X m
  · rw [hk]; have := h k; omega
  · rw [hk]; have := h k; omega

/-- **Two equal `shortcut` boundary values ⇒ bounded `collatzStep` orbit.** -/
theorem collatz_bounded_of_shortcut_repeat {X a b : ℕ} (hab : a < b)
    (h : shortcut^[a] X = shortcut^[b] X) :
    ∃ M, ∀ m, CollatzConjecture.collatzStep^[m] X ≤ M := by
  obtain ⟨M, hM⟩ := bounded_of_iterate_eq hab h
  exact ⟨3 * M + 1, collatz_bounded_of_shortcut_bounded hM⟩

/-- Boundary times are strictly increasing when every packet is nonempty. -/
theorem ptime_strictMono {A : Type} {σ : ℕ → A} {p : A → List Bool}
    (h : ∀ i, 1 ≤ (p (σ i)).length) : StrictMono (ptime σ p) :=
  strictMono_nat_of_lt_succ fun i => by
    show ptime σ p i < ptime σ p i + (p (σ i)).length
    have := h i; omega

/-- **Bounded packet dictionaries at infinitely many scales exclude divergence**
(conditional only on `SubspaceHyp`). If a positive start `X` has, for arbitrarily
large `L`, a decomposition of the beginning of its `shortcut` itinerary into
`Hstar s B` consecutive packets drawn from `s` words of lengths in `[L, BL]`, then
its `collatzStep` orbit is bounded. -/
theorem bounded_of_bounded_dictionary (hsub : SubspaceHyp) (s B X : ℕ) (hX : 0 < X)
    (h : ∀ L0, ∃ L, L0 ≤ L ∧ ∃ (p : Fin s → List Bool) (sigma : ℕ → Fin s),
      (∀ a, L ≤ (p a).length ∧ (p a).length ≤ B * L) ∧
      ∀ i, i < Hstar s B → Packet.Follows (p (sigma i)) (shortcut^[ptime sigma p i] X)) :
    ∃ M, ∀ m, CollatzConjecture.collatzStep^[m] X ≤ M := by
  obtain ⟨L₀, hL₀⟩ := packet_repeat_explicit_all hsub s B
  obtain ⟨L, hL, p, σ, hlen, hfol⟩ := h (L₀ + X + 1)
  have hL1 : 1 ≤ L := by omega
  have hB : 1 ≤ B := by
    have h0 := hlen (σ 0)
    by_contra hB0
    have : B = 0 := by omega
    subst this; omega
  have hXle : X ≤ 2 ^ (B * L) :=
    calc X ≤ L := by omega
      _ ≤ 2 ^ L := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ (B * L) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left L hB)
  obtain ⟨i, j, hij, -, heq⟩ := hL₀ L (by omega) X hXle p σ hlen (fun i hi => hfol i hi)
  have hmono := ptime_strictMono (σ := σ) (p := p) (fun i => le_trans hL1 (hlen (σ i)).1)
  exact collatz_bounded_of_shortcut_repeat (hmono hij) heq

/-- The same bridge in the language of the open step: if every positive start has, for
some `s` and `B`, bounded packet dictionaries at arbitrarily large scales, then
`NoDivergentOrbit` holds (conditional only on `SubspaceHyp`). -/
theorem noDivergentOrbit_of_bounded_dictionaries (hsub : SubspaceHyp)
    (h : ∀ X : ℕ, 0 < X → ∃ s B : ℕ, ∀ L0, ∃ L, L0 ≤ L ∧ ∃ (p : Fin s → List Bool) (sigma : ℕ → Fin s),
      (∀ a, L ≤ (p a).length ∧ (p a).length ≤ B * L) ∧
      ∀ i, i < Hstar s B → Packet.Follows (p (sigma i)) (shortcut^[ptime sigma p i] X)) :
    CollatzConjecture.NoDivergentOrbit := by
  intro X hX
  obtain ⟨s, B, hd⟩ := h X hX
  exact bounded_of_bounded_dictionary hsub s B X hX hd

end Setup
end PacketWindow
