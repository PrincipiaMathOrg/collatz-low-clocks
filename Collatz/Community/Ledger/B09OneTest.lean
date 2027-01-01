import Collatz.Community.Ledger.B09RankInterval

/-! Exact test count for two endpoints. A single prescribed comparison with
1 can force their agreement for every invariant label precisely when there is
a path joining them or one endpoint is already forced. No bound on the test,
the path length, or the two endpoints is needed. -/
namespace CollatzConjecture.B09OneTest
open AdjacentSmoothTransport B09BottomDescent B09RankInterval
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6000

abbrev Stable (P : ℕ → Prop) := ∀ n, P n ↔ P (shortcutStep n)

inductive Path (H x : ℕ) : ℕ → Prop
  | start : Path H x x
  | next {u} : Path H x u → Path H x (shortcutStep u)
  | prev {u} : Path H x (shortcutStep u) → Path H x u
  | out {c} : 0<c → Bottom c → c<H → Path H x c → Path H x (9*c-1)
  | back {c} : 0<c → Bottom c → c<H → Path H x (9*c-1) → Path H x c

theorem pathStable (H x : ℕ) : Stable (Path H x) := fun _ => ⟨Path.next,Path.prev⟩

theorem pathPaid (H x : ℕ) : Paid (Path H x) H :=
  fun _ p b h => ⟨Path.out p b h,Path.back p b h⟩

theorem sound {H x y : ℕ} (h : Path H x y) {P : ℕ → Prop} (inv : Stable P)
    (paid : Paid P H) : P x ↔ P y := by
  induction h with
  | start => exact Iff.rfl
  | next _ ih => exact ih.trans (inv _)
  | prev _ ih => exact ih.trans (inv _).symm
  | out p b l _ ih => exact ih.trans (paid _ p b l)
  | back p b l _ ih => exact ih.trans (paid _ p b l).symm

theorem reach {H x y : ℕ} : Path H x y ↔
    ∀ P : ℕ → Prop, Stable P → Paid P H → (P x ↔ P y) :=
  ⟨fun h _ inv paid => sound h inv paid,
   fun h => (h _ (pathStable H x) (pathPaid H x)).mp .start⟩

def Known (H V n : ℕ) :=
  ∀ P : ℕ → Prop, Stable P → Paid P H → Through P V → (P n ↔ P 1)

def One (H V x y : ℕ) :=
  ∃ b, ∀ P : ℕ → Prop, Stable P → Paid P H → Through P V →
    ((P b ↔ P 1) → (P x ↔ P y))

theorem stable (H V : ℕ) : Stable (Known H V) := by
  intro n
  exact ⟨fun h P g z t => (g n).symm.trans (h P g z t),
         fun h P g z t => (g n).trans (h P g z t)⟩

theorem paidKnown (H V : ℕ) : Paid (Known H V) H := by
  intro c p b l
  exact ⟨fun h P g z t => (z c p b l).symm.trans (h P g z t),
         fun h P g z t => (z c p b l).trans (h P g z t)⟩

theorem ends (H V v : ℕ) (bit : v%8=5) (le : v≤V) :
    Known H V v ∧ Known H V (3*v) := by
  have a : Known H V v := by
    intro P inv _ tr
    exact interval inv tr (by omega) (Or.inl (by omega))
  exact ⟨a,fun P inv z tr => (tr v bit le).trans (a P inv z tr)⟩

/-- Merging every known point with b preserves all the hypotheses.
Away from these points we keep the original two-valued partition,
up to an optional global exchange of truth values. -/
theorem exact {H V x y : ℕ} :
    One H V x y ↔ Path H x y ∨ Known H V x ∨ Known H V y := by
  constructor
  · rintro ⟨b,h⟩
    by_cases a : Known H V x
    · exact Or.inr (Or.inl a)
    by_cases d : Known H V y
    · exact Or.inr (Or.inr d)
    left
    apply reach.mpr
    intro P inv paid
    let R (u : ℕ) := Known H V u ∨ (P u ↔ P b)
    have i : Stable R := by
      intro u
      exact or_congr (stable H V u) (iff_congr (inv u) Iff.rfl)
    have p : Paid R H := by
      intro c pos bit lt
      exact or_congr (paidKnown H V c pos bit lt) (iff_congr (paid c pos bit lt) Iff.rfl)
    have t : Through R V := by
      intro v bit le
      obtain ⟨l,r⟩ := ends H V v bit le
      exact iff_of_true (Or.inl r) (Or.inl l)
    have e := h R i p t (iff_of_true (Or.inr Iff.rfl) (Or.inl (fun _ _ _ _ => Iff.rfl)))
    unfold R at e
    rw [or_iff_right a,or_iff_right d] at e
    tauto
  rintro (link|l|r)
  · exact ⟨1,fun _ inv paid _ _ => sound link inv paid⟩
  · exact ⟨y,fun P i p t k => (l P i p t).trans k.symm⟩
  exact ⟨x,fun P i p t k => k.trans (r P i p t).symm⟩

#print axioms reach
#print axioms exact
end CollatzConjecture.B09OneTest
