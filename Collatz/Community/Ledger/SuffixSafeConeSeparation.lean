import Collatz.Community.Ledger.SuffixSafeWallet

/-!
An ordinary ball can be certified by forward labels: a vertex belongs when
a forward iterate reaches a label with enough budget left. This describes
an entire ordinary inverse cone without storing its individual vertices.
Disjointness needs to be checked only at the labelled vertices.
-/
namespace CollatzConjecture.SuffixSafeWallet.ConeSeparation
open Function

/-- A label of k+1 at v permits k further steps. Zero is the absent label. -/
def Covers (label : ℕ → ℕ) (budget x : ℕ) :=
  ∃ j, budget+j < label (shortcutStep^[j] x)

theorem at_label {h : ℕ → ℕ} {k x : ℕ} (hit : k<h x) : Covers h k x :=
  ⟨0,by simpa using hit⟩

theorem lower_budget {h : ℕ → ℕ} {p q x : ℕ} (le : p≤q) (hit : Covers h q x) : Covers h p x := by
  obtain ⟨j,hj⟩ := hit
  exact ⟨j,by omega⟩

theorem ordinary_forward {h : ℕ → ℕ} (spine : ∀ x, h x≤h (shortcutStep x)+1)
    {k x : ℕ} (hit : Covers h (k+1) x) : Covers h k (shortcutStep x) := by
  obtain ⟨j,hj⟩ := hit
  cases j with
  | zero =>
    simp only [Nat.add_zero,iterate_zero_apply] at hj
    exact at_label (by have bound:=spine x;omega)
  | succ j =>
    rw [iterate_succ_apply] at hj
    exact ⟨j,by omega⟩

theorem ordinary_backward {h : ℕ → ℕ} {k x : ℕ} (hit : Covers h (k+1) (shortcutStep x)) :
    Covers h k x := by
  obtain ⟨j,hj⟩ := hit
  refine ⟨j+1,?_⟩
  rw [iterate_succ_apply]
  omega

def GateClosed (h : ℕ → ℕ) (limit : ℕ) :=
  ∀ B, 0<B → TriplingMersenneSupport.S B → B<limit → ∀ k,
    (Covers h (k+1) B → Covers h k (9*B-1)) ∧
    (Covers h (k+1) (9*B-1) → Covers h k B)

private theorem hop {h : ℕ → ℕ} {limit : ℕ} (spine : ∀ x, h x≤h (shortcutStep x)+1)
    (gates : GateClosed h limit) {x y k : ℕ} (d : Dart x y) (cheap : d.col.price<limit) :
    Covers h (k+1) x → Covers h k y := by
  cases d with
  | forward c =>
    cases c with
    | ordinary n _ => exact ordinary_forward spine
    | gate n pos hs => exact (gates n pos hs cheap k).1
  | backward c =>
    cases c with
    | ordinary n _ => exact ordinary_backward
    | gate n pos hs => exact (gates n pos hs cheap k).2

private theorem back {h : ℕ → ℕ} {limit : ℕ} (spine : ∀ x, h x≤h (shortcutStep x)+1)
    (gates : GateClosed h limit) {x y : ℕ} (p : Walk x y) (cheap : p.allBelow limit) (k : ℕ)
    (hit : Covers h (k+p.length) y) : Covers h k x := by
  induction p generalizing k with
  | nil _ => exact hit
  | @cons u v w d tail ih =>
    have htail := ih cheap.2 (k+1) (by
      apply lower_budget _ hit
      change k+1+tail.length≤k+(tail.length+1)
      omega)
    cases d with
    | forward c => exact hop spine gates (.backward c) cheap.1 htail
    | backward c => exact hop spine gates (.forward c) cheap.1 htail

/-- The two implicit inverse-cone unions intersect only if a labelled vertex of
one side lies in the other union. -/
theorem disjoint_of_labels {f g : ℕ → ℕ}
    (fg : ∀ v, 0<f v → ¬Covers g 0 v) (gf : ∀ v, 0<g v → ¬Covers f 0 v)
    {x : ℕ} (hx : Covers f 0 x) (hy : Covers g 0 x) : False := by
  obtain ⟨i,fi⟩ := hx
  obtain ⟨j,gj⟩ := hy
  simp only [Nat.zero_add] at fi gj
  rcases le_total i j with hij|hji
  · apply fg _ (Nat.zero_lt_of_lt fi)
    refine ⟨j-i,?_⟩
    rw [←iterate_add_apply,show j-i+i=j by omega]
    omega
  · apply gf _ (Nat.zero_lt_of_lt gj)
    refine ⟨i-j,?_⟩
    rw [←iterate_add_apply,show i-j+j=i by omega]
    omega

theorem lower_of_atlases {f g : ℕ → ℕ} {limit x y a b : ℕ}
    (fs : ∀ v, f v≤f (shortcutStep v)+1) (gs : ∀ v, g v≤g (shortcutStep v)+1)
    (fc : GateClosed f limit) (gc : GateClosed g limit)
    (start : a<f x) (goal : b<g y)
    (fg : ∀ v, 0<f v → ¬Covers g 0 v) (gf : ∀ v, 0<g v → ¬Covers f 0 v)
    (p : Walk x y) (cheap : p.allBelow limit) : a+b<p.length := by
  by_contra! short
  have meet : ∀ n v, ∀ q : Walk v y, q.allBelow limit → q.length≤n+b →
      Covers f n v → False := by
    intro n
    induction n with
    | zero =>
      intro v q price length left
      have right := back gs gc q price 0 (lower_budget (by omega) (at_label goal))
      exact disjoint_of_labels fg gf left right
    | succ n ih =>
      intro v q price length left
      cases q with
      | nil v =>
        exact disjoint_of_labels fg gf (lower_budget (Nat.zero_le _) left)
          (lower_budget (Nat.zero_le _) (at_label goal))
      | cons d tail =>
        exact ih _ tail price.2 (by change tail.length+1≤n+1+b at length;omega)
          (hop fs fc d price.1 left)
  exact meet a x p cheap short (at_label start)

/-- The 101-step restricted bound at the double also implies the 100-step bound
at 10897, by prepending one actual ordinary column at price zero. -/
theorem smaller_of_restricted
    (restricted : ∀ p : Walk 21794 1, p.allBelow 2142448273 → 101≤p.length)
    (p : Walk 10897 1) (cheap : p.allBelow 2142448273) : 100≤p.length := by
  let d : Dart 21794 10897 := Dart.forward (Column.ordinary 21794 (by decide))
  have eq : d.col.price=0 := by rfl
  have est := restricted (.cons d p) ⟨by rw [eq];decide,cheap⟩
  change 101≤p.length+1 at est
  omega

end CollatzConjecture.SuffixSafeWallet.ConeSeparation
