import Collatz.Community.Ledger.OneFamilySourcePathReduction

namespace CollatzConjecture.OneFamilyPooledOriginal

open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (S paperRequests)
open OneFamilyChainEndToEnd (V)
open OneFamilySourcePathReduction (Live Issued)

/-- For a physically smaller donor this is the exact alternative to an
unconditional worst-rate purchase. It quantifies over the original catalogue. -/
def AllIssuers (c d : ℕ) : Prop :=
  ∀ (r : RequestRay), r ∈ paperRequests → ∀ t : ℕ,
    0 < r.parentStride → parent r t = c → c % 144 = 10 →
      Live (source r t) → S d

theorem all_issuers_iff (c d : ℕ) : AllIssuers c d ↔ (S c → S d) := by
  constructor
  · intro all hit
    obtain ⟨r, mem, t, stride, price, cell, live⟩ := sparse_iff.mp hit
    exact all r mem t stride price cell live
  · intro imp r mem t stride price cell live
    exact imp (sparse_iff.mpr ⟨r,mem,t,stride,price,cell,live⟩)

theorem original_price_iff {c d : ℕ} (less : d < c) :
    V d < V c ↔ 1769481 * d < c ∨ AllIssuers c d := by
  rw [all_issuers_iff]
  let (x : ℕ) : Decidable (S x) := inferInstanceAs (Decidable (_=true))
  change (if S d then d else 9*196609*d)<(if S c then c else 9*196609*c) ↔ _
  by_cases hc : S c <;> by_cases hd : S d <;> simp [hc, hd] <;> omega

-- The following small characterization follows the original OneFamilySparseNeverDrops proof.
private theorem drops_iff (n : ℕ) : ∀ f x, drops n f x = true ↔
    ∃ j, j ≤ f ∧ 0 < shortcutStep^[j] x ∧ shortcutStep^[j] x < n
  | 0, x => by
      simp only [drops, decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨0, le_rfl, h⟩
      · rintro ⟨j, hj, h⟩
        have j0 : j = 0 := by omega
        subst j0
        exact h
  | f+1, x => by
      simp only [drops, Bool.or_eq_true, decide_eq_true_eq]
      rw [drops_iff n f (shortcutStep x)]
      constructor
      · rintro (h | ⟨j, hj, h⟩)
        · exact ⟨0, by omega, h⟩
        · exact ⟨j+1, by omega, h⟩
      · rintro ⟨j, hj, h⟩
        cases j with
        | zero => exact Or.inl h
        | succ j => exact Or.inr ⟨j, by omega, h⟩

/-- Transfer survival across a meeting within the two original source windows.
The prefix guard is needed only for clocks actually tested at the new source. -/
theorem live_window {n a i j : ℕ} (live : Live n) (smaller : a ≤ n)
    (contact : shortcutStep^[i] a = shortcutStep^[j] n)
    (early : ∀ h ≤ a.size, h < i → a ≤ shortcutStep^[h] a)
    (room : a.size + j ≤ n.size + i) : Live a := by
  change drops a a.size a=false
  cases e : drops a a.size a with
  | false => rfl
  | true =>
    obtain ⟨h, hh, pos, below⟩ := (drops_iff ..).mp e
    by_cases hi : h < i
    · exact False.elim ((Nat.not_le_of_gt below) (early h hh hi))
    · let k := h-i
      have off : h=k+i := by dsimp [k]; omega
      have eq : shortcutStep^[h] a = shortcutStep^[k+j] n := by
        rw [off, Function.iterate_add_apply, contact,Function.iterate_add_apply]
      have hroom : k+j ≤ n.size := by dsimp [k]; omega
      have bad := (drops_iff ..).mpr
        ⟨k+j,hroom,eq ▸ pos,eq ▸ lt_of_lt_of_le below smaller⟩
      change drops n n.size n=false at live
      rw [live] at bad
      contradiction

/-- One price guard for each original donor, with two directions of each
ordinary contact and finite composition. No separate Below at the donor. -/
inductive Route (c : ℕ) : ℕ → ℕ → Prop
  | ordinary (x y i j) (contact : shortcutStep^[i] x = shortcutStep^[j] y) : Route c x y
  | gate (d) (pos : 0 < d) (cell : d % 9 = 1) (small : d < c)
      (price : 1769481*d < c ∨ AllIssuers c d) : Route c d (9*d-1)
  | reverse {x y} : Route c x y → Route c y x
  | append {x y z} : Route c x y → Route c y z → Route c x z

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i n : ℕ) : P n ↔ P (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => exact Iff.rfl
  | succ i ih => rw [Function.iterate_succ_apply]; exact (inv n).trans (ih _)

theorem pay {P : ℕ → Prop} {c x y : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P c) (route : Route c x y) : P x ↔ P y := by
  induction route with
  | ordinary x y i j eq =>
    have h := along inv i x
    rw [eq] at h
    exact h.trans (along inv j y).symm
  | gate d pos cell small price => exact below d pos cell ((original_price_iff small).mpr price)
  | reverse _ ih => exact ih.symm
  | append _ _ ih jh => exact ih.trans jh

theorem residual_iff (R : ℕ → Prop) : OneFamilyResidual.StepOn R ↔
    OneFamilyResidual.StepOn (fun c => R c ∧ ¬Route c c (9*c-1)) := by
  constructor
  · intro all P inv c pos kept h below
    exact all P inv c pos kept h.1 below
  · intro rest P inv c pos kept h below
    by_cases purchased : Route c c (9*c-1)
    · exact pay inv below purchased
    · exact rest P inv c pos kept ⟨h,purchased⟩ below

end CollatzConjecture.OneFamilyPooledOriginal
