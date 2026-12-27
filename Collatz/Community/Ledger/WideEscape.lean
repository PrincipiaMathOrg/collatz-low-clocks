import Collatz.Community.Ledger.SparseWords
import Collatz.Community.Ledger.ShortcutPeriodFloor
import Collatz.Community.Ledger.CommonContinuation

/- Combine the word bound with an independent period lower bound.
   The conclusion also applies to paths arriving from elsewhere at
   any later point in the same component. -/
namespace CollatzConjecture.WideEscape
open Function SparseSplit ShortcutPeriodFloor CommonContinuation
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem window {s x q : ℕ} (hs : 0<s) (hh : 1001*(8*q)≤ s)
    (hw : s≤20*2^(8*q))
    (hp : ∀ (y p : ℕ), (∀ i, i<p → s ≤ shortcutStep^[i] y) →
      0<p → shortcutStep^[p] y=y → 45*2^q<p) :
    ¬Inside s (45*2^q+8*q) x := by
  intro h
  let W := 45*2^q
  let F (i : Fin (W+1)) := shortcutStep^[i.val] x
  have distinct : ∀ i j : Fin (W+1), i<j → F i ≠ F j := by
    intro i j hij he
    have a : i.val<j.val := hij
    have b : j.val≤45*2^q := Nat.le_of_lt_succ j.isLt
    have eq : shortcutStep^[j.val-i.val] (F i)=F i := by
      unfold F at he ⊢
      rw [←iterate_add_apply,Nat.sub_add_cancel a.le,←he]
    have := hp (F i) (j.val-i.val) (by
      intro k hk
      unfold F
      rw [←iterate_add_apply]
      exact (h _ (by omega)).1) (by omega) eq
    omega
  have inj : Injective F := by
    intro i j he
    rcases lt_trichotomy i j with hl|hl|hl
    · exact (distinct _ _ hl he).elim
    · exact hl
    · exact (distinct _ _ hl he.symm).elim
  have hw' : ∀ i, Inside s (8*q) (F i) := by
    intro i k hk
    have hi : i.val≤45*2^q := Nat.le_of_lt_succ i.isLt
    unfold F
    rw [←iterate_add_apply]
    exact h _ (by omega)
  have := SparseWords.count hs hh hw inj hw'
  rw [Fintype.card_fin] at this
  exact Nat.not_succ_le_self W this

theorem lower_window {s x : ℕ} (hs : 2^17≤ s) (hu : s≤2^36) :
    ¬Inside s 752 x :=
  window (q:=4) (by omega) (by omega) (by omega)
    (fun _ _ hf hp he => lt_of_lt_of_le (by decide : 45*2^4<1539) (medium hs hf hp he))

theorem upper_window {s x : ℕ} (hs : 2^36≤ s) (hu : s≤20*2^72) :
    ¬Inside s 23112 x :=
  window (q:=9) (by omega) (by omega) hu
    (fun _ _ hf hp he => lt_of_lt_of_le (by decide : 45*2^9<25781) (large hs hf hp he))

theorem escape {s : ℕ} (hs : 2^17≤ s) (hu : s≤20*2^72) (x : ℕ) :
    ∃ i≤23112, shortcutStep^[i] x < s ∨ 16*s < 5*shortcutStep^[i] x := by
  by_contra! h
  rcases le_total s (2^36) with le|ge
  · exact lower_window (x:=x) hs le (fun i hi => h i (by omega))
  · exact upper_window (x:=x) ge hu h

/-- A low path in the same component gives a strictly smaller visitor.
    It need not be a segment on the forward trajectory of n. -/
theorem visitor {n x : ℕ} (hn : 2^17≤ n) (hu : n≤20*2^72)
    (hx : Linked n x) (cap : ∀ i≤23112, 5*shortcutStep^[i] x ≤ 16*n) :
    ∃ m, Linked n m ∧ m<n := by
  obtain ⟨i,hi,lo|high⟩ := escape hn hu x
  · exact ⟨_,hx.future i,lo⟩
  · exact (high.not_ge (cap i hi)).elim

theorem merge {n x : ℕ} (hn : 2^17≤ n) (hu : n≤20*2^72)
    (hx : Linked n x) (cap : ∀ i≤23112, 5*shortcutStep^[i] x ≤ 16*n) :
    MeetsSmaller n := by
  obtain ⟨m,hm,hl⟩ := visitor hn hu hx cap
  by_contra hno
  exact hl.not_ge (hm.floor hno)

/-- No consecutive-visit requirement on these different paths. -/
theorem many {n q : ℕ} (hn : 0<n) (hh : 1001*(8*q)≤ n)
    (hw : n≤20*2^(8*q)) {α : Type} [Fintype α] {X : α → ℕ}
    (hin : Injective X) (hs : ∀ a, Linked n (X a))
    (hc : ∀ a i, i≤8*q → 5*shortcutStep^[i] (X a) ≤ 16*n)
    (hsize : 45*2^q < Fintype.card α) : MeetsSmaller n := by
  by_contra hno
  exact hsize.not_ge (SparseWords.count hn hh hw hin
    (fun a i hi => ⟨((hs a).future i).floor hno,hc a i hi⟩))

theorem every_window {n : ℕ} (hn : 2^17≤ n) (hu : n<2^71) (j : ℕ) :
    MeetsSmaller n ∨ ∃ i≤23112, 16*n < 5*shortcutStep^[j+i] n := by
  by_contra! h
  apply h.1
  apply merge hn (by omega) ((self (n:=n) (by omega)).future j)
  intro i hi
  rw [←iterate_add_apply,add_comm]
  exact h.2 i hi

#print axioms merge
#print axioms many
#print axioms every_window

end CollatzConjecture.WideEscape
