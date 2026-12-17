import Collatz.Ledger.OddBlockFloor

/-!
# Forced clusters for a finite shortcut path above its start

If no consecutive dates have marked blocks, all except a quantitatively
bounded set of progression centers have marked blocks on both sides.
-/

namespace CollatzConjecture.OddBlock
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {m s c q R K a t : ℕ}

theorem mark_move :
    Mark (atTime m a) s c q t ↔ Mark m s c q (a+t) := by
  simp only [Mark, time_add m a t]

theorem triple_move (h : Triple (atTime m a) s c q t) :
    Triple m s c q (a+t) := by
  obtain ⟨l,g,h,k⟩ := h
  unfold Triple
  rw [show a+t-2 = a+(t-2) by omega,show a+t+2 = a+(t+2) by omega]
  exact ⟨by omega,mark_move.mp g, mark_move.mp h, mark_move.mp k⟩

/-- Index zero is retained for convenience. All other indices count
the centers whose triple is absent. -/
def holes (m s c q a K : ℕ) : Finset ℕ :=
  (range q).filter (fun i => i = 0 ∨ ¬Triple m s c q (a+(K+1-i)*s))

theorem small_start (ha : a ≤ 1) : 2*atTime m a ≤ 3*m+1 := by
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · change 2*m ≤ 3*m+1
    omega
  · change 2*shortcutStep m ≤ 3*m+1
    unfold shortcutStep
    split_ifs <;> omega

/-- A floor above the starting value through just Rs+1 suffices.
The odd counts used as observations can look beyond this floor. -/
theorem clustered (b : Budget m s c R)
    (f : ∀ j ≤ R*s+1, m ≤ atTime m j)
    (sep : Apart m s c q (R*s+3)) :
    ∃ a ≤ 1, ∃ K < R, q-1 ≤ K ∧ Run (atTime m a) s c K ∧
      odds (atTime (atTime m a) (K*s)) s ≠ c ∧
      (holes m s c q a K).card.choose 4 ≤ 2*(3*m+1) := by
  obtain ⟨a,ha,g⟩ : ∃ a ≤ 1, ¬Mark m s c q a := by
    rcases sep 0 (by omega) with h|h
    · exact ⟨0,by omega,h⟩
    · exact ⟨1,by omega,h⟩
  have ok : Run (atTime m a) s c (q-1) := by
    by_contra h
    exact g h
  have floor (j : ℕ) (hj : j ≤ R*s) : m ≤ atTime (atTime m a) j := by
    rw [← time_add]
    exact f _ (by omega)
  have bound := small_start (m:=m) ha
  obtain ⟨K,hK,h,n⟩ := b.first_miss bound floor
  have l : q-1 ≤ K := by
    by_contra! bad
    exact n (ok K bad)
  refine ⟨a,ha,K,hK,l,h,n,?_⟩
  have pair : Apart (atTime m a) s c q (R*s+2) := by
    intro u hu
    rw [mark_move, mark_move, ← Nat.add_assoc]
    exact sep (a+u) (by omega)
  have hs : ∀ i ∈ holes m s c q a K, i < q :=
    fun i hi => mem_range.mp (mem_filter.mp hi).1
  have size : ∀ i ∈ holes m s c q a K, 0 < atTime (atTime m a) (i*s) ∧
      atTime (atTime m a) (i*s) ≤ (3*m+1)/2 := by
    intro i hi
    have pi := hs i hi
    have le := Nat.mul_le_mul_right s (show i ≤ R by omega)
    have z := b.cap (h.mono (i:=i) (by omega)) (fun j hj => floor j (hj.trans le))
    exact ⟨lt_of_lt_of_le b.pos (floor _ le),by omega⟩
  have room := Nat.mul_le_mul_right s hK.le
  have res := stride_count pair h n l (by omega) hs size (by
    intro i hi ip e
    exact ((mem_filter.mp hi).2.resolve_left (by omega)) (triple_move e))
  omega

/-- The earlier single-pattern version follows for the indicated four-subset budget. -/
theorem forced (b : Budget m s c R)
    (f : ∀ j ≤ R*s+1, m ≤ atTime m j) (big : 2*(3*m+1) < q.choose 4) :
    (∃ t < R*s+3, Mark m s c q t ∧ Mark m s c q (t+1)) ∨
    (∃ t ≤ R*s+1, Triple m s c q t) := by
  by_cases sep : Apart m s c q (R*s+3)
  · right
    obtain ⟨a,ha,K,hK,_,_,_,z⟩ := clustered b f sep
    by_contra bad
    have all : holes m s c q a K = range q := by
      apply filter_eq_self.mpr
      intro i _
      right
      intro h
      have p := Nat.mul_le_mul_right s (show K+1-i ≤ R by omega)
      exact bad ⟨_,by omega,h⟩
    rw [all,card_range] at z
    omega
  · left
    unfold Apart at sep
    push Not at sep
    exact sep

end

#print axioms clustered
#print axioms forced

end CollatzConjecture.OddBlock
