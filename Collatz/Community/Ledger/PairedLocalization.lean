import Mathlib

/-!
# Localization of a failed Hub comparison at a linked pair

S46, n-4f3ee6818d. Fix one auxiliary invariant label R. Take F x to mean
Valid x ∧ ¬Q R x. T,D,H are the Traded, DoorOrder and Hub costs and G is
the door grade. The lemma returns an actual failed door at one of the
two first failing costs. In particular the result quantifies over labels
separately. No transfer of the Tree's budget to R is assumed.

The premises are the order facts needed for this argument. In the project,
use Link.flip.first_cost and Link.agreement for the linked pair, Plan.cheaper
at DoorOrder, member and charged at Traded, and distinctness at Hub.
The non-door order implication follows by three own-bid comparisons.
-/

namespace CollatzConjecture.PairedLocalization

variable {T D H G : ℕ → ℕ} {F Door : ℕ → Prop} {b d : ℕ}

private theorem least_cost (V : ℕ → ℕ) (h : F b) :
    ∃ c, F c ∧ ∀ x, F x → V c ≤ V x := by
  suffices ∀ k : ℕ, ∀ z, F z → V z = k →
      ∃ c, F c ∧ ∀ x, F x → V c ≤ V x from this (V b) b h rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro z hz e
    by_cases ok : ∀ x, F x → V z ≤ V x
    · exact ⟨z,hz,ok⟩
    apply Classical.byContradiction
    intro no
    apply ok
    intro x hx
    apply Nat.le_of_not_gt
    intro lt
    exact no (ih (V x) (by omega) x hx rfl)

/-- A failure at b with its strict Hub prefix paid forces a door failure.
    In the second alternative its Hub cost is strictly larger than H b. -/
theorem locate
    (bad : F b)
    (hub : ∀ c, F c → H c ≤ H b → c = b)
    (off : ∀ c, ¬Door c → D c ≤ D b → H c ≤ H b)
    (first : D b ≤ D d)
    (agree : (∀ c, F c → T d ≤ T c) → (∀ c, F c → D b ≤ D c) → F d)
    (traded : ∀ c, F c → (∀ x, F x → T c ≤ T x) → Door c)
    (cheaper : ∀ c, F c → (∀ x, F x → D c ≤ D x) →
      Door c → G d < G c → D d < D c) :
    ∃ c, Door c ∧ F c ∧
      ((T c ≤ T d ∧ ∀ x, F x → T c ≤ T x) ∨
       (D c < D b ∧ H b < H c ∧ G c ≤ G d ∧ ∀ x, F x → D c ≤ D x)) := by
  obtain ⟨t,ft,tm⟩ := least_cost T bad
  by_cases small : T t ≤ T d
  · exact ⟨t,traded t ft tm,ft,.inl ⟨small,tm⟩⟩
  obtain ⟨c,fc,cm⟩ := least_cost D bad
  have less : D c < D b := by
    by_cases lb : D b ≤ D c
    · have fd := agree (fun x fx => Nat.le_trans (by omega) (tm x fx))
        (fun x fx => Nat.le_trans lb (cm x fx))
      exact (small (tm d fd)).elim
    omega
  have rise : H b < H c := by
    by_cases hb : H c ≤ H b
    · have eq := hub c fc hb
      subst c
      exact (Nat.lt_irrefl _ less).elim
    omega
  have dc : Door c := Classical.byContradiction fun no =>
    (Nat.not_le_of_gt rise) (off c no (Nat.le_of_lt less))
  have g : G c ≤ G d := Nat.le_of_not_gt fun gt => by
    have := cheaper c fc cm dc gt
    omega
  exact ⟨c,dc,fc,.inr ⟨less,rise,g,cm⟩⟩

/-- With the S46 supply radius, any remaining linked failure has a
    Traded-to-physical cost ratio of at least 2^48. -/
theorem supply_gap
    (bad : F b)
    (hub : ∀ c, F c → H c ≤ H b → c = b)
    (off : ∀ c, ¬Door c → D c ≤ D b → H c ≤ H b)
    (first : D b ≤ D d)
    (agree : (∀ c, F c → T d ≤ T c) → (∀ c, F c → D b ≤ D c) → F d)
    (traded : ∀ c, F c → (∀ x, F x → T c ≤ T x) → Door c ∧ 8*c ≤ T c)
    (cheaper : ∀ c, F c → (∀ x, F x → D c ≤ D x) →
      Door c → G d < G c → D d < D c)
    (band : ∀ c, 8*c ≤ G c)
    (cost : G d ≤ T d)
    (supply : ∀ c, Door c → c < 2^45*b → ¬F c) :
    2^48*b ≤ T d := by
  obtain ⟨c,dc,fc,w⟩ := locate bad hub off first agree
    (fun x fx h => (traded x fx h).1) cheaper
  have big : 2^45*b ≤ c := Nat.le_of_not_gt fun lt => supply c dc lt fc
  rcases w with ⟨t,m⟩ | ⟨_,_,g,_⟩
  · have := (traded c fc m).2
    omega
  · have := band c
    omega

#print axioms locate
#print axioms supply_gap
end CollatzConjecture.PairedLocalization
