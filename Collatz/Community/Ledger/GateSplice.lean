import Mathlib.Tactic

/-! Gate splice (lean-56d0c9c26d16): oorWitness transports to a smaller
helper along a safe bridge, and Paid(B) follows from funded helper +
lower cash. Outside inputs (exact S, bridge segment safety, lower-cash
clocks) are explicit hypotheses; no property of computed S assumed.
Plain significance: splice correctness for a specified B only; exits
(safety fail / c>=B / lower-cash fail) are exactly the hypotheses. -/
namespace CollatzConjecture.GateSplice

/-- Sparse tariff. -/
def V (S : ℕ → Prop) [DecidablePred S] (c : ℕ) : ℕ :=
  if S c then c else 1769481 * c

/-- Safety witness: upper arm never drops below 4n-1. -/
def OorWitness (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i, 4 * n - 1 ≤ T^[i] (9 * n - 1)

/-- Paid via a funded smaller helper carrying the witness + lower cash. -/
def Paid (T : ℕ → ℕ) (S : ℕ → Prop) [DecidablePred S] (K gB gc B : ℕ) : Prop :=
  ∃ c, c < B ∧ S c ∧ V S c < V S B ∧ OorWitness T c ∧
    K * T^[gB] B < B ∧ K * T^[gc] c < B


/-- Main splice. B=10+144k, c=10+144v, c<B, B in S, bridge
T^[q+4](9c-1)=z, T^[p]z=9B-1, all bridge nodes >=4c-1,
oorWitness B, lower cash. Then oorWitness c, c in S (hypothesis
transport input hSc), V c=c<B=V B, Paid B. Paid(v) not used. -/
theorem gate_splice {T : ℕ → ℕ} {S : ℕ → Prop} [DecidablePred S]
    {k v q p K gB gc z : ℕ}
    (hcB : 10 + 144 * v < 10 + 144 * k)
    (hSB : S (10 + 144 * k)) (hSc : S (10 + 144 * v))
    (hbridge1 : T^[q + 4] (9 * (10 + 144 * v) - 1) = z)
    (hbridge2 : T^[p] z = 9 * (10 + 144 * k) - 1)
    (hsafe1 : ∀ i, i ≤ q + 4 → 4 * (10 + 144 * v) - 1 ≤
      T^[i] (9 * (10 + 144 * v) - 1))
    (hsafe2 : ∀ i, i ≤ p → 4 * (10 + 144 * v) - 1 ≤ T^[i] z)
    (hoorB : OorWitness T (10 + 144 * k))
    (hcashB : K * T^[gB] (10 + 144 * k) < 10 + 144 * k)
    (hcashc : K * T^[gc] (10 + 144 * v) < 10 + 144 * k) :
    OorWitness T (10 + 144 * v) ∧
    V S (10 + 144 * v) = 10 + 144 * v ∧
    V S (10 + 144 * v) < V S (10 + 144 * k) ∧
    Paid T S K gB gc (10 + 144 * k) := by
  have hoorc : OorWitness T (10 + 144 * v) := by
    intro i
    by_cases h1 : i ≤ q + 4
    · exact hsafe1 i h1
    · by_cases h2 : i ≤ q + 4 + p
      · have e : T^[i] (9 * (10 + 144 * v) - 1)
            = T^[i - (q + 4)] z := by
          rw [← hbridge1, ← Function.iterate_add_apply]
          congr 1; omega
        rw [e]; exact hsafe2 _ (by omega)
      · have e : T^[i] (9 * (10 + 144 * v) - 1)
            = T^[i - (q + 4 + p)] (9 * (10 + 144 * k) - 1) := by
          rw [← hbridge2, ← hbridge1, ← Function.iterate_add_apply,
            ← Function.iterate_add_apply]
          congr 1; omega
        rw [e]
        have := hoorB (i - (q + 4 + p)); omega
  have hVc : V S (10 + 144 * v) = 10 + 144 * v := by
    simp [V, hSc]
  have hVB : V S (10 + 144 * k) = 10 + 144 * k := by
    simp [V, hSB]
  refine ⟨hoorc, hVc, by rw [hVc, hVB]; exact hcB, ?_⟩
  exact ⟨10 + 144 * v, hcB, hSc, by rw [hVc, hVB]; exact hcB,
    hoorc, hcashB, hcashc⟩

#print axioms gate_splice
end CollatzConjecture.GateSplice
