import Collatz.Community.Ledger.OriginalRankShortTwoDonor
import Collatz.Community.Ledger.Row314TwoDonorEntrance

namespace CollatzConjecture.ThreeRowsTwoDonorApplication

open OriginalSinglePairReduction (Coupled Invariant upper)
open OriginalSignedWallExitIteration (Run grade)
open TriplingNineStackedThree (rank)

/-- The base values and affine slopes of the two upper arms agree after
one extra step on the doubled arm. -/
def Aligned (s c : ℕ) : Prop :=
  0 < c ∧ shortcutStep^[s] (upper c) = shortcutStep^[s+1] (upper (2*c)) ∧
    shortcutSlope s (upper c) = shortcutSlope (s+1) (upper (2*c))

instance (s c : ℕ) : Decidable (Aligned s c) := by unfold Aligned; infer_instance

theorem coupled_dyadic {s c B : ℕ} (ok : Aligned s c) (bin : B % 2^s = c) :
    Coupled B (2*B) := by
  obtain ⟨pos, base, slopes⟩ := ok
  let t := B / 2^s
  have form : B = c + 2^s*t := by
    simpa only [bin, t] using (Nat.mod_add_div B (2^s)).symm
  have lo : upper B = upper c + 2^s*(9*t) := by
    unfold upper
    rw [form, Nat.mul_add, show 9*(2^s*t) = 2^s*(9*t) by ring]
    omega
  have hi : upper (2*B) = upper (2*c) + 2^(s+1)*(9*t) := by
    unfold upper
    rw [form, show 9*(2*(c+2^s*t)) = 9*(2*c)+2^(s+1)*(9*t) by rw [pow_succ]; ring]
    omega
  refine Or.inl ⟨⟨0, 1, ?_⟩, ⟨s, s+1, ?_⟩⟩
  · change B = shortcutStep (2*B)
    simp [shortcutStep]
  · rw [lo, hi, shortcutIterate_add_pow, shortcutIterate_add_pow, base, slopes]

def Entrance (B : ℕ) : Prop :=
  B%144=91 ∨ B%288=82 ∨ (B%288=244 ∧ ∃ s, Aligned s (B%2^s))

abbrev Paid (B : ℕ) : Prop :=
  ∀ P : ℕ → Prop, Invariant P → TriplingAgreementBelowWith rank P B →
    (P B ↔ P (upper B))

theorem entrance_run {B Y n : ℕ} (ent : Entrance B) (run : Run (n+1) B Y) :
    Coupled B Y ∧ rank B = B := by
  rcases ent with row | row | ⟨row, s, ok⟩
  · exact ⟨run.coupled (.inr (by omega)), ThreeOriginalPrices.rank_bottom B (.inr (.inl row))⟩
  · have form : B = 82+288*(B/288) := by omega
    exact ⟨form ▸ Row314TwoDonorEntrance.coupled314 (form ▸ run),
      ThreeOriginalPrices.rank_bottom B (.inr (.inr row))⟩
  · exact ⟨Row314TwoDonorEntrance.coupled_of_doubled run (coupled_dyadic ok rfl),
      ThreeOriginalPrices.rank_bottom B (.inl row)⟩

/-- For each positive depth one and the same ternary address pays the
original physical callback at every eligible entrance across all three rows. -/
theorem common_address (n : ℕ) :
    ∃ b<3^(19*(n+1)+179), b%27=10 ∧ ∀ B, Entrance B →
      B ≡ b [MOD 3^(19*(n+1)+179)] → grade B=19*(n+1)+2 ∧ Paid B := by
  obtain ⟨b, small, phase, select⟩ := OriginalRankShortTwoDonor303.short_address n
  refine ⟨b, small, phase, ?_⟩
  intro B ent hit
  obtain ⟨Y, run, term, pay⟩ := select B hit
  obtain ⟨coupled, price⟩ := entrance_run ent run
  exact ⟨by simpa only [term] using run.grade_balance.symm, pay coupled price⟩

/-- On the same address, the actual comparisons at the row-303 and
row-314 tower labels follow with the physical parent's original budget. -/
theorem tower_address (r : ℕ) :
    ∃ b<3^(19*(r+1)+179), b%27=10 ∧ ∀ P : ℕ → Prop, Invariant P →
      (∀ i a w, 1≤a → 272+432*i=2^a*w → 91+144*i ≡ b [MOD 3^(19*(r+1)+179)] →
        TriplingAgreementBelowWith rank P (91+144*i) →
          (P (1+2^(a-1)*w) ↔ P (1+2^(a+1)*w))) ∧
      (∀ k a w, 46+162*k=2^a*w → 82+288*k ≡ b [MOD 3^(19*(r+1)+179)] →
        TriplingAgreementBelowWith rank P (82+288*k) →
          (P (1+2^a*w) ↔ P (1+2^(a+4)*w))) := by
  obtain ⟨b, small, phase, use⟩ := common_address r
  refine ⟨b, small, phase, fun P hp => ⟨?_, ?_⟩⟩
  · intro i a w ha mass hit below
    exact (ThreeSourceNormalForms.src303 hp i a w ha mass).mp
      ((use _ (.inl (by omega)) hit).2 P hp below)
  · intro k a w mass hit below
    exact (ThreeSourceNormalForms.src314 hp k a w mass).mp
      ((use _ (.inr (.inl (by omega))) hit).2 P hp below)

/-- Tested row-224 entrances, of respective physical heights 3, 19 and 21. -/
theorem entrances224 : Aligned 11 1908 ∧ Aligned 32 736100372 ∧ Aligned 33 5830082580 := by
  decide +kernel

/-- On the phase of the outstanding row-224 cells, neither the original
parent nor its shared helper can start the signed-wall run. -/
theorem shared_gate_phase {B C : ℕ} (phase : B%27=1) (gate : 16*C+140=3*B) :
    C%81=37 ∧ (∀ Y, ¬OriginalSignedWallExitIteration.Edge B Y) ∧
      (∀ Y, ¬OriginalSignedWallExitIteration.Edge C Y) := by
  have necessary {x y : ℕ} (e : OriginalSignedWallExitIteration.Edge x y) : x%81=64 := by
    have eqn := e.shape.1
    change x = 355140190+1162261467*(x/1162261467) at eqn
    omega
  exact ⟨by omega, fun _ edge => by have := necessary edge; omega,
    fun _ edge => by have := necessary edge; omega⟩

/-- Arbitrarily large row-314 inputs with any prescribed binary prefix
of the index have the prescribed ternary run length and full payment. -/
theorem cofinal314 (n f k₀ L : ℕ) :
    ∃ k>L, k ≡ k₀ [MOD 2^f] ∧ grade (82+288*k)=19*(n+1)+2 ∧ Paid (82+288*k) := by
  obtain ⟨b, _, phase, pay⟩ := common_address n
  obtain ⟨k, big, binary, ternary⟩ :=
    Row314TwoDonorEntrance.cofinal_even_index (s:=19*(n+1)+179) (b:=b) (c:=82)
      (by omega) (by decide) f k₀ L
  exact ⟨k, big, binary, pay _ (.inr (.inl (by omega))) ternary⟩

theorem cofinal224 (n s k₀ L : ℕ) (ok : Aligned s ((244+288*k₀)%2^s)) :
    ∃ k>L, k ≡ k₀ [MOD 2^s] ∧ grade (244+288*k)=19*(n+1)+2 ∧ Paid (244+288*k) := by
  obtain ⟨b, _, phase, pay⟩ := common_address n
  obtain ⟨k, big, binary, ternary⟩ :=
    Row314TwoDonorEntrance.cofinal_even_index (s:=19*(n+1)+179) (b:=b) (c:=244)
      (by omega) (by decide) s k₀ L
  have same : (244+288*k)%2^s = (244+288*k₀)%2^s := (binary.mul_left 288).add_left 244
  exact ⟨k, big, binary, pay _ (.inr (.inr ⟨by omega, s, same ▸ ok⟩)) ternary⟩

#print axioms common_address
#print axioms tower_address
#print axioms cofinal314
#print axioms cofinal224
#print axioms entrances224
#print axioms shared_gate_phase
end CollatzConjecture.ThreeRowsTwoDonorApplication
