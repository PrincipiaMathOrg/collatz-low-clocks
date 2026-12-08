import Collatz.Community.Ledger.TrueTroughEnvelope

/-! General finite-horizon chronological certificate logic. Reuses the
canonical reset proof; adds arbitrary first-interior initialization and the
coupled carried-clock restart. No actual profile/table/growth is asserted.
Generic core alone is not the intended actual-cycle specialization.
Original chronology/reset/reward authors retain credit. GPT-6.1-Sol. -/
namespace CollatzConjecture.ChronologicalCertificate
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

structure Data (ι τ : Type*) where
  Y : ℕ → ℝ
  F : ℕ → ι → ℝ
  E : ℕ → ℝ
  state : ℕ → ι
  D : ℝ
  H : τ → ℝ
  W : τ → ι → ι → ℝ
  C : ℝ
  mu : ℝ
  HP : ℝ
  root : ℝ

def restart {ι τ : Type*} (d : Data ι τ) (t j : ℕ) : ℝ :=
  d.C*d.mu^(j-t)*max (d.E t) (d.D*d.HP)

structure Window where
  length : ℕ
  length_pos : 0 < length
  ceiling : ℕ
  rises : ℕ
  error : ℝ

def Window.gain (q : Window) (D : ℝ) : ℝ :=
  (D-1)*(q.rises:ℝ)-(q.length:ℝ)+q.error

/-- The normalized scalar alternatives in the original raw Y replay. -/
structure RawCertificate {ι τ : Type*} (M : ℕ) (d : Data ι τ)
    (rows : List Window) : Prop where
  root : d.root ≤ d.Y 0
  step : ∀ j,0 < j → j ≤ M →
    (d.D*d.Y (j-1) ≤ d.Y j) ∨
    (∃ q∈rows,q.length ≤ j ∧ d.Y (j-q.length) ≤ (q.ceiling:ℝ) ∧
      d.Y (j-q.length)+q.gain d.D ≤ d.Y j)

/-- Actual window soundness is the local rise-table/clock input. The
whole chronological Y-bound is derived, rather than assumed. -/
theorem raw_replay {ι τ : Type*} (M : ℕ) (d : Data ι τ) (rows : List Window)
    (hc : RawCertificate M d rows) (X : ℕ → ℝ) (hD : 0 ≤ d.D)
    (hroot : X 0 ≤ d.root)
    (helem : ∀ j,0 < j → j ≤ M → X j ≤ d.D*X (j-1))
    (hwindow : ∀ q∈rows,∀ j,q.length ≤ j → j ≤ M →
      X (j-q.length) ≤ (q.ceiling:ℝ) → X j ≤ X (j-q.length)+q.gain d.D) :
    ∀ j,j ≤ M → X j ≤ d.Y j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hj0 : j=0
    · subst j;exact hroot.trans hc.root
    have hjpos : 0 < j := by omega
    rcases hc.step j hjpos hj with he | ⟨q,hq,hqj,hceiling,hcap⟩
    · have hh := ih (j-1) (by omega) (by omega)
      exact (helem j hjpos hj).trans ((mul_le_mul_of_nonneg_left hh hD).trans he)
    · have hp : j-q.length < j := by have hh := q.length_pos;omega
      have hh := ih (j-q.length) hp (by omega)
      have ha := hwindow q hq j hqj hj (hh.trans hceiling)
      exact ha.trans ((add_le_add hh (le_refl (q.gain d.D))).trans hcap)

/-- The actual max-memory arrays imply the all-earlier-position clauses.
Only scalar certificate inequalities are present, no semantic bounds. -/
structure Certificate {ι τ : Type*} (M : ℕ) (d : Data ι τ) : Prop where
  rootF : d.root ≤ d.F 0 (d.state 0)
  rootE : d.root ≤ d.E 0
  first : ∀ j,0 < j → j ≤ M → ∀ k,min (d.Y j) d.root ≤ d.F j k
  clock : ∀ j,0 < j → j ≤ M → ∀ k,
    (d.Y j ≤ d.F j k) ∨
    (∀ b,b < j → ∀ i,d.D*d.F b i ≤ d.F j k) ∨
    (∃ t,d.D*d.H t ≤ d.F j k ∧
      ∀ b,b < j → ∀ i,d.W t i k*d.F b i ≤ d.F j k) ∨
    (∃ t,t < j ∧ restart d t j ≤ d.F j k)
  carry : ∀ j,0 < j → j ≤ M →
    (∃ t,t < j ∧ restart d t j ≤ d.E j) ∨
    (d.E (j-1) ≤ d.E j ∧ ∀ i,d.F j i ≤ d.E j)

/-- Simultaneous replay: the carried bound used by a restart is always
from a strictly earlier index; the current clock never bootstraps itself. -/
theorem replay {ι τ : Type*} (M : ℕ) (d : Data ι τ) (hc : Certificate M d)
    (X Z : ℕ → ℝ) (trough : ℕ → Prop) (edge : ℕ → ℕ → Prop)
    (hD : 1 ≤ d.D) (hH : ∀ t,0 ≤ d.H t) (hW : ∀ t i k,0 ≤ d.W t i k)
    (hroot : X 0 ≤ d.root) (hZ0 : Z 0=X 0)
    (hraw : ∀ j,j ≤ M → X j ≤ d.Y j)
    (hprev : ∀ j,0 < j → j ≤ M → trough j →
      (X j ≤ d.root) ∨ ∃ b,b < j ∧ trough b ∧ edge b j)
    (helem : ∀ b j,edge b j → X j ≤ d.D*X b)
    (hmatrix : ∀ t b j,edge b j → d.H t ≤ X b → d.H t ≤ X j →
      X j ≤ d.W t (d.state b) (d.state j)*X b)
    (hZtrue : ∀ j,j ≤ M → trough j → Z j=X j)
    (hZstay : ∀ j,0 < j → j ≤ M → ¬trough j → Z j=Z (j-1))
    (hrestart : ∀ t j,t < j → j ≤ M → Z t ≤ d.E t → Z j ≤ restart d t j) :
    ∀ j,j ≤ M → (trough j → X j ≤ d.F j (d.state j)) ∧ Z j ≤ d.E j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hj0 : j=0
    · subst j
      constructor
      · intro _;exact hroot.trans hc.rootF
      · rw [hZ0];exact hroot.trans hc.rootE
    have hjpos : 0 < j := by omega
    have hF : trough j → X j ≤ d.F j (d.state j) := by
      intro ht
      rcases hprev j hjpos hj ht with hfirst | ⟨b,hbj,hbt,hbe⟩
      · exact (le_min (hraw j hj) hfirst).trans (hc.first j hjpos hj _)
      · have hb := (ih b hbj (by omega)).1 hbt
        rcases hc.clock j hjpos hj (d.state j) with hr | he | hm | hs
        · exact (hraw j hj).trans hr
        · exact (helem b j hbe).trans
            ((mul_le_mul_of_nonneg_left hb (by linarith)).trans (he b hbj _))
        · obtain ⟨t,hreset,hmat⟩ := hm
          have hh := TrueTroughEnvelope.reset_matrix_bound (X b) (X j) d.D (d.H t)
            (d.F b (d.state b)) (d.W t (d.state b) (d.state j))
            hD (hH t) hb (hW t _ _) (helem b j hbe) (hmatrix t b j hbe)
          exact hh.trans (max_le hreset (hmat b hbj _))
        · obtain ⟨t,htj,hcap⟩ := hs
          have hh := hrestart t j htj hj (ih t htj (by omega)).2
          rw [hZtrue j hj ht] at hh
          exact hh.trans hcap
    refine ⟨hF,?_⟩
    rcases hc.carry j hjpos hj with ⟨t,htj,hcap⟩ | ⟨hprevE,hcap⟩
    · exact (hrestart t j htj hj (ih t htj (by omega)).2).trans hcap
    · by_cases ht : trough j
      · rw [hZtrue j hj ht]
        exact (hF ht).trans (hcap _)
      · rw [hZstay j hjpos hj ht]
        exact (ih (j-1) (by omega) (by omega)).2.trans hprevE

#print axioms replay
#print axioms raw_replay
end
end CollatzConjecture.ChronologicalCertificate
