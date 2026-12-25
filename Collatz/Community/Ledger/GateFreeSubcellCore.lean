import Collatz.Community.Ledger.GateFreeCellCore

/- Gate-free subcell k = 20075192 mod 21233664
   (lean-66bed2052510), staged core, for every t with
   k = 20075192 + 21233664 * t (unbounded family, per the
   critic note). Subcell parametrization, common endpoint
   form, word letter counts, and a Q-transfer interface.
   NOT established here: legality of the two words, that they
   meet at the endpoint, the B(k) identification, Q(B(k)),
   or the one-family residual. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.GateFreeSubcellCore

/-- The subcell parameter. -/
def k (t : ℕ) : ℕ := 20075192 + 21233664 * t

theorem k_mod (t : ℕ) : k t % 21233664 = 20075192 := by
  unfold k; omega

theorem k_succ (t : ℕ) : k (t + 1) = k t + 21233664 := by
  unfold k; ring

theorem k_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : k t₁ ≤ k t₂ := by
  unfold k; omega

/-- The common endpoint form. -/
def endpoint (t : ℕ) : ℕ := 3014680 + 3188646 * t

theorem endpoint_succ (t : ℕ) :
    endpoint (t + 1) = endpoint t + 3188646 := by
  unfold endpoint; ring

theorem endpoint_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    endpoint t₁ ≤ endpoint t₂ := by
  unfold endpoint; omega

theorem endpoint_lt_k (t : ℕ) : endpoint t < k t := by
  unfold endpoint k; omega

/-- The two words, as letter lists over an abstract alphabet
    encoded by naturals: O = 0, H = 1, D = 2.
    Word A: O H H H O H H H H O H O H H H O H O O H
    Word B: O H H H H H H H O H H H H H H H H H O D -/
def wordA : List ℕ :=
  [0,1,1,1,0,1,1,1,1,0,1,0,1,1,1,0,1,0,0,1]

def wordB : List ℕ :=
  [0,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,0,2]

theorem word_lengths : wordA.length = 20 ∧ wordB.length = 20 := by
  decide

theorem word_counts :
    wordA.count 0 = 7 ∧ wordA.count 1 = 13 ∧ wordA.count 2 = 0 ∧
    wordB.count 0 = 3 ∧ wordB.count 1 = 16 ∧ wordB.count 2 = 1 := by
  decide

/-- Q-transfer interface: if both arms from B(k) reach the
    common endpoint (caller hypotheses) and Q holds there,
    then Q holds for B(k). -/
theorem q_transfer {B Q : ℕ → Prop} {t : ℕ}
    (harm : ∀ x, B x → Q (endpoint t) → Q x)
    (hB : B (k t)) (hend : Q (3014680 + 3188646 * t)) :
    Q (k t) :=
  harm (k t) hB hend

end CollatzConjecture.GateFreeSubcellCore
