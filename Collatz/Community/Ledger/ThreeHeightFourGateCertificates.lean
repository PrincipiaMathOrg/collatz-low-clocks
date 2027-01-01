import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.ThreeHeightFourGateCertificates

open TriplingNineStackedThree
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates (Form Gate value upper endpoint Height6 Avoids connects)
open private endpoints_labels avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 24000

/-- The existing affine gate checker with the height-four row-303 class excluded. -/
def GateValid (source : Form) (g : Gate) : Prop :=
  g.Valid source ∧ Avoids g.form.constant g.form.slope 288 91

instance (source : Form) (g : Gate) : Decidable (GateValid source g) := by
  unfold GateValid
  infer_instance

abbrev Buyer (P : ℕ → Prop) (B : ℕ) :=
  ∀ n, Cheap7 n → ¬Height6 n → n % 288 ≠ 91 → 0 < n → n % 9 = 1 →
    n ≤ 2^34 * B → (P n ↔ P (9*n-1))

private theorem gate_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {g : Gate} (ok : GateValid source g) (k : ℕ)
    (buy : Buyer P (value source k)) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  obtain ⟨⟨pos,precise,safe,base,stride⟩,away4⟩ := ok
  obtain ⟨cheap,away6,unit⟩ := ThreeHeightSixGateCertificates.safe_at safe k
  have price : value g.form k ≤ 2^34 * value source k := calc
    _ ≤ 2^34 * source.constant + (2^34 * source.slope) * k :=
      Nat.add_le_add base (Nat.mul_le_mul_right k stride)
    _ = _ := by unfold value; ring
  have paid := buy (value g.form k) cheap away6 (avoids_at away4 k)
    (by unfold value; omega) unit price
  obtain ⟨lo,hi⟩ := endpoints_labels inv (k:=k) pos precise
  have connected := lo.symm.trans (paid.trans hi)
  cases h : g.backwards
  · simpa [ThreeHeightSixGateCertificates.Gate.entry,
      ThreeHeightSixGateCertificates.Gate.exit,h] using connected
  · simpa [ThreeHeightSixGateCertificates.Gate.entry,
      ThreeHeightSixGateCertificates.Gate.exit,h] using connected.symm

private theorem path_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {gs : List Gate} {x y : Form}
    (safe : gs.all (fun g => decide (GateValid source g)) = true)
    (path : connects x gs y = true) (k : ℕ) (buy : Buyer P (value source k)) :
    P (value x k) ↔ P (value y k) := by
  induction gs generalizing x with
  | nil =>
    have same : x = y := of_decide_eq_true path
    rw [same]
  | cons g gs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨entry,next⟩ := Bool.and_eq_true_iff.mp path
    have eq : x = g.entry := of_decide_eq_true entry
    rw [eq]
    exact (gate_sound inv (of_decide_eq_true first) k buy).trans (ih rest next)

structure Leaf where
  seed : ℕ
  period : ℕ
  clocks : ℕ
  gates : List Gate

def Leaf.source (l : Leaf) : Form := ⟨91+288*l.seed,288*l.period⟩

def Leaf.Valid (l : Leaf) : Prop :=
  0 < l.period ∧ l.seed < l.period ∧ 2^l.clocks ∣ l.source.slope ∧
  (l.gates.all fun g => decide (GateValid l.source g)) = true ∧
  connects (endpoint l.source l.clocks) l.gates (endpoint (upper l.source) l.clocks) = true

instance (l : Leaf) : Decidable (l.Valid) := by
  unfold Leaf.Valid
  infer_instance

/-- An affine chain buys the callback on every natural coefficient of its progression. -/
theorem Leaf.sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {l : Leaf} (valid : l.Valid) (k : ℕ) (buy : Buyer P (value l.source k)) :
    P (value l.source k) ↔ P (9*value l.source k-1) := by
  obtain ⟨_,_,precise,checked,path⟩ := valid
  have hpos : 0 < l.source.constant := by change 0 < 91+288*l.seed; omega
  obtain ⟨lo,hi⟩ := endpoints_labels inv (k:=k) hpos precise
  exact lo.trans ((path_sound inv checked path k buy).trans hi.symm)

/-- The native table can be used directly at an accepted seed, with no lower cutoff. -/
theorem Leaf.at_index {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {l : Leaf} (valid : l.Valid) {q : ℕ} (hit : q % l.period = l.seed)
    (buy : Buyer P (91+288*q)) : P (91+288*q) ↔ P (9*(91+288*q)-1) := by
  have eq : q = l.seed + l.period * (q/l.period) := by
    rw [←hit, Nat.mod_add_div]
  have source_eq : value l.source (q/l.period) = 91+288*q := by
    unfold value Leaf.source
    dsimp only
    conv_rhs => rw [eq]
    ring
  rw [←source_eq] at buy ⊢
  exact Leaf.sound inv valid _ buy

#print axioms Leaf.sound
#print axioms Leaf.at_index

end CollatzConjecture.ThreeHeightFourGateCertificates
