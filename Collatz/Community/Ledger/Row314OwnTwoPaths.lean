import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.Row314OwnTwoPaths

open ThreeHeightSixGateCertificates
open private endpoints_labels mod_val avoids_at from
  Collatz.Community.Ledger.ThreeHeightSixGateCertificates

abbrev BuyOne (cap : ℕ) (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ c, c%576=82 → c%147456 ≠ 65170 → c ≤ cap*b → (P c ↔ P (9*c-1))

abbrev BuyTwo (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ c, c%1152=946 → c%4608 ≠ 3250 → c%9437184 ≠ 6010930 →
    (3*c)%4194304 ≠ 278 → c < b → (P c ↔ P (9*c-1))

private def ValidGate (cap : ℕ) (source : Form) (g : Gate) : Prop :=
  let f := g.form
  0 < f.constant ∧ 2^g.clocks ∣ f.slope ∧
  ((f.constant%576=82 ∧ f.slope%576=0 ∧ Avoids f.constant f.slope 147456 65170 ∧
      f.constant ≤ cap*source.constant ∧ f.slope ≤ cap*source.slope) ∨
   (f.constant%1152=946 ∧ f.slope%1152=0 ∧
      Avoids f.constant f.slope 4608 3250 ∧
      Avoids f.constant f.slope 9437184 6010930 ∧
      Avoids (3*f.constant) (3*f.slope) 4194304 278 ∧
      f.constant < source.constant ∧ f.slope ≤ source.slope))

private instance (cap : ℕ) (source : Form) (g : Gate) : Decidable (ValidGate cap source g) := by
  unfold ValidGate
  infer_instance

private theorem gate_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {cap : ℕ} {source : Form} {g : Gate}
    (ok : ValidGate cap source g) (u : ℕ)
    (buyOne : BuyOne cap P (value source u))
    (buyTwo : g.form.constant%576=82 ∨ BuyTwo P (value source u)) :
    P (value g.entry u) ↔ P (value g.exit u) := by
  obtain ⟨pos, precise, menu⟩ := ok
  have paid : P (value g.form u) ↔ P (9*value g.form u-1) := by
    rcases menu with ⟨row,fixed,protect,base,slope⟩ | ⟨row,fixed,comp,special,seed,base,slope⟩
    · apply buyOne _ (mod_val g.form u _ _ row fixed) (avoids_at protect u)
      calc
        _ ≤ cap*source.constant+(cap*source.slope)*u :=
          Nat.add_le_add base (Nat.mul_le_mul_right u slope)
        _ = _ := by unfold value; ring
    · refine (buyTwo.resolve_left (by omega)) _ (mod_val g.form u _ _ row fixed)
        (avoids_at comp u) (avoids_at special u) ?_ ?_
      · have eq : 3*value g.form u = 3*g.form.constant+(3*g.form.slope)*u := by
          unfold value
          ring
        rw [eq]
        exact avoids_at seed u
      · exact Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right u slope)
  obtain ⟨lower, upper⟩ := endpoints_labels inv (k := u) pos precise
  have forward := lower.symm.trans (paid.trans upper)
  cases rev : g.backwards
  · simpa [Gate.entry, Gate.exit, rev] using forward
  · simpa [Gate.entry, Gate.exit, rev] using forward.symm

private theorem path_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {cap : ℕ} {source : Form} {gs : List Gate} {a b : Form}
    (safe : gs.all (fun g => decide (ValidGate cap source g)) = true)
    (path : connects a gs b = true) (u : ℕ)
    (buyOne : BuyOne cap P (value source u)) (buyTwo : ∀ g ∈ gs, g.form.constant%576=82 ∨ BuyTwo P (value source u)) :
    P (value a u) ↔ P (value b u) := by
  induction gs generalizing a with
  | nil => rw [show a = b from of_decide_eq_true path]
  | cons g gs ih =>
    have ⟨ok, tail⟩ := Bool.and_eq_true_iff.mp safe
    have ⟨edge, rest⟩ := Bool.and_eq_true_iff.mp path
    rw [show a = g.entry from of_decide_eq_true edge]
    exact (gate_sound inv (of_decide_eq_true ok) u buyOne (buyTwo g (by simp))).trans
      (ih tail rest (fun g mem => buyTwo g (by simp [mem])))

structure Leaf where
  seed : ℕ
  period : ℕ
  clocks : ℕ
  gates : List Gate

def Leaf.source (l : Leaf) : Form := ⟨946+1152*l.seed,1152*l.period⟩

def Leaf.Valid (cap : ℕ) (l : Leaf) : Prop :=
  let f := l.source
  0 < f.constant ∧ 2^l.clocks ∣ f.slope ∧
  l.gates.all (fun g => decide (ValidGate cap f g)) = true ∧
  connects (endpoint f l.clocks) l.gates (endpoint (upper f) l.clocks) = true

instance (cap : ℕ) (l : Leaf) : Decidable (l.Valid cap) := by
  unfold Leaf.Valid
  infer_instance

theorem Leaf.pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {cap : ℕ} {l : Leaf} (ok : l.Valid cap) (u : ℕ)
    (buyOne : BuyOne cap P (value l.source u)) (buyTwo : BuyTwo P (value l.source u)) :
    P (value l.source u) ↔ P (9*value l.source u-1) := by
  obtain ⟨pos, precise, safe, path⟩ := ok
  obtain ⟨lower, upper⟩ := endpoints_labels inv (k := u) pos precise
  exact lower.trans ((path_sound inv safe path u buyOne (fun _ _ => Or.inr buyTwo)).trans upper.symm)

theorem Leaf.payOne {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {cap : ℕ} {l : Leaf} (ok : l.Valid cap)
    (primitive : l.gates.all (fun g => decide (g.form.constant%576=82)) = true) (u : ℕ)
    (buyOne : BuyOne cap P (value l.source u)) :
    P (value l.source u) ↔ P (9*value l.source u-1) := by
  obtain ⟨pos, precise, safe, path⟩ := ok
  obtain ⟨lower, upper⟩ := endpoints_labels inv (k := u) pos precise
  have onlyOne g (mem : g ∈ l.gates) := of_decide_eq_true (List.all_eq_true.mp primitive g mem)
  exact lower.trans ((path_sound inv safe path u buyOne (fun g mem => Or.inl (onlyOne g mem))).trans upper.symm)

#print axioms Leaf.payOne
#print axioms Leaf.pay
end CollatzConjecture.Row314OwnTwoPaths
