import Collatz.Community.Ledger.CollatzCoefficientForms

namespace CollatzConjecture.FiniteCutCertificates

open CoefficientForms

/-- A label respects all actual edges whose two endpoints fit the box. -/
def Respects (allow : Nat → Prop) (N : Nat) (label : Nat → Bool) : Prop :=
  (∀ n, n < N → shortcut n < N → label n = label (shortcut n)) ∧
  (∀ d, allow d → d < N → upper d < N → label d = label (upper d))

private theorem restrict_box {allow N M label} (h : N ≤ M)
    (valid : Respects allow M label) : Respects allow N label :=
  ⟨fun n a b => valid.1 n (Nat.lt_of_lt_of_le a h) (Nat.lt_of_lt_of_le b h),
   fun d hd a b => valid.2 d hd (Nat.lt_of_lt_of_le a h) (Nat.lt_of_lt_of_le b h)⟩

private theorem fits_power (n : Nat) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega

private theorem bounded_path {allow x y} (path : Joined allow x y) :
    ∃ N, x < N ∧ y < N ∧
      ∀ label, Respects allow N label → label x = label y := by
  induction path with
  | refl n => exact ⟨n+1, by omega, by omega, fun _ _ => rfl⟩
  | step n =>
    let N := max n (shortcut n) + 1
    have a : n < N := by dsimp [N]; omega
    have b : shortcut n < N := by dsimp [N]; omega
    exact ⟨N, a, b, fun _ valid => valid.1 n a b⟩
  | @gate d hd =>
    let N := max d (upper d) + 1
    have a : d < N := by dsimp [N]; omega
    have b : upper d < N := by dsimp [N]; omega
    exact ⟨N, a, b, fun _ valid => valid.2 d hd a b⟩
  | symm _ ih =>
    obtain ⟨N, a, b, force⟩ := ih
    exact ⟨N, b, a, fun label valid => (force label valid).symm⟩
  | trans _ _ left right =>
    obtain ⟨M, a, _, forceM⟩ := left
    obtain ⟨N, _, c, forceN⟩ := right
    exact ⟨max M N, by omega, by omega, fun label valid =>
      (forceM label (restrict_box (Nat.le_max_left _ _) valid)).trans
      (forceN label (restrict_box (Nat.le_max_right _ _) valid))⟩

/-- A mask at depth h has exactly one binary value per dyadic address. -/
def readMask {h : Nat} (mask : Fin (2^h) → Bool) (n : Nat) : Bool :=
  mask ⟨n % 2^h, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- Finite certificate language for an arbitrary fixed original gate menu.
The purchase hypothesis is used only on the actual gate being checked. -/
theorem exists_finite_cut_iff {allow : Nat → Prop} (x y : Nat) :
    (∃ h, x < 2^h ∧ y < 2^h ∧ ∀ mask : Fin (2^h) → Bool,
      Respects allow (2^h) (readMask mask) → readMask mask x = readMask mask y) ↔
    Joined allow x y := by
  classical
  constructor
  · rintro ⟨h, hx, hy, force⟩
    let mask : Fin (2^h) → Bool := fun i => decide (Joined allow x i.val)
    have lookup (n : Nat) (hn : n < 2^h) :
        readMask mask n = decide (Joined allow x n) := by
      simp [readMask, mask, Nat.mod_eq_of_lt hn]
    have link {v w : Nat} (p : Joined allow v w) :
        decide (Joined allow x v) = decide (Joined allow x w) := by
      apply congrArg (fun s : Prop => decide s)
      exact propext ⟨fun q => q.trans p, fun q => q.trans p.symm⟩
    have valid : Respects allow (2^h) (readMask mask) := by
      constructor
      · intro n a b
        rw [lookup _ a, lookup _ b]
        exact link (.step n)
      · intro d hd a b
        rw [lookup _ a, lookup _ b]
        exact link (.gate hd)
    have eq := force mask valid
    rw [lookup _ hx, lookup _ hy, decide_eq_true (Joined.refl x)] at eq
    exact of_decide_eq_true eq.symm
  · intro path
    obtain ⟨N, a, b, force⟩ := bounded_path path
    have grow := fits_power N
    exact ⟨N, by omega, by omega, fun mask valid =>
      force (readMask mask) (restrict_box grow valid)⟩

end CollatzConjecture.FiniteCutCertificates

#print axioms CollatzConjecture.FiniteCutCertificates.exists_finite_cut_iff
