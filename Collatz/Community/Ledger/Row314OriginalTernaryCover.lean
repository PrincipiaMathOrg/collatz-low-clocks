import Mathlib.Init

namespace CollatzConjecture.Row314OriginalTernaryCover

/-- The domain on which a particular donor is registered for a physical sign case. -/
structure Grant where
  residue : Nat
  modulus : Nat
  allows : Nat → Bool

/-- Least significant ternary digit first. Leaf identifiers index the priced portfolio. -/
inductive Cover where
  | leaf (ticket : Nat)
  | split (zero one two : Cover)

def Cover.choose : Cover → Nat → Nat
  | .leaf id, _ => id
  | .split zero one two, n =>
    match n % 3 with
    | 0 => zero.choose (n / 3)
    | 1 => one.choose (n / 3)
    | _ => two.choose (n / 3)

def Cover.check (lookup : Nat → Option Grant) (sign : Nat) : Cover → Nat → Nat → Bool
  | .leaf id, base, stride =>
    match lookup id with
    | none => false
    | some g => decide (0 < g.modulus) && g.allows sign &&
        (base % g.modulus == g.residue) && (stride % g.modulus == 0)
  | .split zero one two, base, stride =>
    zero.check lookup sign base (3 * stride) &&
    one.check lookup sign (base + stride) (3 * stride) &&
    two.check lookup sign (base + stride + stride) (3 * stride)

def Applies (g : Grant) (sign value : Nat) : Prop :=
  0 < g.modulus ∧ g.allows sign = true ∧ value % g.modulus = g.residue

/-- Certifies the exact, computable donor selected on every natural lift. -/
theorem Cover.sound {lookup : Nat → Option Grant} {sign : Nat} (c : Cover) :
    ∀ {base stride : Nat}, c.check lookup sign base stride = true →
      ∀ n, ∃ g, lookup (c.choose n) = some g ∧ Applies g sign (base + stride * n) := by
  induction c with
  | leaf id =>
    intro base stride checked n
    cases entry : lookup id with
    | none => simp [Cover.check, entry] at checked
    | some g =>
      simp [Cover.check, entry, Bool.and_eq_true] at checked
      obtain ⟨⟨⟨pos, permits⟩, residue⟩, multiple⟩ := checked
      refine ⟨g, entry, pos, permits, ?_⟩
      rw [← residue, Nat.add_mod, Nat.mul_mod, multiple]
      simp
  | split zero one two hz ho ht =>
    intro base stride checked n
    simp only [Cover.check, Bool.and_eq_true] at checked
    obtain ⟨⟨hzero, hone⟩, htwo⟩ := checked
    have digit := Nat.mod_add_div n 3
    have lift : base + stride * n =
        base + stride * (n % 3) + (3 * stride) * (n / 3) := by
      calc
        base + stride * n = base + stride * (n % 3 + 3 * (n / 3)) :=
          congrArg (fun k => base + stride * k) digit.symm
        _ = _ := by simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc, Nat.mul_left_comm]
    rcases Nat.lt_trichotomy (n % 3) 1 with low | one | high
    · have h : n % 3 = 0 := by omega
      simpa [Cover.choose, h, lift] using hz hzero (n / 3)
    · simpa [Cover.choose, one, lift] using ho hone (n / 3)
    · have h : n % 3 = 2 := by omega
      simpa [Cover.choose, h, lift, Nat.mul_succ, Nat.add_assoc] using ht htwo (n / 3)

/-- The independent pricing proof receives the very same ticket that satisfied
    the sign and residue checks. Its conclusion can be the original two-port witness. -/
theorem Cover.useTickets {lookup : Nat → Option Grant} {sign base stride : Nat}
    {paid : Nat → Prop} (c : Cover) (checked : c.check lookup sign base stride = true)
    (priced : ∀ id g n, lookup id = some g → Applies g sign n → paid n) (n : Nat) :
    paid (base + stride * n) := by
  obtain ⟨g, found, valid⟩ := c.sound checked n
  exact priced (c.choose n) g _ found valid

end CollatzConjecture.Row314OriginalTernaryCover
