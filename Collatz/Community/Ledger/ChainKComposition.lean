import Mathlib.Tactic

/- Exact integer core for part `lean-cd4a12913413`:
the chain composition identity `K2 + 3^(39-m) * K1 = -284`
and its edge-equation consequences. This file proves only the
arithmetic identity interface. It does not prove that any actual
Source buyer satisfies it, nor the chain to `Q(B)` on Residual
`J`/Outside; those remain external, as the critic note requires
stating. -/
namespace ChainKComposition

variable {m : ℕ} {K1 K2 K1' K2' : ℤ}

/-- The chain composition predicate at grade `m`. -/
def ChainK (m : ℕ) (K1 K2 : ℤ) : Prop :=
  K2 + 3 ^ (39 - m) * K1 = -284

/-- Solved form: `K2` is determined by `m` and `K1`. -/
theorem k2_eq (h : ChainK m K1 K2) :
    K2 = -284 - 3 ^ (39 - m) * K1 := by
  unfold ChainK at h
  linarith

/-- Uniqueness of the second chain constant. -/
theorem k2_unique (h : ChainK m K1 K2) (h' : ChainK m K1 K2') :
    K2 = K2' := by
  rw [k2_eq h, k2_eq h']

/-- Existence: for every `m` and `K1` there is a `K2` satisfying
the identity, namely the solved form. The content for the route
is therefore which actual `K1, K2` occur, not existence. -/
theorem exists_k2 (m : ℕ) (K1 : ℤ) :
    ∃ K2, ChainK m K1 K2 :=
  ⟨-284 - 3 ^ (39 - m) * K1, by unfold ChainK; ring⟩

/-- Edge congruence: when `m < 39`, the power term is divisible
by `3`, so `K2 ≡ -284 (mod 3)`, i.e. `K2 ≡ 1 (mod 3)`. -/
theorem k2_mod_three (hm : m < 39) (h : ChainK m K1 K2) :
    K2 % 3 = 1 := by
  have hpow : (3 : ℤ) ∣ 3 ^ (39 - m) * K1 := by
    apply Dvd.dvd.mul_right
    exact dvd_pow_self 3 (by omega : 39 - m ≠ 0)
  unfold ChainK at h
  omega

/-- Composition/scaling: two chain identities at grades `m ≤ 39`
combine after multiplying the first by `3^(39-m)`-style factors.
Concretely, if `K2 + 3^a * K1 = -284` and `K3 + 3^b * K2 = -284`
then `K3 - 3^b * 3^a * K1 = -284 - 284 * 3^b` up to sign
bookkeeping stated exactly below. -/
theorem compose {a b : ℕ} {K1 K2 K3 : ℤ}
    (h1 : K2 + 3 ^ a * K1 = -284)
    (h2 : K3 + 3 ^ b * K2 = -284) :
    K3 - 3 ^ (a + b) * K1 = -284 + 284 * 3 ^ b := by
  have hpow : (3 : ℤ) ^ (a + b) = 3 ^ b * 3 ^ a := by
    rw [pow_add]; ring
  rw [hpow]
  linarith [h1, h2, congrArg (fun x : ℤ => 3 ^ b * x) h1]

/-- Difference form: two solutions at the same grade with first
constants differing by `d` have second constants differing by
`-3^(39-m) * d`; the identity is affine, not merely existential. -/
theorem k2_sub (h : ChainK m K1 K2) (h' : ChainK m K1' K2') :
    K2 - K2' = -3 ^ (39 - m) * (K1 - K1') := by
  unfold ChainK at h h'
  linarith

#print axioms k2_eq
#print axioms k2_mod_three
#print axioms compose

end ChainKComposition
