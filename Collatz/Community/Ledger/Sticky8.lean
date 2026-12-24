import Collatz.Community.Ledger.Sticky

/- Sticky endpoint identity at (k,d) = (-2,5/4), N = 8 (extension of
   `Sticky.sticky_endpoint_6` in Collatz/Community/Ledger/Sticky.lean,
   whose n-generic reflection lemmas are reused via the import).

   State: z = (9x+5)/4 as a residue mod 3^9 (4 inverse is 4921 mod 3^9).
   Claim: for every x < 3^8, if F_8(x) = F_8(z) = J (IsMin 8 below), then
   there are min-cost words on both arms whose returned offset is
   exactly d' = 5/4, i.e. the integer equation
     9*a1 + 5*2^(8+J) = 4*a2 + 5*3^8
   (the N=6 header in Sticky.lean derives this equivalence over Q).

   Cost benchmark (before submitting, per the part goal): an exact
   Python mirror of cheapB2/wordsA/checkFrom over all x < 6561 ran in
   1.03s (2.04M cheapB2 calls, 0 failures, max equal min-cost J = 9)
   vs 0.16s (0.33M calls) for the N=6 range x < 2187: about 6.4x the
   N=6 work.  N=6 kernel decide took 58.6s user / 2.7GB; projected
   N=8 kernel cost is therefore roughly 6 minutes.  The decide below
   is split into three range chunks as a hedge.  No native_decide.

   Honest framing (as in Sticky.lean): per the kernel7 h-invariant
   this sticky component is UNREACHABLE from (0,8); this is a
   within-component finite certificate only.  It discharges no
   noDivergentOrbit/noNontrivialCycle callback and does not prove
   Collatz. -/
namespace Sticky8

/-- The sticky partner residue `z = (9x+5)/4 mod 3^9`
    (`4921 = 4⁻¹ mod 3^9`). -/
def zRes8 (x : Nat) : Nat := (9 * x + 5) * 4921 % 19683

/-- Exists exact-total-`J` words on both arms with `d' = 5/4`
    (integer form `9 a1 + 5*2^(8+J) = 4 a2 + 5*3^8`), given the two
    `a`-lists. -/
def pairExistsAux8 (J : Nat) (l1 l2 : List Nat) : Bool :=
  l1.any fun a1 => l2.any fun a2 => 9 * a1 + 5 * 2 ^ (8 + J) == 4 * a2 + 5 * 3 ^ 8

def pairExists8 (J x z : Nat) : Bool :=
  pairExistsAux8 J (Sticky.wordsA 8 J x) (Sticky.wordsA 8 J z)

/-- Search `J` upward from `j` (`fuel` trials): the first `J` where at
    least one arm is cheap decides, as in `Sticky.checkFrom`. -/
def checkFrom8 (x z j : Nat) : Nat -> Bool
  | 0 => true
  | fuel + 1 =>
      match Sticky.cheapB2 8 j x, Sticky.cheapB2 8 j z with
      | true, true => pairExists8 j x z
      | false, false => checkFrom8 x z (j + 1) fuel
      | _, _ => true

/-- Per-address decidable check: unit arms are cheap by `J <= 24`
    (`Sticky.cheap_bound`), so searching `J < 25` suffices. -/
def stickyB8 (x : Nat) : Bool := checkFrom8 x (zRes8 x) 0 25

/-- Decidable core, chunk 1: `x` in `[0, 2187)`. -/
theorem sticky_check8_a : Sticky.allK 6561 stickyB8 12 0 = true := by decide +kernel

/-- Decidable core, chunk 2: `x` in `[2187, 4374)`. -/
theorem sticky_check8_b : Sticky.allK 6561 stickyB8 12 2187 = true := by decide +kernel

/-- Decidable core, chunk 3: `x` in `[4374, 6561)`. -/
theorem sticky_check8_c : Sticky.allK 6561 stickyB8 12 4374 = true := by decide +kernel

#print axioms sticky_check8_a

/-- If both arms first become cheap at `J <= 24`, `checkFrom8` reduces
    to `pairExists8 J`. -/
theorem checkFrom8_eq {x z J : Nat} (hJ : J ≤ 24)
    (htruex : Sticky.cheapB2 8 J x = true) (htruez : Sticky.cheapB2 8 J z = true)
    (hfalse : ∀ j, j < J -> Sticky.cheapB2 8 j x = false ∧ Sticky.cheapB2 8 j z = false) :
    checkFrom8 x z 0 25 = pairExists8 J x z := by
  have key : ∀ fuel j, j ≤ J -> J < j + fuel ->
      checkFrom8 x z j fuel = pairExists8 J x z := by
    intro fuel
    induction fuel with
    | zero => intro j hj hlt; omega
    | succ fuel ih =>
      intro j hj hlt
      by_cases hje : j = J
      · subst hje; simp [checkFrom8, htruex, htruez]
      · obtain ⟨hfx, hfz⟩ := hfalse j (by omega)
        simp only [checkFrom8, hfx, hfz]
        exact ih (j + 1) (by omega) (by omega)
  exact key 25 0 (by omega) (by omega)

/-- The N=8 sticky endpoint identity, reflected form: whenever
    `F_8(x) = F_8(zRes8 x) = J` (both `IsMin 8 J`), there are
    min-cost words on both arms (exact total `J`, constants
    `a1, a2`) with `d' = 5/4` exactly, i.e.
    `9*a1 + 5*2^(8+J) = 4*a2 + 5*3^8`. -/
theorem sticky_endpoint_8 : ∀ x, x < 6561 -> ∀ J,
    Sticky.IsMin 8 J x -> Sticky.IsMin 8 J (zRes8 x) ->
    ∃ a1 a2, Sticky.WordA 8 J x a1 ∧ Sticky.WordA 8 J (zRes8 x) a2 ∧
      9 * a1 + 5 * 2 ^ (8 + J) = 4 * a2 + 5 * 3 ^ 8 := by
  intro x hx J hminx hminz
  have hxunit : x % 3 ≠ 0 := hminx.1.1
  have hJ : J ≤ 24 := by
    by_cases hgt : J ≤ 24
    · exact hgt
    · exact absurd (Sticky.cheap_bound 8 x hxunit) (hminx.2 24 (by omega))
  have hfalse : ∀ j, j < J ->
      Sticky.cheapB2 8 j x = false ∧ Sticky.cheapB2 8 j (zRes8 x) = false := by
    intro j hj
    have hfx : Sticky.cheapB2 8 j x = false := by
      cases h : Sticky.cheapB2 8 j x with
      | false => rfl
      | true => exact absurd ((Sticky.cheapB2_eq_true_iff 8 j x).mp h) (hminx.2 j hj)
    have hfz : Sticky.cheapB2 8 j (zRes8 x) = false := by
      cases h : Sticky.cheapB2 8 j (zRes8 x) with
      | false => rfl
      | true => exact absurd ((Sticky.cheapB2_eq_true_iff 8 j (zRes8 x)).mp h) (hminz.2 j hj)
    exact ⟨hfx, hfz⟩
  have hcheck : stickyB8 x = true := by
    by_cases h1 : x < 2187
    · exact Sticky.allK_apply 12 0 sticky_check8_a x (by omega) (by omega) hx
    · by_cases h2 : x < 4374
      · exact Sticky.allK_apply 12 2187 sticky_check8_b x (by omega) (by omega) hx
      · exact Sticky.allK_apply 12 4374 sticky_check8_c x (by omega) (by omega) hx
  unfold stickyB8 at hcheck
  rw [checkFrom8_eq hJ ((Sticky.cheapB2_eq_true_iff 8 J x).mpr hminx.1)
    ((Sticky.cheapB2_eq_true_iff 8 J (zRes8 x)).mpr hminz.1) hfalse] at hcheck
  unfold pairExists8 pairExistsAux8 at hcheck
  simp only [List.any_eq_true] at hcheck
  obtain ⟨a1, ha1, h2⟩ := hcheck
  obtain ⟨a2, ha2, heq⟩ := h2
  exact ⟨a1, a2, (Sticky.wordsA_mem_iff 8 J x a1).mp ha1,
    (Sticky.wordsA_mem_iff 8 J (zRes8 x) a2).mp ha2, beq_iff_eq.mp heq⟩

#print axioms sticky_endpoint_8

end Sticky8
