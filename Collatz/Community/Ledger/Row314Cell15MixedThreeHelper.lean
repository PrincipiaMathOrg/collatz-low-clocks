/-
Mixed dyadic-ternary three-helper template on ray 15.0, subclass
`k = 5372002234624 mod 15045919506432`, from tcejvan19 findings
n-546664ce56 (part lean-af1dad31555a).

Exact contacts on the subclass, uniformly in `z`:
`T^56 B = T^102 L`, `T^102 (9L-1) = T^88 F`,
`T^88 (9F-1) = T^106 (9R-1)`, `T^106 R = T^56 (9B-1)`.
Hence `Q B` follows from `Q L`, `Q F`, `Q R` for every
shortcut-invariant predicate.  Affordability `0 < D < 2^35 * B`
for `D = L, R, F` and the helper residues are proved for every `k`.

Shield certification of the three helpers (left cert `1036336 mod 3^15`,
middle gate `b81_64[0]` / ticket `replace729_547[31]`, right whole-ray
certificate) and the Middle/cell15 Paid consumer are explicit hypotheses
of `q_of_helpers`; they are not proved here.  No callback is discharged.
-/

import Mathlib.Tactic.Ring

namespace Row314Cell15MixedThreeHelper

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 0 then 0 else 1) + oddCount n (T x)

theorem iter_add (m n x : Nat) : iter (m + n) x = iter m (iter n x) := by
  induction n generalizing x with
  | zero => simp [iter]
  | succ n ih =>
      have h : m + (n + 1) = (m + n) + 1 := by omega
      rw [h]
      show iter (m + n) (T x) = iter m (iter n (T x))
      exact ih (x := T x)

theorem iter_add_pow (n a t : Nat) :
    iter n (a + 2 ^ n * t) = iter n a + 3 ^ oddCount n a * t := by
  induction n generalizing a t with
  | zero => simp [iter, oddCount]
  | succ n ih =>
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
        rw [pow_succ]; ring
      by_cases ha : a % 2 = 0
      · have hT : T (a + 2 ^ (n + 1) * t) = T a + 2 ^ n * t := by
          unfold T
          rw [hpow]
          have hpar : (a + 2 * 2 ^ n * t) % 2 = 0 := by rw [Nat.mul_assoc]; omega
          rw [if_pos hpar, if_pos ha]
          set u := 2 ^ n * t with hu
          have h1 : 2 * 2 ^ n * t = 2 * u := by rw [hu, Nat.mul_assoc]
          rw [h1]
          omega
        show iter n (T (a + 2 ^ (n + 1) * t)) = iter n (T a) + 3 ^ oddCount (n + 1) a * t
        rw [hT, ih]
        have hoc : oddCount (n + 1) a = oddCount n (T a) := by
          show (if a % 2 = 0 then 0 else 1) + oddCount n (T a) = _
          rw [if_pos ha]; omega
        rw [hoc]
      · have hT : T (a + 2 ^ (n + 1) * t) = T a + 2 ^ n * (3 * t) := by
          unfold T
          rw [hpow]
          have hpar : ¬ (a + 2 * 2 ^ n * t) % 2 = 0 := by rw [Nat.mul_assoc]; omega
          rw [if_neg hpar, if_neg ha]
          set u := 2 ^ n * t with hu
          have h1 : 2 * 2 ^ n * t = 2 * u := by rw [hu, Nat.mul_assoc]
          have h2 : 2 ^ n * (3 * t) = 3 * u := by rw [hu]; ring
          rw [h1, h2]
          omega
        show iter n (T (a + 2 ^ (n + 1) * t)) = iter n (T a) + 3 ^ oddCount (n + 1) a * t
        rw [hT, ih]
        have hoc : oddCount (n + 1) a = 1 + oddCount n (T a) := by
          show (if a % 2 = 0 then 0 else 1) + oddCount n (T a) = _
          rw [if_neg ha]
        rw [hoc, show 1 + oddCount n (T a) = oddCount n (T a) + 1 from by omega, pow_succ]
        have : 3 ^ oddCount n (T a) * (3 * t)
            = (3 ^ oddCount n (T a) * 3) * t := by
          rw [Nat.mul_assoc, Nat.mul_comm 3 t, ← Nat.mul_assoc]
        rw [this]

def B (k : Nat) : Nat := 26418770874358066 + 36520347436056576 * k
def L (k : Nat) : Nat := 31483272013853342642420626 + 43521329506126650289422336 * k
def R (k : Nat) : Nat := 503732352221652778578445330 + 696341272098026404630757376 * k
def F (k : Nat) : Nat := 37822585635295073092519570 + 52284565958806815041912832 * k

def Bz (z : Nat) : Nat := 196187388035767213993364445490 + 549482207869837514650347896832 * z
def Lz (z : Nat) : Nat := 233796679360751274925550418684740582290 + 654818420562085528442706783619516465152 * z
def Rz (z : Nat) : Nat := 3740746869772020398808806698252149031954 + 10477094728993368455083308537912263442432 * z
def Fz (z : Nat) : Nat := 280872805167093954123511284796512814738 + 786669370844941983419055030638607335424 * z

theorem subclass_forms (z : Nat) :
    Bz z = B (5372002234624 + 15045919506432 * z) ∧
    Lz z = L (5372002234624 + 15045919506432 * z) ∧
    Rz z = R (5372002234624 + 15045919506432 * z) ∧
    Fz z = F (5372002234624 + 15045919506432 * z) := by
  refine ⟨by unfold Bz B; ring, by unfold Lz L; ring, by unfold Rz R; ring, by unfold Fz F; ring⟩

theorem helper_residues (k : Nat) :
    L k % 576 = 82 ∧ L k % 9 = 1 ∧ R k % 576 = 82 ∧ R k % 9 = 1 ∧
    F k % 576 = 82 ∧ F k % 9 = 1 := by
  unfold L R F; omega

theorem buyer_subclass_residue (z : Nat) : Bz z % 2304 = 2098 := by
  unfold Bz; omega

theorem affordable (k : Nat) :
    0 < L k ∧ L k < 2 ^ 35 * B k ∧
    0 < R k ∧ R k < 2 ^ 35 * B k ∧
    0 < F k ∧ F k < 2 ^ 35 * B k := by
  unfold L R F B
  refine ⟨by omega, ?_, by omega, ?_, by omega, ?_⟩ <;> omega

/-- Affine run: slope `2^n * 3^e` keeps the parity word of the intercept. -/
theorem run (n e a z : Nat) :
    iter n (a + 2 ^ n * (3 ^ e * z)) =
      iter n a + 3 ^ (oddCount n a + e) * z := by
  rw [iter_add_pow, pow_add]; ring

theorem contact_BL (z : Nat) : iter 56 (Bz z) = iter 102 (Lz z) := by
  have h0 : Bz z = 196187388035767213993364445490 + 2 ^ 56 * (3 ^ 27 * z) := by unfold Bz; omega
  have r0 : iter 56 (Bz z) = iter 56 196187388035767213993364445490 + 3 ^ (29 + 27) * z := by
    rw [h0, run, show oddCount 56 196187388035767213993364445490 = 29 from by decide +kernel]
  have h1 : Lz z = 233796679360751274925550418684740582290 + 2 ^ 102 * (3 ^ 17 * z) := by unfold Lz; omega
  have r1 : iter 102 (Lz z) = iter 102 233796679360751274925550418684740582290 + 3 ^ (39 + 17) * z := by
    rw [h1, run, show oddCount 102 233796679360751274925550418684740582290 = 39 from by decide +kernel]
  rw [r0, r1]
  norm_num [show iter 56 196187388035767213993364445490 = iter 102 233796679360751274925550418684740582290 from by decide +kernel]

theorem contact_LF (z : Nat) : iter 102 (9 * Lz z - 1) = iter 88 (Fz z) := by
  have h0 : 9 * Lz z - 1 = 2104170114246761474329953768162665240609 + 2 ^ 102 * (3 ^ 19 * z) := by unfold Lz; omega
  have r0 : iter 102 (9 * Lz z - 1) = iter 102 2104170114246761474329953768162665240609 + 3 ^ (41 + 19) * z := by
    rw [h0, run, show oddCount 102 2104170114246761474329953768162665240609 = 41 from by decide +kernel]
  have h1 : Fz z = 280872805167093954123511284796512814738 + 2 ^ 88 * (3 ^ 26 * z) := by unfold Fz; omega
  have r1 : iter 88 (Fz z) = iter 88 280872805167093954123511284796512814738 + 3 ^ (34 + 26) * z := by
    rw [h1, run, show oddCount 88 280872805167093954123511284796512814738 = 34 from by decide +kernel]
  rw [r0, r1]
  norm_num [show iter 102 2104170114246761474329953768162665240609 = iter 88 280872805167093954123511284796512814738 from by decide +kernel]

theorem contact_FR (z : Nat) : iter 88 (9 * Fz z - 1) = iter 106 (9 * Rz z - 1) := by
  have h0 : 9 * Fz z - 1 = 2527855246503845587111601563168615332641 + 2 ^ 88 * (3 ^ 28 * z) := by unfold Fz; omega
  have r0 : iter 88 (9 * Fz z - 1) = iter 88 2527855246503845587111601563168615332641 + 3 ^ (43 + 28) * z := by
    rw [h0, run, show oddCount 88 2527855246503845587111601563168615332641 = 43 from by decide +kernel]
  have h1 : 9 * Rz z - 1 = 33666721827948183589279260284269341287585 + 2 ^ 106 * (3 ^ 19 * z) := by unfold Rz; omega
  have r1 : iter 106 (9 * Rz z - 1) = iter 106 33666721827948183589279260284269341287585 + 3 ^ (52 + 19) * z := by
    rw [h1, run, show oddCount 106 33666721827948183589279260284269341287585 = 52 from by decide +kernel]
  rw [r0, r1]
  norm_num [show iter 88 2527855246503845587111601563168615332641 = iter 106 33666721827948183589279260284269341287585 from by decide +kernel]

theorem contact_RB (z : Nat) : iter 106 (Rz z) = iter 56 (9 * Bz z - 1) := by
  have h0 : Rz z = 3740746869772020398808806698252149031954 + 2 ^ 106 * (3 ^ 17 * z) := by unfold Rz; omega
  have r0 : iter 106 (Rz z) = iter 106 3740746869772020398808806698252149031954 + 3 ^ (34 + 17) * z := by
    rw [h0, run, show oddCount 106 3740746869772020398808806698252149031954 = 34 from by decide +kernel]
  have h1 : 9 * Bz z - 1 = 1765686492321904925940280009409 + 2 ^ 56 * (3 ^ 29 * z) := by unfold Bz; omega
  have r1 : iter 56 (9 * Bz z - 1) = iter 56 1765686492321904925940280009409 + 3 ^ (22 + 29) * z := by
    rw [h1, run, show oddCount 56 1765686492321904925940280009409 = 22 from by decide +kernel]
  rw [r0, r1]
  norm_num [show iter 106 3740746869772020398808806698252149031954 = iter 56 1765686492321904925940280009409 from by decide +kernel]


theorem iter_invariant {P : Nat → Prop} (hP : ∀ x, P (T x) ↔ P x) :
    ∀ n x, P (iter n x) ↔ P x
  | 0, _ => Iff.rfl
  | n + 1, x => (iter_invariant hP n (T x)).trans (hP x)

/-- The three-helper Q-chain.  `hL`, `hF`, `hR` are exactly where Shield
certification, price and the Middle/cell15 Paid consumer must be supplied. -/
theorem q_of_helpers {P : Nat → Prop} (hP : ∀ x, P (T x) ↔ P x) (z : Nat)
    (hL : P (Lz z) ↔ P (9 * Lz z - 1))
    (hF : P (Fz z) ↔ P (9 * Fz z - 1))
    (hR : P (Rz z) ↔ P (9 * Rz z - 1)) :
    P (Bz z) ↔ P (9 * Bz z - 1) := by
  have e1 : P (Bz z) ↔ P (Lz z) := by
    rw [← iter_invariant hP 56 (Bz z), ← iter_invariant hP 102 (Lz z), contact_BL]
  have e2 : P (9 * Lz z - 1) ↔ P (Fz z) := by
    rw [← iter_invariant hP 102 (9 * Lz z - 1), ← iter_invariant hP 88 (Fz z),
      contact_LF]
  have e3 : P (9 * Fz z - 1) ↔ P (9 * Rz z - 1) := by
    rw [← iter_invariant hP 88 (9 * Fz z - 1),
      ← iter_invariant hP 106 (9 * Rz z - 1), contact_FR]
  have e4 : P (Rz z) ↔ P (9 * Bz z - 1) := by
    rw [← iter_invariant hP 106 (Rz z), ← iter_invariant hP 56 (9 * Bz z - 1),
      contact_RB]
  exact e1.trans (hL.trans (e2.trans (hF.trans (e3.trans (hR.symm.trans e4)))))

#print axioms contact_BL
#print axioms affordable
#print axioms q_of_helpers

end Row314Cell15MixedThreeHelper
