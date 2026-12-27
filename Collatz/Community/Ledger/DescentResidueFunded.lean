import Collatz.Community.Ledger.OriginalWalletGraphUnconditional
import Collatz.Ledger.OddMergerObstruction

/-! # Descent residues fund lower arms (`OriginalWalletGraph.Funded`)

Formalizes the descent-residue funding lemma from `@mali` note `n-9cdc01b188` (draft B):
if `2 * 196609 * 3^o ≤ 2^t`, `rho < 2^t`, the first `t` shortcut steps of `rho` have `o` odd steps
(`shortcutOddCount t rho = o`, equivalently `shortcutSlope t rho = 3^o`), and
`196609 * shortcutStep^[t] rho ≤ 2^(t - 1)`, then every positive `X ≤ B` with `X % 2^t = rho`
and `2^t ≤ B` satisfies `196609 * shortcutStep^[t] X ≤ B` and hence `OriginalWalletGraph.Funded B X`.

Also packages the decidable predicate `DescentResidue` and the 4-edge original-wallet graph relay
corollaries (`reach_of_funded_relay`, `callback_of_descent_relay`) connecting funded lower arms
and an upper-arm relay `T^i (4c - 1) = 6B - 1` directly to `OriginalWalletGraph.Callback B`.
-/

namespace CollatzConjecture.DescentResidueFunded

open Function

/-- Positive inputs remain positive under iterated shortcut steps. -/
theorem shortcutIterate_pos {n : ℕ} (hn : 0 < n) (t : ℕ) : 0 < shortcutStep^[t] n := by
  have hmul : 0 < shortcutSlope t n * n := Nat.mul_pos (shortcutSlope_pos t n) hn
  have hle := shortcutSlope_mul_le_shortcutIterate t n
  by_contra h
  have hz : shortcutStep^[t] n = 0 := by omega
  rw [hz, Nat.mul_zero] at hle
  omega

/-- General descent-residue inequality for any positive multiplier `K`:
writing `X = rho + 2^t * q`, we have `T^t X = T^t rho + 3^o * q`, so
`2 * K * T^t X ≤ 2^t + 2^t * q ≤ B + X ≤ 2 * B`. -/
theorem scaled_iterate_le_of_descent_residue {K B X t o rho : ℕ}
    (hK : 0 < K)
    (hslope : 2 * K * 3 ^ o ≤ 2 ^ t)
    (hodd : shortcutOddCount t rho = o)
    (hrem : K * shortcutStep^[t] rho ≤ 2 ^ (t - 1))
    (hmod : X % 2 ^ t = rho)
    (hX_le : X ≤ B)
    (ht_le : 2 ^ t ≤ B) :
    K * shortcutStep^[t] X ≤ B := by
  have ht_pos : 1 ≤ t := by
    rcases t with _ | t
    · have h3 : 1 ≤ 3 ^ o := Nat.one_le_pow o 3 (by decide)
      have h2 : 2 ≤ 2 * K * 3 ^ o := by nlinarith
      simp at hslope
      omega
    · omega
  have htwo : 2 * 2 ^ (t - 1) = 2 ^ t := by
    conv_rhs => rw [← Nat.sub_add_cancel ht_pos, pow_succ, Nat.mul_comm]
  let q := X / 2 ^ t
  have hX_eq : rho + 2 ^ t * q = X := by
    rw [← hmod]
    exact Nat.mod_add_div X (2 ^ t)
  have hstep : shortcutStep^[t] X = shortcutStep^[t] rho + 3 ^ o * q := by
    conv_lhs => rw [← hX_eq]
    rw [shortcutIterate_add_pow, shortcutSlope_eq_three_pow, hodd]
  have hdouble : 2 * (K * shortcutStep^[t] X) ≤ 2 * B := by
    calc
      2 * (K * shortcutStep^[t] X)
          = 2 * (K * shortcutStep^[t] rho) + (2 * K * 3 ^ o) * q := by
            rw [hstep]; ring
      _ ≤ 2 * 2 ^ (t - 1) + 2 ^ t * q :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 hrem) (Nat.mul_le_mul_right q hslope)
      _ = 2 ^ t + 2 ^ t * q := by rw [htwo]
      _ ≤ B + X := Nat.add_le_add ht_le (by omega)
      _ ≤ B + B := Nat.add_le_add_left hX_le B
      _ = 2 * B := by ring
  omega

/-- Main theorem (note `n-9cdc01b188`, draft B): a descent residue modulo `2^t` funds every
positive `X ≤ B` in that residue class once `2^t ≤ B`. -/
theorem funded_of_descent_residue {B X t o rho : ℕ}
    (hslope : 2 * 196609 * 3 ^ o ≤ 2 ^ t)
    (_hrho : rho < 2 ^ t)
    (hodd : shortcutOddCount t rho = o)
    (hrem : 196609 * shortcutStep^[t] rho ≤ 2 ^ (t - 1))
    (hmod : X % 2 ^ t = rho)
    (hX_pos : 0 < X)
    (hX_le : X ≤ B)
    (ht_le : 2 ^ t ≤ B) :
    OriginalWalletGraph.Funded B X :=
  ⟨shortcutStep^[t] X, shortcutIterate_pos hX_pos t,
    scaled_iterate_le_of_descent_residue (by decide) hslope hodd hrem hmod hX_le ht_le,
    ⟨t, 0, rfl⟩⟩

/-- Equivalent formulation using `shortcutSlope` directly. -/
theorem funded_of_descent_residue_slope {B X t rho : ℕ}
    (hslope : 2 * 196609 * shortcutSlope t rho ≤ 2 ^ t)
    (hrho : rho < 2 ^ t)
    (hrem : 196609 * shortcutStep^[t] rho ≤ 2 ^ (t - 1))
    (hmod : X % 2 ^ t = rho)
    (hX_pos : 0 < X)
    (hX_le : X ≤ B)
    (ht_le : 2 ^ t ≤ B) :
    OriginalWalletGraph.Funded B X := by
  rw [shortcutSlope_eq_three_pow] at hslope
  exact funded_of_descent_residue hslope hrho rfl hrem hmod hX_pos hX_le ht_le

/-- Decidable descent-residue predicate for the original wallet constant `196609`. -/
def DescentResidue (t rho : ℕ) : Prop :=
  rho < 2 ^ t ∧ 2 * 196609 * shortcutSlope t rho ≤ 2 ^ t ∧
    196609 * shortcutStep^[t] rho ≤ 2 ^ (t - 1)

instance (t rho : ℕ) : Decidable (DescentResidue t rho) := by
  unfold DescentResidue
  infer_instance

theorem funded_of_isDescentResidue {B X t rho : ℕ}
    (hd : DescentResidue t rho)
    (hmod : X % 2 ^ t = rho)
    (hX_pos : 0 < X)
    (hX_le : X ≤ B)
    (ht_le : 2 ^ t ≤ B) :
    OriginalWalletGraph.Funded B X :=
  funded_of_descent_residue_slope hd.2.1 hd.1 hd.2.2 hmod hX_pos hX_le ht_le

/-- An upper-arm relay `T^i (4c - 1) = 6B - 1` connects `9c - 1` and `9B - 1` in `Meet`. -/
theorem meet_nine_of_four_six {B c i : ℕ} (hB : 0 < B) (hc : 0 < c)
    (hrelay : shortcutStep^[i] (4 * c - 1) = 6 * B - 1) :
    OriginalWalletGraph.Meet (9 * c - 1) (9 * B - 1) := by
  have h1 : shortcutStep (4 * c - 1) = 6 * c - 1 := by
    have hne : ¬ Even (4 * c - 1) := by rw [Nat.even_iff]; omega
    simp [shortcutStep, hne]
    omega
  have h2 : shortcutStep (6 * c - 1) = 9 * c - 1 := by
    have hne : ¬ Even (6 * c - 1) := by rw [Nat.even_iff]; omega
    simp [shortcutStep, hne]
    omega
  have h3 : shortcutStep (6 * B - 1) = 9 * B - 1 := by
    have hne : ¬ Even (6 * B - 1) := by rw [Nat.even_iff]; omega
    simp [shortcutStep, hne]
    omega
  have m_c : OriginalWalletGraph.Meet (9 * c - 1) (4 * c - 1) :=
    ⟨0, 2, by simp [Function.iterate_succ_apply, h1, h2]⟩
  have m_r : OriginalWalletGraph.Meet (4 * c - 1) (6 * B - 1) := ⟨i, 0, hrelay⟩
  have m_B : OriginalWalletGraph.Meet (6 * B - 1) (9 * B - 1) := ⟨1, 0, h3⟩
  exact OriginalWalletGraph.meet_trans m_c (OriginalWalletGraph.meet_trans m_r m_B)

/-- Two funded lower arms (`B` and `c ∈ E B`) plus an upper-arm meeting give a 4-edge path
`vB B — vOne B — vLow B c — vHigh B c — vU B` in `OriginalWalletGraph`. -/
theorem reach_of_funded_relay {B c : ℕ} (ec : OriginalWalletGraph.E B c)
    (hfB : OriginalWalletGraph.Funded B B)
    (hfc : OriginalWalletGraph.Funded B c)
    (hup : OriginalWalletGraph.Meet (9 * c - 1) (9 * B - 1)) :
    OriginalWalletGraph.Reach B (OriginalWalletGraph.vB B) (OriginalWalletGraph.vU B) := by
  have e1 : OriginalWalletGraph.Edge B (OriginalWalletGraph.vB B) (OriginalWalletGraph.vOne B) :=
    Or.inr (Or.inr (Or.inr ⟨rfl, hfB⟩))
  have e2 : OriginalWalletGraph.Edge B (OriginalWalletGraph.vOne B) (OriginalWalletGraph.vLow B c ec) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, hfc⟩))
  have e3 : OriginalWalletGraph.Edge B (OriginalWalletGraph.vLow B c ec)
      (OriginalWalletGraph.vHigh B c ec) :=
    Or.inr (Or.inl ⟨c, ec, Or.inl ⟨rfl, rfl⟩⟩)
  have e4 : OriginalWalletGraph.Edge B (OriginalWalletGraph.vHigh B c ec)
      (OriginalWalletGraph.vU B) :=
    Or.inl hup
  exact (((Relation.ReflTransGen.single e1).tail e2).tail e3).tail e4

/-- Unconditional callback (`Step` at `B` under `Below`) from an upper-arm relay and two
descent residues funding `B` and `c`. -/
theorem callback_of_descent_relay {B c tB oB rhoB tc oc rhoc i : ℕ}
    (hB_pos : 0 < B) (hB_S : TriplingMersenneSupport.S B)
    (ec : OriginalWalletGraph.E B c)
    (hrelay : shortcutStep^[i] (4 * c - 1) = 6 * B - 1)
    (hslopeB : 2 * 196609 * 3 ^ oB ≤ 2 ^ tB) (hrhoB : rhoB < 2 ^ tB)
    (hoddB : shortcutOddCount tB rhoB = oB)
    (hremB : 196609 * shortcutStep^[tB] rhoB ≤ 2 ^ (tB - 1))
    (hmodB : B % 2 ^ tB = rhoB) (htB_le : 2 ^ tB ≤ B)
    (hslopec : 2 * 196609 * 3 ^ oc ≤ 2 ^ tc) (hrhoc : rhoc < 2 ^ tc)
    (hoddc : shortcutOddCount tc rhoc = oc)
    (hremc : 196609 * shortcutStep^[tc] rhoc ≤ 2 ^ (tc - 1))
    (hmodc : c % 2 ^ tc = rhoc) (htc_le : 2 ^ tc ≤ B) :
    OriginalWalletGraph.Callback B :=
  (OriginalWalletGraphUnconditional.callback_iff_reach_unconditional hB_pos hB_S).mpr
    (reach_of_funded_relay ec
      (funded_of_descent_residue hslopeB hrhoB hoddB hremB hmodB hB_pos le_rfl htB_le)
      (funded_of_descent_residue hslopec hrhoc hoddc hremc hmodc ec.1 (le_of_lt ec.2.2) htc_le)
      (meet_nine_of_four_six hB_pos ec.1 hrelay))

/-- Sanity check that `DescentResidue` is decidable by the kernel. -/
theorem descentResidue_zero_nineteen : DescentResidue 19 0 := by decide

#print axioms funded_of_descent_residue
#print axioms funded_of_descent_residue_slope
#print axioms funded_of_isDescentResidue
#print axioms callback_of_descent_relay

end CollatzConjecture.DescentResidueFunded
