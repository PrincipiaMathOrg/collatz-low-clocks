import Collatz.Community.Ledger.CGSevenRowPriceIff

/-! Row identification and Discounted-witness extraction for the seven
rows A-G of the 71 pure binary-slope helper forms (notes
n-2d3dd0019b, n-43c0fecfba), staged toward the necessity projection.
Every row's `w` progression has step divisible by 6561 = 3^8, and the
seven residues `w % 6561` are pairwise distinct
(A 3860, B 4638, C 3504, D 6310, E 6395, F 2021, G 3427), so a
`SevenRow` match is identified by `w % 6561` alone; in particular an
`UnpaidRow` witness has `w % 6561` in the C-G set and cannot occur at
the A or B residue. Also `Discounted c` unpacks to an explicit
residual owner witness `h` with `Guard h`, `Residual h` (hence
not-Paid at the original stock), `h % 8 = 7`, `terminal h c` and the
stock cost bound -- the exact data the necessity projection must
classify. The projection itself (every Discounted 71-form matches an
unpaid C-G row) and hence the full two iff statements remain open;
no claim that an unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGSevenRowWitness
open Row314BatchPointed (Discounted weight)

theorem wA_mod (t : ℕ) : CGSixRowPriceIff.wA t % 6561 = 3860 := by
  have e : CGSixRowPriceIff.wA t = 3860 + 6561 * (186 + 2187 * t) := by
    show 1224206 + 14348907 * t = _
    ring
  rw [e, Nat.add_mul_mod_self_left]

theorem wB_mod (t : ℕ) : CGSixRowPriceIff.wB t % 6561 = 4638 := by
  have e : CGSixRowPriceIff.wB t = 4638 + 6561 * (2 + 9 * t) := by
    show 17760 + 59049 * t = _
    ring
  rw [e, Nat.add_mul_mod_self_left]

theorem wC_mod (t : ℕ) : CGRowArithmetic.wC t % 6561 = 3504 := by
  have e : CGRowArithmetic.wC t = 3504 + 6561 * (4710 + 6561 * t) := by
    show 30905814 + 43046721 * t = _
    ring
  rw [e, Nat.add_mul_mod_self_left]

theorem wD_mod (t : ℕ) : CGRowArithmetic.wD t % 6561 = 6310 := by
  have e : CGRowArithmetic.wD t = 6310 + 6561 * (142867 + 177147 * t) := by
    show 937356697 + 1162261467 * t = _
    ring
  rw [e, Nat.add_mul_mod_self_left]

theorem wE_mod (t : ℕ) : CGRowArithmetic.wE t % 6561 = 6395 :=
  CGRowArithmetic.wE_mod t

theorem wF_mod (t : ℕ) : CGRowArithmetic.wF t % 6561 = 2021 :=
  CGRowArithmetic.wF_mod t

theorem wG_mod (t : ℕ) : CGRowArithmetic.wG t % 6561 = 3427 := by
  have e : CGRowArithmetic.wG t = 3427 + 6561 * (1212451 + 1594323 * t) := by
    show 7954894438 + 10460353203 * t = _
    ring
  rw [e, Nat.add_mul_mod_self_left]

/-- A seven-row match has `w % 6561` in the seven distinct residues. -/
theorem sevenRow_w_mod {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    w % 6561 = 3860 ∨ w % 6561 = 4638 ∨ w % 6561 = 3504 ∨
    w % 6561 = 6310 ∨ w % 6561 = 6395 ∨ w % 6561 = 2021 ∨
    w % 6561 = 3427 := by
  rcases hit with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ |
    ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
  · exact Or.inl (wA_mod t)
  · exact Or.inr (Or.inl (wB_mod t))
  · exact Or.inr (Or.inr (Or.inl (wC_mod t)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (wD_mod t))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (wE_mod t)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (wF_mod t))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (wG_mod t))))))

/-- Row identification: the A residue forces the row A match. -/
theorem sevenRow_eq_A_of_w_mod {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (res : w % 6561 = 3860) :
    ∃ t, c = CGSixRowPriceIff.cA t ∧ w = CGSixRowPriceIff.wA t := by
  rcases hit with hitA | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ |
    ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
  · exact hitA
  · rw [wB_mod] at res; omega
  · rw [wC_mod] at res; omega
  · rw [wD_mod] at res; omega
  · rw [wE_mod] at res; omega
  · rw [wF_mod] at res; omega
  · rw [wG_mod] at res; omega

/-- Row identification: the B residue forces the row B match. -/
theorem sevenRow_eq_B_of_w_mod {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (res : w % 6561 = 4638) :
    ∃ t, c = CGSixRowPriceIff.cB t ∧ w = CGSixRowPriceIff.wB t := by
  rcases hit with ⟨t, -, rfl⟩ | hitB | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ |
    ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
  · rw [wA_mod] at res; omega
  · exact hitB
  · rw [wC_mod] at res; omega
  · rw [wD_mod] at res; omega
  · rw [wE_mod] at res; omega
  · rw [wF_mod] at res; omega
  · rw [wG_mod] at res; omega

/-- An unpaid-row witness has `w % 6561` in the C-G residue set. -/
theorem unpaidRow_w_mod {c w : ℕ}
    (hit : CGWitnessSufficiency.UnpaidRow c w) :
    w % 6561 = 3504 ∨ w % 6561 = 6310 ∨ w % 6561 = 6395 ∨
    w % 6561 = 2021 ∨ w % 6561 = 3427 := by
  rcases hit with ⟨t, -, rfl, -⟩ | ⟨t, -, rfl, -⟩ | ⟨t, -, rfl, -⟩ |
    ⟨t, -, rfl, -⟩ | ⟨t, -, rfl, -⟩
  · exact Or.inl (wC_mod t)
  · exact Or.inr (Or.inl (wD_mod t))
  · exact Or.inr (Or.inr (Or.inl (wE_mod t)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (wF_mod t))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (wG_mod t))))

/-- No unpaid-row witness at the A or B residue. -/
theorem not_unpaidRow_of_w_mod_A {c w : ℕ} (res : w % 6561 = 3860) :
    ¬ CGWitnessSufficiency.UnpaidRow c w := by
  intro hit
  rcases unpaidRow_w_mod hit with h | h | h | h | h <;> omega

theorem not_unpaidRow_of_w_mod_B {c w : ℕ} (res : w % 6561 = 4638) :
    ¬ CGWitnessSufficiency.UnpaidRow c w := by
  intro hit
  rcases unpaidRow_w_mod hit with h | h | h | h | h <;> omega

/-- `Discounted c` unpacked: an explicit residual owner witness with
terminal and stock cost bound, the data necessity must classify. -/
theorem discounted_witness {c : ℕ} (hit : Discounted c) :
    Row314OwnTwoLift.OwnOne c ∧ ∃ h, Row314CommonRank.Guard h ∧
      Row314BatchPointed.Residual h ∧ h % 8 = 7 ∧
      Row314CostedPointed.terminal h c ∧
      CGWitnessSufficiency.stock (Row314CommonRank.parent h) ≤
        CGWitnessSufficiency.stock c := by
  obtain ⟨own, h, guard, residual, branch, term, bound⟩ := hit
  exact ⟨own, h, guard, residual, branch, term, bound⟩

/-- A residual owner is not Paid at the original stock. -/
theorem not_paid_of_residual {h : ℕ}
    (residual : Row314BatchPointed.Residual h) :
    ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock h :=
  residual.2.2.2.1

/-- Seven-row helpers are in the legal phase `c % 9 = 1`. -/
theorem sevenRow_c_mod_nine {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) : c % 9 = 1 := by
  rcases hit with ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩ |
    ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩
  · have e : CGSixRowPriceIff.cA t =
        1 + 9 * (313647681989789306276169 + 3676258543978604182634496 * t) := by
      show 2290970644338283410 + 2 ^ 61 * (1224206 + 14348907 * t) = _
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · have e : CGSixRowPriceIff.cB t =
        1 + 9 * (72807222780941409554249 + 242058175735216736305152 * t) := by
      show 36655530309412587922 + 2 ^ 65 * (17760 + 59049 * t) = _
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · exact (CGRowArithmetic.row_C t).2.1
  · exact (CGRowArithmetic.row_D t).2.1
  · exact (CGRowArithmetic.row_E t).2.1
  · exact (CGRowArithmetic.row_F t).2.1
  · exact (CGRowArithmetic.row_G t).2.1

#print axioms sevenRow_w_mod
#print axioms sevenRow_eq_A_of_w_mod
#print axioms unpaidRow_w_mod
#print axioms discounted_witness
#print axioms sevenRow_c_mod_nine

end CollatzConjecture.CGSevenRowWitness
