/- Checker core for the whole R=969 mod1024 Supports forest
   (n-5ae19bbac0, building on kelvinleung's component method /
   R=457 cover n-1c7b7ea2eb, the 49,490-helper pool n-320bd4108b
   and the z=5,11 checker core lean-748c49e00277), standalone,
   no imports.  Formalizes the generic affine-iteration lemma,
   exact census/partition/price arithmetic of the 1168 used
   helpers and 1430-leaf depth<=18 forest over all 16 branches
   z mod 16 (payload sha256
   18abfd9acd8c001aa26b18e5fd5054cfda3dd7efc9de8a9418a618c5e992537d,
   replayed exactly in Python, verify.py), and soundness
   packaging toward Supports old (B z) (old (B z)) for all z.
   Catalogue links (receipt/Foot-match lemmas,
   Row314FundedBasin.supports_iff_path,
   Row314OriginalWallet.pay_if_original, floor_stock composition)
   and per-leaf checker evaluations are explicit hypotheses; no
   callback is discharged by this file alone. -/
namespace R969WholeForestChecker

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

/-- One affine-form step: form `c + s * z` with prescribed parity `p`. -/
def fstep (p : Bool) (c s : Nat) : Nat × Nat :=
  if p then ((3 * c + 1) / 2, 3 * (s / 2)) else (c / 2, s / 2)

def frun : List Bool -> Nat -> Nat -> Nat × Nat
  | [], c, s => (c, s)
  | p :: ps, c, s => frun ps (fstep p c s).1 (fstep p c s).2

/-- Checker predicate for one contact: at every step the slope is even
    (so parity is constant along the cylinder) and the constant's
    parity matches the prescribed word. -/
def okB : List Bool -> Nat -> Nat -> Bool
  | [], _, _ => true
  | p :: ps, c, s => (s % 2 == 0) && ((c % 2 == 1) == p) && okB ps (fstep p c s).1 (fstep p c s).2

def oddCount : List Bool -> Nat
  | [] => 0
  | p :: ps => (if p then 1 else 0) + oddCount ps

theorem step_form {p : Bool} {c s z : Nat} (hs : s % 2 = 0)
    (hp : (c % 2 == 1) = p) :
    T (c + s * z) = (fstep p c s).1 + (fstep p c s).2 * z := by
  obtain ⟨s', rfl⟩ : ∃ s', s = 2 * s' := ⟨s / 2, by omega⟩
  have hs2 : 2 * s' / 2 = s' := Nat.mul_div_cancel_left s' (by omega)
  cases p <;> simp only [fstep, Bool.false_eq_true, ite_false, ite_true] <;>
    simp only [hs2, Nat.mul_assoc] <;> simp at hp <;> unfold T <;> split <;> omega

/-- Generic affine-iteration lemma: a checker-valid parity word sends
    the whole cylinder `c + s * z` to the affine form `frun ps c s`.
    This is what reduces each forest contact to two
    numeral equalities (constant and slope). -/
theorem iter_frun : ∀ (ps : List Bool) (c s z : Nat), okB ps c s = true ->
    iter ps.length (c + s * z) = (frun ps c s).1 + (frun ps c s).2 * z
  | [], c, s, z, _ => rfl
  | p :: ps, c, s, z, h => by
      simp only [okB, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hs, hp⟩, hok⟩ := h
      show iter ps.length (T (c + s * z)) = _
      rw [step_form hs hp]
      exact iter_frun ps _ _ z hok

theorem fstep_slope_mul {p : Bool} {c s : Nat} (hs : s % 2 = 0) :
    2 * (fstep p c s).2 = (if p then 3 else 1) * s := by
  obtain ⟨s', rfl⟩ : ∃ s', s = 2 * s' := ⟨s / 2, by omega⟩
  have hs2 : 2 * s' / 2 = s' := Nat.mul_div_cancel_left s' (by omega)
  cases p <;> simp [fstep, hs2] <;> omega

/-- Slope bookkeeping: `(frun ps c s).2 * 2 ^ ps.length = 3 ^ oddCount ps * s`,
    i.e. the output slope is `(3^o / 2^n) * s` whenever the checker
    accepts, so contact slope equality is a numeral check. -/
theorem frun_slope : ∀ (ps : List Bool) (c s : Nat), okB ps c s = true ->
    (frun ps c s).2 * 2 ^ ps.length = 3 ^ oddCount ps * s
  | [], c, s, _ => by simp [frun, oddCount]
  | p :: ps, c, s, h => by
      simp only [okB, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hs, -⟩, hok⟩ := h
      have ih := frun_slope ps (fstep p c s).1 (fstep p c s).2 hok
      have hstep := fstep_slope_mul (p := p) (c := c) hs
      simp only [frun, List.length_cons, oddCount]
      have hpow : (2 : Nat) ^ (ps.length + 1) = 2 * 2 ^ ps.length := by
        rw [Nat.pow_succ]; omega
      rw [hpow]
      cases p <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hstep ⊢
      · -- p = false: oddCount unchanged, slope halves
        have : (frun ps (fstep false c s).1 (fstep false c s).2).2 * (2 * 2 ^ ps.length)
            = ((frun ps (fstep false c s).1 (fstep false c s).2).2 * 2 ^ ps.length) * 2 := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ ps.length) 2, ← Nat.mul_assoc]
        rw [this, ih]
        simp only [Nat.zero_add]
        have h2 : (fstep false c s).2 * 2 = s := by omega
        calc 3 ^ oddCount ps * (fstep false c s).2 * 2
            = 3 ^ oddCount ps * ((fstep false c s).2 * 2) := by
              rw [Nat.mul_assoc]
          _ = 3 ^ oddCount ps * s := by rw [h2]
      · -- p = true: oddCount +1, slope times 3/2
        have h3 : 3 ^ (1 + oddCount ps) = 3 * 3 ^ oddCount ps := by
          have hcomm : 1 + oddCount ps = oddCount ps + 1 := by omega
          rw [hcomm, Nat.pow_succ, Nat.mul_comm]
        have : (frun ps (fstep true c s).1 (fstep true c s).2).2 * (2 * 2 ^ ps.length)
            = ((frun ps (fstep true c s).1 (fstep true c s).2).2 * 2 ^ ps.length) * 2 := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ ps.length) 2, ← Nat.mul_assoc]
        rw [this, ih, h3]
        have h2 : (fstep true c s).2 * 2 = 3 * s := by omega
        calc 3 ^ oddCount ps * (fstep true c s).2 * 2
            = 3 ^ oddCount ps * ((fstep true c s).2 * 2) := by
              rw [Nat.mul_assoc]
          _ = 3 ^ oddCount ps * (3 * s) := by rw [h2]
          _ = 3 * 3 ^ oddCount ps * s := by
              rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ oddCount ps) 3, Nat.mul_assoc]

theorem mod_of_slope_mul {c s m q z : Nat} (hs : s = m * q) :
    (c + s * z) % m = c % m := by
  subst hs; rw [Nat.mul_assoc]; exact Nat.add_mul_mod_self_left c m (q * z)

/-- Price comparison on both coefficients gives it on the whole cylinder:
    `c < 2^30 * B` for every `z` from the constant/slope bounds the
    receipt lemmas supply. -/
theorem price_of {ca sa cb sb z : Nat}
    (hc : ca < 2 ^ 30 * cb) (hs : sa ≤ 2 ^ 30 * sb) :
    ca + sa * z < 2 ^ 30 * (cb + sb * z) := by
  have h1 : sa * z ≤ (2 ^ 30 * sb) * z := Nat.mul_le_mul_right z hs
  have h2 : 2 ^ 30 * (cb + sb * z) = 2 ^ 30 * cb + (2 ^ 30 * sb) * z := by
    rw [Nat.mul_add, Nat.mul_assoc]
  omega




/-- Buyer form for R = 969 + 1024z. -/
def B (z : Nat) : Nat := 20506315821707026 + 21641687369515008 * z

/-- Branch z = b mod 16, parametrized by w (z = b + 16w); the
    slope is 16 * 21641687369515008 = 346266997912240128. -/
theorem B_branch (b w : Nat) :
    B (b + 16 * w) = (20506315821707026 + 21641687369515008 * b)
      + 346266997912240128 * w := by
  unfold B; omega

theorem B_mod576 (z : Nat) : B z % 576 = 82 :=
  mod_of_slope_mul (s := 21641687369515008) (m := 576) (q := 37572373905408) rfl

theorem B_mod9 (z : Nat) : B z % 9 = 1 :=
  mod_of_slope_mul (s := 21641687369515008) (m := 9) (q := 2404631929946112) rfl

/-- Same ray-40 buyer residue as the R=457 class, all branches. -/
theorem B_mod_ray40 (z : Nat) : B z % 18345885696 = 280260370 :=
  mod_of_slope_mul (s := 21641687369515008) (m := 18345885696) (q := 1179648) rfl

theorem B_pos (z : Nat) : 0 < B z := by unfold B; omega

/- Exact census arithmetic (Python replay, verify.py; enumeration
   itself is the explicit hypothesis in
   `supports_of_branch_forests`). -/

/-- 1168 used helpers: 1084 Interior, 73 Called, 10 Direct,
    1 Floor127; 315 are expanded CRT translates, 853 from the
    earlier pools.  Per-branch used counts (z = 0..15) are
    2, 412, 135, 349, 104, 292, 0, 290, 65, 162, 185, 296,
    171, 472, 262, 154 (union 1168, overlaps across branches). -/
theorem helper_census :
    1084 + 73 + 10 + 1 = 1168 ∧ 1168 - 315 = 853 ∧
    2 + 412 + 135 + 349 + 104 + 292 + 0 + 290 + 65 + 162 + 185
      + 296 + 171 + 472 + 262 + 154 = 3351 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Forest: branch leaf counts (z = 0..15) sum to 1430; only
    z = 10 needs depth 18, z = 0 and z = 6 are single leaves
    (z = 6 a direct arm meet).  Component nodes across the 16
    trees: sum (2 * leaves - 1) = 2 * 1430 - 16 = 2844. -/
theorem forest_census :
    1 + 202 + 43 + 161 + 23 + 134 + 1 + 135 + 17 + 56 + 84 + 129
      + 58 + 232 + 108 + 46 = 1430 ∧
    2 * 1430 - 16 = 2844 := by
  exact ⟨rfl, rfl⟩

/-- Leaf path edges per branch sum to 29361; path endpoint
    nodes 29361 + 1430 = 30791. -/
theorem path_edge_census :
    5 + 4190 + 904 + 3950 + 396 + 2834 + 1 + 2650 + 259 + 955
      + 1516 + 2602 + 1075 + 4611 + 2602 + 811 = 29361 ∧
    29361 + 1430 = 30791 := by
  exact ⟨rfl, rfl⟩

/-- Leaf depth histogram (depths 4..18) sums to 1430. -/
theorem leaf_histogram_sum :
    2 + 3 + 6 + 8 + 28 + 77 + 134 + 233 + 277 + 296 + 216 + 94
      + 49 + 5 + 2 = 1430 := rfl

/-- Dyadic partition exact: histogram weighted by 2^(18-depth)
    sums to 262144 = 16 * 16384, i.e. each of the 16 branches
    contributes 16384 = 2^14 (leaf cylinders partition every
    z = b mod 16 branch, density 1/16 each, whole family
    density 1). -/
theorem leaf_partition :
    2 * 2 ^ 14 + 3 * 2 ^ 13 + 6 * 2 ^ 12 + 8 * 2 ^ 11 + 28 * 2 ^ 10
      + 77 * 2 ^ 9 + 134 * 2 ^ 8 + 233 * 2 ^ 7 + 277 * 2 ^ 6
      + 296 * 2 ^ 5 + 216 * 2 ^ 4 + 94 * 2 ^ 3 + 49 * 2 ^ 2
      + 5 * 2 + 2 = 262144 ∧ 16 * 16384 = 262144 := by
  exact ⟨rfl, rfl⟩

/-- Tightest price margin among the 1168 used helpers: the
    largest helper constant still satisfies a < 2^30 * B0, by
    exactly 1399437569544588938815182 (tightest ratio about
    0.9364; price is not binding).  Pool-wide
    price/residue/not-Raised checks are the enumeration
    hypothesis below. -/
theorem tightest_price_margin :
    20619051384375171952040242 + 1399437569544588938815182
      = 2 ^ 30 * 20506315821707026 := rfl

theorem tightest_price :
    20619051384375171952040242 < 2 ^ 30 * 20506315821707026 := by
  have h := tightest_price_margin; omega

/-- Largest used slope is below 2^30 * slope_B by exactly
    1476920117517481540583424. -/
theorem slope_price_margin :
    21760664753063325144711168 + 1476920117517481540583424
      = 2 ^ 30 * 21641687369515008 := rfl

theorem slope_price :
    21760664753063325144711168 ≤ 2 ^ 30 * 21641687369515008 := by
  have h := slope_price_margin; omega

/-- Soundness packaging.  Hypotheses are exactly the remaining
    landing work: (i) every w lies in a leaf cylinder of its
    branch forest, (ii) each leaf path checker-validates to
    Supports on its cylinder (contacts via `iter_frun`,
    receipts via the catalogue, assembled via
    supports_iff_path), (iii) Supports pays via
    pay_if_original.  Conclusion: Supports on the whole
    R = 969 mod 1024 family, no Source assumption. -/
theorem supports_of_branch_forests {Supports : Nat -> Prop}
    {Leaf : Nat -> Nat -> Nat -> Prop}
    (hpartition : ∀ b w, ∃ r, Leaf b r w)
    (hleaf : ∀ b r w, Leaf b r w -> Supports (B (b + 16 * w))) :
    ∀ z, Supports (B z) := by
  intro z
  obtain ⟨r, hr⟩ := hpartition (z % 16) (z / 16)
  have hz : z = z % 16 + 16 * (z / 16) := by omega
  rw [hz]
  exact hleaf (z % 16) r (z / 16) hr

theorem paid_of_supports {Supports Paid : Nat -> Prop}
    (hpay : ∀ z, Supports (B z) -> Paid (B z))
    (hsup : ∀ z, Supports (B z)) :
    ∀ z, Paid (B z) :=
  fun z => hpay z (hsup z)

end R969WholeForestChecker

#print axioms R969WholeForestChecker.iter_frun
#print axioms R969WholeForestChecker.frun_slope
#print axioms R969WholeForestChecker.supports_of_branch_forests
