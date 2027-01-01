/- Checker core for the whole R=73 mod512 Supports forest
   (n-0f83259de8, building on kelvinleung's 2590-pool/component
   method n-9cc7af5aae, the R=329 closure n-a00d1bf322 and the
   cap38 residual census n-11530f75eb), standalone, no imports.
   Formalizes the generic affine-iteration lemma, exact
   census/partition/price arithmetic of the 789 used helpers
   (604 Interior / 178 Called / 4 Floor127 / 3 Direct) and the
   933-leaf depth<=19 forest (payload sha256
   523f8f3520e1ea8ed919f02dfa8874dbc3407748fc7db4d1b1f7d0d9a1f08a28,
   replayed exactly in Python), and soundness packaging toward
   Supports old (B z) (old (B z)) for all z. Helper/leaf data
   chunks are separate standalone files (R73HelpersInterior1-3,
   R73HelpersCalled, R73HelpersFloorDirect, R73ForestLeaves)
   with decide-checked price/residue/Raised/partition statements.
   Catalogue links (receipt/Foot-match lemmas, floor_stock
   composition, supports_iff_path, pay_if_original) and per-leaf
   path evaluations are explicit hypotheses in the packaging;
   no callback is discharged by this file alone. Note the critic
   steer: if deusalter's all-R generic checker (lean-55665fb21bb7)
   lands, this per-class forest is a fallback/test case. -/
namespace R73ForestChecker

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





/-- Buyer form for R = 73 + 512z. -/
def B (z : Nat) : Nat := 1569839373381394 + 10820843684757504 * z

theorem B_mod576 (z : Nat) : B z % 576 = 82 :=
  mod_of_slope_mul (s := 10820843684757504) (m := 576) (q := 18786186952704) rfl

theorem B_mod9 (z : Nat) : B z % 9 = 1 :=
  mod_of_slope_mul (s := 10820843684757504) (m := 9) (q := 1202315964973056) rfl

/-- Same ray-40 buyer residue as the closed R=329 half. -/
theorem B_mod_ray40 (z : Nat) : B z % 18345885696 = 280260370 :=
  mod_of_slope_mul (s := 10820843684757504) (m := 18345885696) (q := 589824) rfl

theorem B_pos (z : Nat) : 0 < B z := by unfold B; omega

/- Exact census arithmetic (Python replay; enumeration itself is
   in the data chunks / explicit hypothesis below). -/

/-- 789 used helpers: 604 Interior, 178 Called, 4 Floor127,
    3 Direct. Interior chunks 202+202+200. -/
theorem helper_census :
    604 + 178 + 4 + 3 = 789 ∧ 202 + 202 + 200 = 604 := by
  exact ⟨rfl, rfl⟩

/-- Forest: 933 leaves, max depth 19, 0 residuals; component
    nodes 2*933-1 = 1865. Depth histogram (depths 4..19):
    1,2,5,16,35,91,187,231,200,82,39,19,8,8,7,2. -/
theorem forest_census :
    1 + 2 + 5 + 16 + 35 + 91 + 187 + 231 + 200 + 82 + 39 + 19
      + 8 + 8 + 7 + 2 = 933 ∧ 2 * 933 - 1 = 1865 := by
  exact ⟨rfl, rfl⟩

/-- Dyadic partition exact: histogram weighted by 2^(19-depth)
    sums to 524288 = 2^19 (leaf cylinders partition all z,
    density 1; cap18 had 931 leaves + 1 residual, both children
    close at depth 19). -/
theorem leaf_partition :
    1 * 2 ^ 15 + 2 * 2 ^ 14 + 5 * 2 ^ 13 + 16 * 2 ^ 12
      + 35 * 2 ^ 11 + 91 * 2 ^ 10 + 187 * 2 ^ 9 + 231 * 2 ^ 8
      + 200 * 2 ^ 7 + 82 * 2 ^ 6 + 39 * 2 ^ 5 + 19 * 2 ^ 4
      + 8 * 2 ^ 3 + 8 * 2 ^ 2 + 7 * 2 + 2 = 524288 := rfl

/-- Formerly dominant subclasses close early: z=26 mod256 in
    6 leaves, z=18 mod256 in 23 leaves (prefixes 01011000 /
    01001000 LSB-first), each partitioning its subclass. -/
theorem subclass_census : 6 + 23 = 29 ∧ 29 < 933 := by
  exact ⟨rfl, by decide⟩

/-- Tightest price margin among the 789 used helpers: largest
    constant still satisfies a < 2^30 * B0, by exactly
    980960898510 (tightest ratio 0.999999999999418; price is
    nearly binding on the constant). -/
theorem tightest_price_margin :
    1685602192160574080324146 + 980960898510
      = 2 ^ 30 * 1569839373381394 := rfl

theorem tightest_price :
    1685602192160574080324146 < 2 ^ 30 * 1569839373381394 := by
  have h := tightest_price_margin; omega

/-- Largest used slope attains the slope price bound exactly:
    s_max = 2^30 * B1 (slope price is binding, non-strict). -/
theorem slope_price_attained :
    11618792435290403342647296 = 2 ^ 30 * 10820843684757504 := rfl

/-- Soundness packaging. Hypotheses are exactly the remaining
    landing work: (i) every z lies in a leaf cylinder,
    (ii) each leaf path checker-validates to Supports on its
    cylinder (contacts via `iter_frun`, receipts via the
    catalogue chunks, assembled via supports_iff_path),
    (iii) Supports pays via pay_if_original. Conclusion:
    Supports on the whole R=73 mod512 family, no Source
    assumption; with R=329 this covers R=73 mod256. -/
theorem supports_of_forest {Supports : Nat -> Prop}
    {Leaf : Nat -> Nat -> Prop}
    (hpartition : ∀ z, ∃ r, Leaf r z)
    (hleaf : ∀ r z, Leaf r z -> Supports (B z)) :
    ∀ z, Supports (B z) := by
  intro z
  obtain ⟨r, hr⟩ := hpartition z
  exact hleaf r z hr

theorem paid_of_supports {Supports Paid : Nat -> Prop}
    (hpay : ∀ z, Supports (B z) -> Paid (B z))
    (hsup : ∀ z, Supports (B z)) :
    ∀ z, Paid (B z) :=
  fun z => hpay z (hsup z)

end R73ForestChecker

#print axioms R73ForestChecker.iter_frun
#print axioms R73ForestChecker.frun_slope
#print axioms R73ForestChecker.supports_of_forest
