import Collatz.Community.Ledger.PairedWalkDensity

/-! Six whole-class Merged payments for owners C-G (notes n-43c0fecfba,
n-2d3dd0019b), and sparsity of the possibly-unpaid set on each row.
The base iterates and odd counts are kernel-checked; the dyadic slope
lemma `shortcutIterate_add_pow` lifts them to every member of each class.
No selector premise is used. -/
namespace CollatzConjecture.CGWholeClassMergers
open PairedWalk (Sparse sparse_parent)

def hC (t : ℕ) : ℕ := 4827445507759952302103 + 6723838214867131564032 * t

def hD (t : ℕ) : ℕ := 741219955146796767611071 + 919064635994651045658624 * t

def hE (t : ℕ) : ℕ := 3277368225459091357863 + 3361919107433565782016 * t

def hF (t : ℕ) : ℕ := 1036088820503380836519 + 3361919107433565782016 * t

def hG (t : ℕ) : ℕ := 8152327880527185518461033663 + 10719969914241609796562190336 * t


theorem merge_of {A u J o₁ o₂ P Q : ℕ} (hA : 0 < A)
    (base₁ : shortcutStep^[J] A = P)
    (oc₁ : shortcutOddCount J A = o₁) (slope₁ : 3 ^ o₁ * u = Q)
    (base₂ : shortcutStep^[J] (9 * A - 1) = P)
    (oc₂ : shortcutOddCount J (9 * A - 1) = o₂)
    (slope₂ : 3 ^ o₂ * (9 * u) = Q) (z : ℕ) :
    shortcutStep^[J] (A + 2 ^ J * (u * z)) = P + Q * z ∧
    shortcutStep^[J] (9 * (A + 2 ^ J * (u * z)) - 1) = P + Q * z := by
  constructor
  · rw [shortcutIterate_add_pow, base₁, shortcutSlope_eq_three_pow, oc₁,
      ← mul_assoc, slope₁]
  · have e : 9 * (A + 2 ^ J * (u * z)) - 1 =
        (9 * A - 1) + 2 ^ J * ((9 * u) * z) := by
      have h1 : 2 ^ J * ((9 * u) * z) = 9 * (2 ^ J * (u * z)) := by ring
      omega
    rw [e, shortcutIterate_add_pow, base₂, shortcutSlope_eq_three_pow, oc₂,
      ← mul_assoc, slope₂]


set_option maxRecDepth 100000 in
theorem merge_C (z : ℕ) :
    shortcutStep^[77] (Row314CommonRank.parent (hC (195 + 512 * z))) =
      4647409139686126997 + 12157665459056928801 * z ∧
    shortcutStep^[77] (9 * Row314CommonRank.parent (hC (195 + 512 * z)) - 1) =
      4647409139686126997 + 12157665459056928801 * z := by
  have e : Row314CommonRank.parent (hC (195 + 512 * z)) =
      379001058453172974899042866 + 2 ^ 77 * (6561 * z) := by
    unfold hC Row314CommonRank.parent
    ring
  rw [e]
  exact merge_of (o₁ := 32) (o₂ := 30) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) z

theorem paid_C (W : ℕ → ℕ) (z : ℕ) :
    Row314CommonRank.Paid W (hC (195 + 512 * z)) :=
  Or.inl ⟨77, by rw [(merge_C z).1, (merge_C z).2]⟩


set_option maxRecDepth 100000 in
theorem merge_D (z : ℕ) :
    shortcutStep^[93] (Row314CommonRank.parent (hD (291966710 + 536870912 * z))) =
      69160798837760595206885647958 + 127173474825648610542883299603 * z ∧
    shortcutStep^[93] (9 * Row314CommonRank.parent (hD (291966710 + 536870912 * z)) - 1) =
      69160798837760595206885647958 + 127173474825648610542883299603 * z := by
  have e : Row314CommonRank.parent (hD (291966710 + 536870912 * z)) =
      77280848291498629981191840005216050 + 2 ^ 93 * (14348907 * z) := by
    unfold hD Row314CommonRank.parent
    ring
  rw [e]
  exact merge_of (o₁ := 46) (o₂ := 44) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) z

theorem paid_D (W : ℕ → ℕ) (z : ℕ) :
    Row314CommonRank.Paid W (hD (291966710 + 536870912 * z)) :=
  Or.inl ⟨93, by rw [(merge_D z).1, (merge_D z).2]⟩


set_option maxRecDepth 100000 in
theorem merge_E (z : ℕ) :
    shortcutStep^[90] (Row314CommonRank.parent (hE (2292411 + 8388608 * z))) =
      588554600610428893394612 + 2153693963075557766310747 * z ∧
    shortcutStep^[90] (9 * Row314CommonRank.parent (hE (2292411 + 8388608 * z)) - 1) =
      588554600610428893394612 + 2153693963075557766310747 * z := by
  have e : Row314CommonRank.parent (hE (2292411 + 8388608 * z)) =
      2219588242663424666978430270514 + 2 ^ 90 * (6561 * z) := by
    unfold hE Row314CommonRank.parent
    ring
  rw [e]
  exact merge_of (o₁ := 43) (o₂ := 41) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) z

theorem paid_E (W : ℕ → ℕ) (z : ℕ) :
    Row314CommonRank.Paid W (hE (2292411 + 8388608 * z)) :=
  Or.inl ⟨90, by rw [(merge_E z).1, (merge_E z).2]⟩


set_option maxRecDepth 100000 in
theorem merge_F (z : ℕ) :
    shortcutStep^[90] (Row314CommonRank.parent (hF (7884817 + 8388608 * z))) =
      2024350575994134070935110 + 2153693963075557766310747 * z ∧
    shortcutStep^[90] (9 * Row314CommonRank.parent (hF (7884817 + 8388608 * z)) - 1) =
      2024350575994134070935110 + 2153693963075557766310747 * z := by
  have e : Row314CommonRank.parent (hF (7884817 + 8388608 * z)) =
      7634337974497677989387199626290 + 2 ^ 90 * (6561 * z) := by
    unfold hF Row314CommonRank.parent
    ring
  rw [e]
  exact merge_of (o₁ := 43) (o₂ := 41) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) z

theorem paid_F (W : ℕ → ℕ) (z : ℕ) :
    Row314CommonRank.Paid W (hF (7884817 + 8388608 * z)) :=
  Or.inl ⟨90, by rw [(merge_F z).1, (merge_F z).2]⟩


set_option maxRecDepth 100000 in
theorem merge_G1 (z : ℕ) :
    shortcutStep^[83] (Row314CommonRank.parent (hG (10089 + 32768 * z))) =
      352427646000728822304477026837 + 1144561273430837494885949696427 * z ∧
    shortcutStep^[83] (9 * Row314CommonRank.parent (hG (10089 + 32768 * z)) - 1) =
      352427646000728822304477026837 + 1144561273430837494885949696427 * z := by
  have e : Row314CommonRank.parent (hG (10089 + 32768 * z)) =
      31150635492287268985833907008067378 + 2 ^ 83 * (10460353203 * z) := by
    unfold hG Row314CommonRank.parent
    ring
  rw [e]
  exact merge_of (o₁ := 42) (o₂ := 40) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) z

theorem paid_G1 (W : ℕ → ℕ) (z : ℕ) :
    Row314CommonRank.Paid W (hG (10089 + 32768 * z)) :=
  Or.inl ⟨83, by rw [(merge_G1 z).1, (merge_G1 z).2]⟩


set_option maxRecDepth 100000 in
theorem merge_G2 (z : ℕ) :
    shortcutStep^[83] (Row314CommonRank.parent (hG (17833 + 32768 * z))) =
      622919665698250964650570607438 + 1144561273430837494885949696427 * z ∧
    shortcutStep^[83] (9 * Row314CommonRank.parent (hG (17833 + 32768 * z)) - 1) =
      622919665698250964650570607438 + 1144561273430837494885949696427 * z := by
  have e : Row314CommonRank.parent (hG (17833 + 32768 * z)) =
      55059084232862732550032256373118770 + 2 ^ 83 * (10460353203 * z) := by
    unfold hG Row314CommonRank.parent
    ring
  rw [e]
  exact merge_of (o₁ := 42) (o₂ := 40) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) z

theorem paid_G2 (W : ℕ → ℕ) (z : ℕ) :
    Row314CommonRank.Paid W (hG (17833 + 32768 * z)) :=
  Or.inl ⟨83, by rw [(merge_G2 z).1, (merge_G2 z).2]⟩


theorem sparse_row {p q : ℕ} (hq : 0 < q) :
    Sparse (fun t => ∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (p + q * t)) := by
  apply sparse_parent (82 + 288 * p) (288 * q) (by omega)
    (Nat.mul_pos (by decide) hq)
  rintro t ⟨W, no⟩ j eq
  apply no
  refine Or.inl ⟨j, ?_⟩
  have e : Row314CommonRank.parent (p + q * t) = 82 + 288 * p + 288 * q * t := by
    unfold Row314CommonRank.parent
    ring
  rw [e]
  exact eq


theorem sparse_C :
    Sparse (fun t => ∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (hC t)) :=
  sparse_row (by decide)


theorem sparse_D :
    Sparse (fun t => ∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (hD t)) :=
  sparse_row (by decide)


theorem sparse_E :
    Sparse (fun t => ∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (hE t)) :=
  sparse_row (by decide)


theorem sparse_F :
    Sparse (fun t => ∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (hF t)) :=
  sparse_row (by decide)


theorem sparse_G :
    Sparse (fun t => ∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (hG t)) :=
  sparse_row (by decide)


set_option maxHeartbeats 1600000 in
theorem sparse_union :
    Sparse (fun t => (∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (hC t)) ∨
      (∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (hD t)) ∨
      (∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (hE t)) ∨
      (∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (hF t)) ∨
      (∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (hG t))) :=
  (sparse_C.union (sparse_D.union (sparse_E.union (sparse_F.union sparse_G))))


set_option maxHeartbeats 1600000 in
theorem sparse_union_w :
    Sparse (fun w => (∃ t, (∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (hC t)) ∧ w = 30905814 + 43046721 * t) ∨ (∃ t, (∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (hD t)) ∧ w = 937356697 + 1162261467 * t) ∨ (∃ t, (∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (hE t)) ∧ w = 6395 + 6561 * t) ∨ (∃ t, (∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (hF t)) ∧ w = 2021 + 6561 * t) ∨ (∃ t, (∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W (hG t)) ∧ w = 7954894438 + 10460353203 * t)) :=
  ((sparse_C.image _ _).union ((sparse_D.image _ _).union
    ((sparse_E.image _ _).union ((sparse_F.image _ _).union (sparse_G.image _ _)))))

#print axioms merge_C
#print axioms paid_G2
#print axioms sparse_union
#print axioms sparse_union_w
end CollatzConjecture.CGWholeClassMergers
