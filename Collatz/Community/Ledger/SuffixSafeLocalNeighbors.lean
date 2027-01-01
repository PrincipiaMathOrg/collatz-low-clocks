import Collatz.Community.Ledger.SuffixSafeWallet

/-! Finite candidates at one vertex of the literal global-cap walk. The Boolean
filter may conservatively retain a sparse gate. Completeness is required only
for true gates below the price cap. -/
namespace CollatzConjecture.SuffixSafeWallet.LocalNeighbors

def candidates (possible : Nat → Bool) (limit x : Nat) : List Nat :=
  [shortcutStep x, 2*x, (2*x-1)/3] ++
  (if x < limit ∧ possible x = true then [9*x-1] else []) ++
  (let b := (x+1)/9
   if b < limit ∧ possible b = true ∧ 9*b = x+1 then [b] else [])

private theorem ordinary_back (n : Nat) :
    n = 2*shortcutStep n ∨ n = (2*shortcutStep n-1)/3 := by
  by_cases h : Even n
  · left
    rw [shortcutStep, ite_eq_left h]
    obtain ⟨k, hk⟩ := h
    omega
  · right
    rw [shortcutStep, ite_eq_right h]
    rw [Nat.even_iff] at h
    omega

/-- An explicit five-candidate list contains the end of every affordable
dart. This can be applied to each frontier vertex of each finite layer. -/
theorem complete (possible : Nat → Bool) (limit : Nat)
    (covers : ∀ B, 0 < B → TriplingMersenneSupport.S B → B < limit → possible B = true)
    (d : Dart x y) (cheap : d.col.price < limit) : y ∈ candidates possible limit x := by
  cases d with
  | forward c =>
    cases c with
    | ordinary n hp =>
      change shortcutStep n ∈ candidates possible limit n
      simp [candidates]
    | gate B hp hs =>
      change B < limit at cheap
      change 9 * B - 1 ∈ candidates possible limit B
      simp [candidates, cheap, covers B hp hs cheap]
  | backward c =>
    cases c with
    | ordinary n hp =>
      change n ∈ candidates possible limit (shortcutStep n)
      rcases ordinary_back n with h | h <;> simp [candidates, h.symm]
    | gate B hp hs =>
      change B < limit at cheap
      change B ∈ candidates possible limit (9 * B - 1)
      have plus : 9 * B = 9 * B - 1 + 1 := by omega
      simp [candidates, cheap, covers B hp hs cheap, plus.symm]
#print axioms complete
end CollatzConjecture.SuffixSafeWallet.LocalNeighbors
