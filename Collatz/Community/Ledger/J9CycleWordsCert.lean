import Collatz.Community.Ledger.J9CycleWordsCertData3

/-!
# `J = 9` cycle words by certificate

The `J = 9` classification (`j9_classification_cert`) from the reflective checker
`Collatz.Community.Ledger.CycleWordCert`: a skeleton of case splits and its holes, each hole a
certificate closed by one `decide +kernel` (`cert9okk`), combined by `classify_split`.  The model
`CycleModel 9` has the same fields as `J9Model` of `J9CycleWords`.  The data is generated
from the z3 case tree by `gencert.py` / `split.py`.
-/

namespace J9CycleWordsCert
open CycleWordCert

/-- The encoded hole certificates. -/
def cert9Holes : List (List ℕ) := [cert9H0, cert9H1, cert9H2, cert9H3, cert9H4, cert9H5, cert9H6, cert9H7, cert9H8, cert9H9, cert9H10, cert9H11, cert9H12, cert9H13, cert9H14, cert9H15, cert9H16, cert9H17, cert9H18, cert9H19, cert9H20, cert9H21, cert9H22, cert9H23, cert9H24, cert9H25, cert9H26, cert9H27, cert9H28, cert9H29, cert9H30, cert9H31, cert9H32, cert9H33, cert9H34, cert9H35, cert9H36, cert9H37, cert9H38, cert9H39, cert9H40, cert9H41, cert9H42, cert9H43, cert9H44, cert9H45, cert9H46, cert9H47, cert9H48, cert9H49, cert9H50, cert9H51, cert9H52, cert9H53, cert9H54, cert9H55, cert9H56, cert9H57, cert9H58, cert9H59, cert9H60, cert9H61, cert9H62, cert9H63]

/-- The hypotheses on `K, q`: `2q < K < 3q` and `2K - 1 ≤ 5q`. -/
def hyps9 : List (List (List Lin)) := [[[[(0,-1),(1,1),(2,-2)]]], [[[(0,-1),(1,-1),(2,3)]]], [[[(0,1),(1,-2),(2,5)]]]]
/-- The nine cycle words. -/
def W9 : List (List ℤ) := [[-2, 1, -1, 1, -2, 2, -1, -1, 2], [-2, 1, -1, 1, -1, 1, -1, -1, 2], [-2, 2, -1, -1, 1, -1, 1, -1, 1], [-2, 1, -1, 1, -1, 1, -2, 1, 1], [-1, 1, -1, 1, -1, 1, -1, 1, -1], [-1, -1, 1, -1, 1, -1, -1, 1, 1], [-1, -1, -1, 1, 1, -1, -1, 1, 1], [-1, -1, 1, -1, -1, 1, 1, -1, 1], [-1, -1, 1, -1, -1, 1, -1, 1, 1]]
/-- Hole certificates. -/
def cert9C (k : ℕ) : List ℕ := decode (cert9Holes.getD k [])
/-- The statement of hole `k`. -/
abbrev cert9P := HoleOK 9 hyps9 W9 (2 ^ 128) 100000 (decode cert9Skel) cert9C

theorem cert9Top : ((top (facts 9 hyps9) 100000 (baseCtx 9) (decode cert9Skel)).map fun r => r.1.length) = some 64 := by
  decide +kernel

theorem cert9ok0 : cert9P 0 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok1 : cert9P 1 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok2 : cert9P 2 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok3 : cert9P 3 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok4 : cert9P 4 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok5 : cert9P 5 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok6 : cert9P 6 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok7 : cert9P 7 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok8 : cert9P 8 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok9 : cert9P 9 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok10 : cert9P 10 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok11 : cert9P 11 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok12 : cert9P 12 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok13 : cert9P 13 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok14 : cert9P 14 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok15 : cert9P 15 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok16 : cert9P 16 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok17 : cert9P 17 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok18 : cert9P 18 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok19 : cert9P 19 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok20 : cert9P 20 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok21 : cert9P 21 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok22 : cert9P 22 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok23 : cert9P 23 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok24 : cert9P 24 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok25 : cert9P 25 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok26 : cert9P 26 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok27 : cert9P 27 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok28 : cert9P 28 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok29 : cert9P 29 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok30 : cert9P 30 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok31 : cert9P 31 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok32 : cert9P 32 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok33 : cert9P 33 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok34 : cert9P 34 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok35 : cert9P 35 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok36 : cert9P 36 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok37 : cert9P 37 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok38 : cert9P 38 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok39 : cert9P 39 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok40 : cert9P 40 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok41 : cert9P 41 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok42 : cert9P 42 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok43 : cert9P 43 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok44 : cert9P 44 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok45 : cert9P 45 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok46 : cert9P 46 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok47 : cert9P 47 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok48 : cert9P 48 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok49 : cert9P 49 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok50 : cert9P 50 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok51 : cert9P 51 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok52 : cert9P 52 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok53 : cert9P 53 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok54 : cert9P 54 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok55 : cert9P 55 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok56 : cert9P 56 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok57 : cert9P 57 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok58 : cert9P 58 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok59 : cert9P 59 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok60 : cert9P 60 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok61 : cert9P 61 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok62 : cert9P 62 := by unfold cert9P HoleOK; decide +kernel
theorem cert9ok63 : cert9P 63 := by unfold cert9P HoleOK; decide +kernel

/-- All holes check. -/
theorem cert9All : Upto cert9P 64 := by
  have h0 : Upto cert9P 0 := trivial
  have h1 : Upto cert9P 1 := ⟨h0, cert9ok0⟩
  have h2 : Upto cert9P 2 := ⟨h1, cert9ok1⟩
  have h3 : Upto cert9P 3 := ⟨h2, cert9ok2⟩
  have h4 : Upto cert9P 4 := ⟨h3, cert9ok3⟩
  have h5 : Upto cert9P 5 := ⟨h4, cert9ok4⟩
  have h6 : Upto cert9P 6 := ⟨h5, cert9ok5⟩
  have h7 : Upto cert9P 7 := ⟨h6, cert9ok6⟩
  have h8 : Upto cert9P 8 := ⟨h7, cert9ok7⟩
  have h9 : Upto cert9P 9 := ⟨h8, cert9ok8⟩
  have h10 : Upto cert9P 10 := ⟨h9, cert9ok9⟩
  have h11 : Upto cert9P 11 := ⟨h10, cert9ok10⟩
  have h12 : Upto cert9P 12 := ⟨h11, cert9ok11⟩
  have h13 : Upto cert9P 13 := ⟨h12, cert9ok12⟩
  have h14 : Upto cert9P 14 := ⟨h13, cert9ok13⟩
  have h15 : Upto cert9P 15 := ⟨h14, cert9ok14⟩
  have h16 : Upto cert9P 16 := ⟨h15, cert9ok15⟩
  have h17 : Upto cert9P 17 := ⟨h16, cert9ok16⟩
  have h18 : Upto cert9P 18 := ⟨h17, cert9ok17⟩
  have h19 : Upto cert9P 19 := ⟨h18, cert9ok18⟩
  have h20 : Upto cert9P 20 := ⟨h19, cert9ok19⟩
  have h21 : Upto cert9P 21 := ⟨h20, cert9ok20⟩
  have h22 : Upto cert9P 22 := ⟨h21, cert9ok21⟩
  have h23 : Upto cert9P 23 := ⟨h22, cert9ok22⟩
  have h24 : Upto cert9P 24 := ⟨h23, cert9ok23⟩
  have h25 : Upto cert9P 25 := ⟨h24, cert9ok24⟩
  have h26 : Upto cert9P 26 := ⟨h25, cert9ok25⟩
  have h27 : Upto cert9P 27 := ⟨h26, cert9ok26⟩
  have h28 : Upto cert9P 28 := ⟨h27, cert9ok27⟩
  have h29 : Upto cert9P 29 := ⟨h28, cert9ok28⟩
  have h30 : Upto cert9P 30 := ⟨h29, cert9ok29⟩
  have h31 : Upto cert9P 31 := ⟨h30, cert9ok30⟩
  have h32 : Upto cert9P 32 := ⟨h31, cert9ok31⟩
  have h33 : Upto cert9P 33 := ⟨h32, cert9ok32⟩
  have h34 : Upto cert9P 34 := ⟨h33, cert9ok33⟩
  have h35 : Upto cert9P 35 := ⟨h34, cert9ok34⟩
  have h36 : Upto cert9P 36 := ⟨h35, cert9ok35⟩
  have h37 : Upto cert9P 37 := ⟨h36, cert9ok36⟩
  have h38 : Upto cert9P 38 := ⟨h37, cert9ok37⟩
  have h39 : Upto cert9P 39 := ⟨h38, cert9ok38⟩
  have h40 : Upto cert9P 40 := ⟨h39, cert9ok39⟩
  have h41 : Upto cert9P 41 := ⟨h40, cert9ok40⟩
  have h42 : Upto cert9P 42 := ⟨h41, cert9ok41⟩
  have h43 : Upto cert9P 43 := ⟨h42, cert9ok42⟩
  have h44 : Upto cert9P 44 := ⟨h43, cert9ok43⟩
  have h45 : Upto cert9P 45 := ⟨h44, cert9ok44⟩
  have h46 : Upto cert9P 46 := ⟨h45, cert9ok45⟩
  have h47 : Upto cert9P 47 := ⟨h46, cert9ok46⟩
  have h48 : Upto cert9P 48 := ⟨h47, cert9ok47⟩
  have h49 : Upto cert9P 49 := ⟨h48, cert9ok48⟩
  have h50 : Upto cert9P 50 := ⟨h49, cert9ok49⟩
  have h51 : Upto cert9P 51 := ⟨h50, cert9ok50⟩
  have h52 : Upto cert9P 52 := ⟨h51, cert9ok51⟩
  have h53 : Upto cert9P 53 := ⟨h52, cert9ok52⟩
  have h54 : Upto cert9P 54 := ⟨h53, cert9ok53⟩
  have h55 : Upto cert9P 55 := ⟨h54, cert9ok54⟩
  have h56 : Upto cert9P 56 := ⟨h55, cert9ok55⟩
  have h57 : Upto cert9P 57 := ⟨h56, cert9ok56⟩
  have h58 : Upto cert9P 58 := ⟨h57, cert9ok57⟩
  have h59 : Upto cert9P 59 := ⟨h58, cert9ok58⟩
  have h60 : Upto cert9P 60 := ⟨h59, cert9ok59⟩
  have h61 : Upto cert9P 61 := ⟨h60, cert9ok60⟩
  have h62 : Upto cert9P 62 := ⟨h61, cert9ok61⟩
  have h63 : Upto cert9P 63 := ⟨h62, cert9ok62⟩
  have h64 : Upto cert9P 64 := ⟨h63, cert9ok63⟩
  exact h64

/-- The hypotheses in the checker's form. -/
theorem hyps9_ok {K q : ℤ} (hq1 : 2 * q < K) (hq2 : K < 3 * q) (hA : 2 * K - 1 ≤ 5 * q) :
    ∀ (s v : ℕ → ℤ) (H : ℤ → ℤ), ∀ d ∈ hyps9, DH (val K q s v H) d := by
  intro s v H d hd
  simp only [hyps9, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;>
    simp [DH, AllH, val_zero, val_one, val_two] <;> omega

/-- **The `J = 9` cycle words**, from the certificate: under `2q < K < 3q` and `2K - 1 ≤ 5q`, the label word of the
level-function model is a rotation of one of the nine words of `W9`. -/
theorem j9_classification_cert (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ)
    (hq1 : 2 * q < K) (hq2 : K < 3 * q) (hA : 2 * K - 1 ≤ 5 * q) (h : CycleModel 9 K q s v H) :
    ∃ w ∈ W9, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  have := classify_split 9 (by norm_num) hyps9 W9 _ _ _ _ _ cert9Top cert9All h
    (hyps9_ok hq1 hq2 hA)
  exact this

end J9CycleWordsCert
