import Collatz.Community.Ledger.ThreeLowPairRank

/-!
Explicit transport family of n-6c993aefb2 (part lean-82fd0009b164), on the canonical
`shortcutStep` and `ThreeLowPairRank.Q`.

For every `u`, with `B1 u = 22957714 + 42467328*u` and `B2 u = 103309714 + 191102976*u`
(`B_i = 82 + 288*h_i`, `h1 = 79714 + 147456*u`, `h2 = 358714 + 663552*u`):
* `shortcutStep^[14] (B2 u) = shortcutStep^[15] (B1 u)`,
* `shortcutStep^[18] (9*B2 u - 1) = shortcutStep^[19] (9*B1 u - 1)`,
* hence `Q P (B1 u) ↔ Q P (B2 u)` for every `shortcutStep`-invariant `P`.
-/

namespace CollatzConjecture.TransportFamilyContacts

def B1 (u : ℕ) : ℕ := 22957714 + 42467328*u
def B2 (u : ℕ) : ℕ := 103309714 + 191102976*u

theorem B1_height (u : ℕ) : B1 u = 82 + 288*(79714 + 147456*u) := by unfold B1; ring
theorem B2_height (u : ℕ) : B2 u = 82 + 288*(358714 + 663552*u) := by unfold B2; ring
theorem two_B2 (u : ℕ) : 2 * B2 u = 9 * B1 u + 2 := by unfold B1 B2; ring

private theorem step_even (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  show (if Even n then n / 2 else (3*n+1)/2) = n / 2
  rw [if_pos (Nat.even_iff.mpr h)]

private theorem step_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3*n+1) / 2 := by
  show (if Even n then n / 2 else (3*n+1)/2) = (3*n+1) / 2
  rw [if_neg (by rw [Nat.not_even_iff]; exact h)]

/-- One shortcut step on an affine family with even slope. -/
theorem lin (a D u : ℕ) (hD : D % 2 = 0) :
    shortcutStep (a + D*u) =
      if a % 2 = 0 then a/2 + D/2*u else (3*a+1)/2 + 3*(D/2)*u := by
  obtain ⟨k, rfl⟩ : ∃ k, D = 2*k := ⟨D/2, by omega⟩
  have hk : 2*k/2 = k := by omega
  rw [hk]
  generalize hm : k*u = m
  have e : 2*k*u = 2*m := by rw [← hm, mul_assoc]
  have e3 : 3*k*u = 3*m := by rw [← hm, mul_assoc]
  rw [e, e3]
  split_ifs with ha
  · rw [step_even _ (by omega)]; omega
  · rw [step_odd _ (by omega)]; omega

theorem it_step (n a D u a' D' : ℕ) (h : shortcutStep (a + D*u) = a' + D'*u) :
    shortcutStep^[n+1] (a + D*u) = shortcutStep^[n] (a' + D'*u) := by
  rw [Function.iterate_succ_apply, h]

theorem lower_B1 (u : ℕ) :
    shortcutStep^[15] (22957714 + 42467328*u) = 1532243 + 2834352*u := by
  refine (it_step 14 22957714 42467328 u 11478857 21233664 ?_).trans ?_
  · rw [lin 22957714 42467328 u (by norm_num)]; norm_num
  refine (it_step 13 11478857 21233664 u 17218286 31850496 ?_).trans ?_
  · rw [lin 11478857 21233664 u (by norm_num)]; norm_num
  refine (it_step 12 17218286 31850496 u 8609143 15925248 ?_).trans ?_
  · rw [lin 17218286 31850496 u (by norm_num)]; norm_num
  refine (it_step 11 8609143 15925248 u 12913715 23887872 ?_).trans ?_
  · rw [lin 8609143 15925248 u (by norm_num)]; norm_num
  refine (it_step 10 12913715 23887872 u 19370573 35831808 ?_).trans ?_
  · rw [lin 12913715 23887872 u (by norm_num)]; norm_num
  refine (it_step 9 19370573 35831808 u 29055860 53747712 ?_).trans ?_
  · rw [lin 19370573 35831808 u (by norm_num)]; norm_num
  refine (it_step 8 29055860 53747712 u 14527930 26873856 ?_).trans ?_
  · rw [lin 29055860 53747712 u (by norm_num)]; norm_num
  refine (it_step 7 14527930 26873856 u 7263965 13436928 ?_).trans ?_
  · rw [lin 14527930 26873856 u (by norm_num)]; norm_num
  refine (it_step 6 7263965 13436928 u 10895948 20155392 ?_).trans ?_
  · rw [lin 7263965 13436928 u (by norm_num)]; norm_num
  refine (it_step 5 10895948 20155392 u 5447974 10077696 ?_).trans ?_
  · rw [lin 10895948 20155392 u (by norm_num)]; norm_num
  refine (it_step 4 5447974 10077696 u 2723987 5038848 ?_).trans ?_
  · rw [lin 5447974 10077696 u (by norm_num)]; norm_num
  refine (it_step 3 2723987 5038848 u 4085981 7558272 ?_).trans ?_
  · rw [lin 2723987 5038848 u (by norm_num)]; norm_num
  refine (it_step 2 4085981 7558272 u 6128972 11337408 ?_).trans ?_
  · rw [lin 4085981 7558272 u (by norm_num)]; norm_num
  refine (it_step 1 6128972 11337408 u 3064486 5668704 ?_).trans ?_
  · rw [lin 6128972 11337408 u (by norm_num)]; norm_num
  refine (it_step 0 3064486 5668704 u 1532243 2834352 ?_).trans ?_
  · rw [lin 3064486 5668704 u (by norm_num)]; norm_num
  rfl

theorem lower_B2 (u : ℕ) :
    shortcutStep^[14] (103309714 + 191102976*u) = 1532243 + 2834352*u := by
  refine (it_step 13 103309714 191102976 u 51654857 95551488 ?_).trans ?_
  · rw [lin 103309714 191102976 u (by norm_num)]; norm_num
  refine (it_step 12 51654857 95551488 u 77482286 143327232 ?_).trans ?_
  · rw [lin 51654857 95551488 u (by norm_num)]; norm_num
  refine (it_step 11 77482286 143327232 u 38741143 71663616 ?_).trans ?_
  · rw [lin 77482286 143327232 u (by norm_num)]; norm_num
  refine (it_step 10 38741143 71663616 u 58111715 107495424 ?_).trans ?_
  · rw [lin 38741143 71663616 u (by norm_num)]; norm_num
  refine (it_step 9 58111715 107495424 u 87167573 161243136 ?_).trans ?_
  · rw [lin 58111715 107495424 u (by norm_num)]; norm_num
  refine (it_step 8 87167573 161243136 u 130751360 241864704 ?_).trans ?_
  · rw [lin 87167573 161243136 u (by norm_num)]; norm_num
  refine (it_step 7 130751360 241864704 u 65375680 120932352 ?_).trans ?_
  · rw [lin 130751360 241864704 u (by norm_num)]; norm_num
  refine (it_step 6 65375680 120932352 u 32687840 60466176 ?_).trans ?_
  · rw [lin 65375680 120932352 u (by norm_num)]; norm_num
  refine (it_step 5 32687840 60466176 u 16343920 30233088 ?_).trans ?_
  · rw [lin 32687840 60466176 u (by norm_num)]; norm_num
  refine (it_step 4 16343920 30233088 u 8171960 15116544 ?_).trans ?_
  · rw [lin 16343920 30233088 u (by norm_num)]; norm_num
  refine (it_step 3 8171960 15116544 u 4085980 7558272 ?_).trans ?_
  · rw [lin 8171960 15116544 u (by norm_num)]; norm_num
  refine (it_step 2 4085980 7558272 u 2042990 3779136 ?_).trans ?_
  · rw [lin 4085980 7558272 u (by norm_num)]; norm_num
  refine (it_step 1 2042990 3779136 u 1021495 1889568 ?_).trans ?_
  · rw [lin 2042990 3779136 u (by norm_num)]; norm_num
  refine (it_step 0 1021495 1889568 u 1532243 2834352 ?_).trans ?_
  · rw [lin 1021495 1889568 u (by norm_num)]; norm_num
  rfl

theorem upper_B1 (u : ℕ) :
    shortcutStep^[19] (206619425 + 382205952*u) = 23270933 + 43046721*u := by
  refine (it_step 18 206619425 382205952 u 309929138 573308928 ?_).trans ?_
  · rw [lin 206619425 382205952 u (by norm_num)]; norm_num
  refine (it_step 17 309929138 573308928 u 154964569 286654464 ?_).trans ?_
  · rw [lin 309929138 573308928 u (by norm_num)]; norm_num
  refine (it_step 16 154964569 286654464 u 232446854 429981696 ?_).trans ?_
  · rw [lin 154964569 286654464 u (by norm_num)]; norm_num
  refine (it_step 15 232446854 429981696 u 116223427 214990848 ?_).trans ?_
  · rw [lin 232446854 429981696 u (by norm_num)]; norm_num
  refine (it_step 14 116223427 214990848 u 174335141 322486272 ?_).trans ?_
  · rw [lin 116223427 214990848 u (by norm_num)]; norm_num
  refine (it_step 13 174335141 322486272 u 261502712 483729408 ?_).trans ?_
  · rw [lin 174335141 322486272 u (by norm_num)]; norm_num
  refine (it_step 12 261502712 483729408 u 130751356 241864704 ?_).trans ?_
  · rw [lin 261502712 483729408 u (by norm_num)]; norm_num
  refine (it_step 11 130751356 241864704 u 65375678 120932352 ?_).trans ?_
  · rw [lin 130751356 241864704 u (by norm_num)]; norm_num
  refine (it_step 10 65375678 120932352 u 32687839 60466176 ?_).trans ?_
  · rw [lin 65375678 120932352 u (by norm_num)]; norm_num
  refine (it_step 9 32687839 60466176 u 49031759 90699264 ?_).trans ?_
  · rw [lin 32687839 60466176 u (by norm_num)]; norm_num
  refine (it_step 8 49031759 90699264 u 73547639 136048896 ?_).trans ?_
  · rw [lin 49031759 90699264 u (by norm_num)]; norm_num
  refine (it_step 7 73547639 136048896 u 110321459 204073344 ?_).trans ?_
  · rw [lin 73547639 136048896 u (by norm_num)]; norm_num
  refine (it_step 6 110321459 204073344 u 165482189 306110016 ?_).trans ?_
  · rw [lin 110321459 204073344 u (by norm_num)]; norm_num
  refine (it_step 5 165482189 306110016 u 248223284 459165024 ?_).trans ?_
  · rw [lin 165482189 306110016 u (by norm_num)]; norm_num
  refine (it_step 4 248223284 459165024 u 124111642 229582512 ?_).trans ?_
  · rw [lin 248223284 459165024 u (by norm_num)]; norm_num
  refine (it_step 3 124111642 229582512 u 62055821 114791256 ?_).trans ?_
  · rw [lin 124111642 229582512 u (by norm_num)]; norm_num
  refine (it_step 2 62055821 114791256 u 93083732 172186884 ?_).trans ?_
  · rw [lin 62055821 114791256 u (by norm_num)]; norm_num
  refine (it_step 1 93083732 172186884 u 46541866 86093442 ?_).trans ?_
  · rw [lin 93083732 172186884 u (by norm_num)]; norm_num
  refine (it_step 0 46541866 86093442 u 23270933 43046721 ?_).trans ?_
  · rw [lin 46541866 86093442 u (by norm_num)]; norm_num
  rfl

theorem upper_B2 (u : ℕ) :
    shortcutStep^[18] (929787425 + 1719926784*u) = 23270933 + 43046721*u := by
  refine (it_step 17 929787425 1719926784 u 1394681138 2579890176 ?_).trans ?_
  · rw [lin 929787425 1719926784 u (by norm_num)]; norm_num
  refine (it_step 16 1394681138 2579890176 u 697340569 1289945088 ?_).trans ?_
  · rw [lin 1394681138 2579890176 u (by norm_num)]; norm_num
  refine (it_step 15 697340569 1289945088 u 1046010854 1934917632 ?_).trans ?_
  · rw [lin 697340569 1289945088 u (by norm_num)]; norm_num
  refine (it_step 14 1046010854 1934917632 u 523005427 967458816 ?_).trans ?_
  · rw [lin 1046010854 1934917632 u (by norm_num)]; norm_num
  refine (it_step 13 523005427 967458816 u 784508141 1451188224 ?_).trans ?_
  · rw [lin 523005427 967458816 u (by norm_num)]; norm_num
  refine (it_step 12 784508141 1451188224 u 1176762212 2176782336 ?_).trans ?_
  · rw [lin 784508141 1451188224 u (by norm_num)]; norm_num
  refine (it_step 11 1176762212 2176782336 u 588381106 1088391168 ?_).trans ?_
  · rw [lin 1176762212 2176782336 u (by norm_num)]; norm_num
  refine (it_step 10 588381106 1088391168 u 294190553 544195584 ?_).trans ?_
  · rw [lin 588381106 1088391168 u (by norm_num)]; norm_num
  refine (it_step 9 294190553 544195584 u 441285830 816293376 ?_).trans ?_
  · rw [lin 294190553 544195584 u (by norm_num)]; norm_num
  refine (it_step 8 441285830 816293376 u 220642915 408146688 ?_).trans ?_
  · rw [lin 441285830 816293376 u (by norm_num)]; norm_num
  refine (it_step 7 220642915 408146688 u 330964373 612220032 ?_).trans ?_
  · rw [lin 220642915 408146688 u (by norm_num)]; norm_num
  refine (it_step 6 330964373 612220032 u 496446560 918330048 ?_).trans ?_
  · rw [lin 330964373 612220032 u (by norm_num)]; norm_num
  refine (it_step 5 496446560 918330048 u 248223280 459165024 ?_).trans ?_
  · rw [lin 496446560 918330048 u (by norm_num)]; norm_num
  refine (it_step 4 248223280 459165024 u 124111640 229582512 ?_).trans ?_
  · rw [lin 248223280 459165024 u (by norm_num)]; norm_num
  refine (it_step 3 124111640 229582512 u 62055820 114791256 ?_).trans ?_
  · rw [lin 124111640 229582512 u (by norm_num)]; norm_num
  refine (it_step 2 62055820 114791256 u 31027910 57395628 ?_).trans ?_
  · rw [lin 62055820 114791256 u (by norm_num)]; norm_num
  refine (it_step 1 31027910 57395628 u 15513955 28697814 ?_).trans ?_
  · rw [lin 31027910 57395628 u (by norm_num)]; norm_num
  refine (it_step 0 15513955 28697814 u 23270933 43046721 ?_).trans ?_
  · rw [lin 15513955 28697814 u (by norm_num)]; norm_num
  rfl

theorem iterate_inv {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k x, P (shortcutStep^[k] x) ↔ P x
  | 0, _ => Iff.rfl
  | k+1, x => (iterate_inv inv k (shortcutStep x)).trans (inv x).symm

theorem contact_lower (u : ℕ) : shortcutStep^[14] (B2 u) = shortcutStep^[15] (B1 u) := by
  unfold B1 B2; rw [lower_B1, lower_B2]

theorem upper_eq1 (u : ℕ) : 9 * B1 u - 1 = 206619425 + 382205952*u := by unfold B1; omega
theorem upper_eq2 (u : ℕ) : 9 * B2 u - 1 = 929787425 + 1719926784*u := by unfold B2; omega

theorem contact_upper (u : ℕ) :
    shortcutStep^[18] (9 * B2 u - 1) = shortcutStep^[19] (9 * B1 u - 1) := by
  rw [upper_eq1, upper_eq2, upper_B1, upper_B2]

theorem q_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ) :
    ThreeLowPairRank.Q P (B1 u) ↔ ThreeLowPairRank.Q P (B2 u) := by
  have hl : P (B1 u) ↔ P (B2 u) := by
    rw [← iterate_inv inv 15 (B1 u), ← iterate_inv inv 14 (B2 u), contact_lower]
  have hu : P (9 * B1 u - 1) ↔ P (9 * B2 u - 1) := by
    rw [← iterate_inv inv 19 (9 * B1 u - 1), ← iterate_inv inv 18 (9 * B2 u - 1),
      contact_upper]
  show (P (B1 u) ↔ P (9 * B1 u - 1)) ↔ (P (B2 u) ↔ P (9 * B2 u - 1))
  rw [hl, hu]

end CollatzConjecture.TransportFamilyContacts
