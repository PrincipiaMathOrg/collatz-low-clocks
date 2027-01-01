import Collatz.Community.Ledger.CrestResidual4Member

/-! # How crest-ladder parents enter and leave `Residual4`

Two mechanisms decide whether a parent `B ≡ 10 (mod 144)` of the crest-ladder family lies in
`TriplingFullHorizonResidual.Residual4`.

* **Merged drop (exit).** If the arms `B` and `9B-1` agree at a step `i ≤ log2 B + 1` and the
  common value `x` is paid (`0 < x`, `196609 x ≤ B`), both forward checks of `improved` fire,
  so `test4` accepts and `B ∉ Residual4` (`not_r4_of_common_paid`). On a crest-ladder parent the
  arms agree at every step from the certified meeting clock on (`agree_after`), so any paid value
  of the lower arm after that clock removes `B` (`crest_not_r4_of_late_drop`). This is the
  mechanism that removes crest parents on request ray 4.
* **Live descendant (entry).** Every disjunct of `test4` has a lower-arm conjunct, so when the
  lower forward check is false only a paid backward route into `B` (bank word or ancestor search
  with fuel `log2 B + 1`) can make `test4` accept (`test4_needs_lower_route`). If the source `n`
  of a request ray is a descendant `T^b B = n` of the lower arm, does not fall below itself for
  `w` steps, `B < 196609 n` and `log2 B + 1 ≤ b + w`, the lower forward check is false
  (`floor_of_live_descendant`). Hence `B ∈ Residual4` or `B` has a paid backward route
  (`r4_or_route_of_live_descendant`; `r4_of_live_descendant` with both misses as hypotheses).
  This applies to rays such as ray 7, where `T^5 B = n`.

No meeting clock is needed for the second mechanism.

Connection to Collatz: `CrestResidual.collatz_iff_meet_on_r4_off_crest` restates the conjecture
(the content of noDivergentOrbit and noNontrivialCycle along the one-family route) as the
meeting of `9B-1` with every parent of `S ∩ Residual4` outside the crest family. These lemmas
say which crest parents that removal actually touches: those with a live lower-arm descendant
source and no paid backward route stay in `Residual4`, while a paid value after the meeting clock
takes a parent out. They prove no Step. -/

namespace CollatzConjecture.CrestResidual4Mechanism
open CollatzConjecture Function

/-- Agreement at one clock persists. -/
theorem agree_after {x y s i : ℕ} (meet : shortcutStep^[s] x = shortcutStep^[s] y) (hs : s ≤ i) :
    shortcutStep^[i] x = shortcutStep^[i] y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm s d, iterate_add_apply, iterate_add_apply, meet]

/-- **Merged drop.** A paid common value of the two arms inside the binary horizon makes
`test4` accept. -/
theorem test4_of_common_paid {k i : ℕ}
    (agree : shortcutStep^[i] (10+144*k) = shortcutStep^[i] (9*(10+144*k)-1))
    (hi : i ≤ (10+144*k).log2+1) (pos : 0 < shortcutStep^[i] (10+144*k))
    (pay : 196609*shortcutStep^[i] (10+144*k) ≤ 10+144*k) :
    TriplingFullHorizonResidual.test4 k = true := by
  have lo : ResistantTwoBlockNative.forwardCheck (10+144*k) (10+144*k) = true :=
    (ResistantTwoBlockNative.forwardCheck_true _ _).mpr ⟨i, hi, pos, pay⟩
  have up : ResistantTwoBlockNative.forwardCheck (10+144*k) (9*(10+144*k)-1) = true :=
    (ResistantTwoBlockNative.forwardCheck_true _ _).mpr ⟨i, hi, agree ▸ pos, agree ▸ pay⟩
  have imp : TriplingExactWordDecision.improved k = true := by
    unfold TriplingExactWordDecision.improved
    change ((ResistantTwoBlockNative.forwardCheck (10+144*k) (10+144*k) ||
      TriplingExactWordDecision.bank (10+144*k) (10+144*k)) &&
      (ResistantTwoBlockNative.forwardCheck (10+144*k) (9*(10+144*k)-1) ||
      TriplingExactWordDecision.bank (10+144*k) (6*(10+144*k)-1)))=true
    simp only [lo, up, Bool.true_or, Bool.and_self]
  have ext : TriplingShortAncestorResidual.extended k = true := by
    unfold TriplingShortAncestorResidual.extended
    change (TriplingExactWordDecision.improved k ||
      (ResistantTwoBlockNative.forwardCheck (10+144*k) (10+144*k) &&
        TriplingShortAncestorResidual.shortAncestor (10+144*k) (9*(10+144*k)-1)))=true
    simp only [imp, Bool.true_or]
  simp only [TriplingFullHorizonResidual.test4, TriplingSymmetricResidual.test, ext,
    Bool.true_or]

/-- The same, as exclusion from `Residual4`. -/
theorem not_r4_of_common_paid {B i : ℕ} (hB : B % 144 = 10)
    (agree : shortcutStep^[i] B = shortcutStep^[i] (9*B-1))
    (hi : i ≤ B.log2+1) (pos : 0 < shortcutStep^[i] B) (pay : 196609*shortcutStep^[i] B ≤ B) :
    ¬ TriplingFullHorizonResidual.Residual4 B := by
  obtain ⟨k, rfl⟩ : ∃ k, B = 10+144*k := ⟨B/144, by omega⟩
  have idx : (10+144*k)/144 = k := by omega
  unfold TriplingFullHorizonResidual.Residual4
  rw [idx, test4_of_common_paid agree hi pos pay]
  decide

/-- **Crest parents exit `Residual4` on a merged drop.** If `B` is in the crest family and its
lower arm has a paid value at any step from the family's meeting clock up to `log2 B + 1`,
then `B ∉ Residual4`. -/
theorem crest_not_r4_of_late_drop {B s i : ℕ} (hB : B % 144 = 10)
    (meet : shortcutStep^[s] B = shortcutStep^[s] (9*B-1)) (hs : s ≤ i)
    (hi : i ≤ B.log2+1) (pos : 0 < shortcutStep^[i] B) (pay : 196609*shortcutStep^[i] B ≤ B) :
    ¬ TriplingFullHorizonResidual.Residual4 B :=
  not_r4_of_common_paid hB (agree_after meet hs) hi pos pay

#print axioms test4_of_common_paid
#print axioms crest_not_r4_of_late_drop

/-! ## The other direction: a live descendant of the lower arm freezes the lower forward check

Every disjunct of `test4` has a lower-arm conjunct (`Fl ∨ bl`, `Fl`, `search clock B`,
`search (log2 B+1) B`), so once `Fl` is false only a paid backward route into `B` can accept.
No meeting is needed for this direction. -/

open TriplingShortAncestorResidual in
/-- With the lower forward check false, `test4` can only accept through a paid backward route
into the lower arm `B` (bank word or ancestor search with fuel `log2 B + 1`). -/
theorem test4_needs_lower_route {k : ℕ}
    (fl : ResistantTwoBlockNative.forwardCheck (10+144*k) (10+144*k) = false)
    (acc : TriplingFullHorizonResidual.test4 k = true) :
    TriplingExactWordDecision.bank (10+144*k) (10+144*k) = true ∨
      search (10+144*k) ((10+144*k).log2+1) (10+144*k) = true := by
  by_contra h
  rw [not_or, Bool.not_eq_true, Bool.not_eq_true] at h
  obtain ⟨bl, sl⟩ := h
  have clk : TriplingSymmetricResidual.clock (10+144*k) ≤ (10+144*k).log2+1 := by
    unfold TriplingSymmetricResidual.clock
    exact Nat.min_le_left _ _
  have cl : search (10+144*k) (TriplingSymmetricResidual.clock (10+144*k)) (10+144*k) = false := by
    cases hc : search (10+144*k) (TriplingSymmetricResidual.clock (10+144*k)) (10+144*k) with
    | false => rfl
    | true =>
      obtain ⟨y, j, yp, pay, jq, hy⟩ := (search_iff ..).mp hc
      have back := (search_iff (10+144*k) ((10+144*k).log2+1) (10+144*k)).mpr
        ⟨y, j, yp, pay, jq.trans clk, hy⟩
      rw [sl] at back
      exact absurd back (by decide)
  have impMiss : TriplingExactWordDecision.improved k = false := by
    unfold TriplingExactWordDecision.improved
    change ((ResistantTwoBlockNative.forwardCheck (10+144*k) (10+144*k) ||
      TriplingExactWordDecision.bank (10+144*k) (10+144*k)) &&
      (ResistantTwoBlockNative.forwardCheck (10+144*k) (9*(10+144*k)-1) ||
      TriplingExactWordDecision.bank (10+144*k) (6*(10+144*k)-1)))=false
    simp only [fl, bl, Bool.false_or, Bool.false_and]
  have extMiss : extended k = false := by
    unfold extended
    change (TriplingExactWordDecision.improved k ||
      (ResistantTwoBlockNative.forwardCheck (10+144*k) (10+144*k) &&
        shortAncestor (10+144*k) (9*(10+144*k)-1)))=false
    simp only [impMiss, fl, Bool.false_or, Bool.false_and]
  have pairMiss : TriplingSymmetricResidual.pairSearch k = false := by
    unfold TriplingSymmetricResidual.pairSearch
    change (search (10+144*k) (TriplingSymmetricResidual.clock (10+144*k)) (10+144*k) &&
      search (10+144*k) (TriplingSymmetricResidual.clock (10+144*k)) (9*(10+144*k)-1))=false
    simp only [cl, Bool.false_and]
  have fullMiss : TriplingFullHorizonResidual.fullPair k = false := by
    unfold TriplingFullHorizonResidual.fullPair
    change (search (10+144*k) ((10+144*k).log2+1) (10+144*k) &&
      search (10+144*k) ((10+144*k).log2+1) (9*(10+144*k)-1))=false
    simp only [sl, Bool.false_and]
  have miss : TriplingFullHorizonResidual.test4 k = false := by
    simp only [TriplingFullHorizonResidual.test4, TriplingSymmetricResidual.test,
      extMiss, pairMiss, fullMiss, Bool.false_or]
  rw [miss] at acc
  exact absurd acc (by decide)

/-- A floor above the wallet on the whole horizon makes the forward check false. -/
theorem forward_false_of_floor {B x : ℕ}
    (floor : ∀ i ≤ B.log2+1, B < 196609*shortcutStep^[i] x) :
    ResistantTwoBlockNative.forwardCheck B x = false := by
  cases h : ResistantTwoBlockNative.forwardCheck B x with
  | false => rfl
  | true =>
    obtain ⟨i, hi, _, pay⟩ := (ResistantTwoBlockNative.forwardCheck_true _ _).mp h
    exact absurd (floor i hi) (by omega)

/-- **Live descendant floor.** If the lower arm reaches the source `n` at step `b`, the source does
not fall below itself for `w` steps, `B < 196609 n`, the first `b` iterates of `B` are above the
wallet, and `log2 B + 1 ≤ b + w`, then every iterate of `B` on the horizon is above the wallet. -/
theorem floor_of_live_descendant {B b n w : ℕ} (hn : shortcutStep^[b] B = n)
    (live : ∀ i ≤ w, n ≤ shortcutStep^[i] n) (bound : B < 196609*n)
    (early : ∀ i < b, B < 196609*shortcutStep^[i] B) (cover : B.log2+1 ≤ b+w) :
    ∀ i ≤ B.log2+1, B < 196609*shortcutStep^[i] B := by
  intro i hi
  by_cases hb : i < b
  · exact early i hb
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hb)
    rw [Nat.add_comm b d, iterate_add_apply, hn]
    exact bound.trans_le (Nat.mul_le_mul_left _ (live d (by omega)))

/-- **Live-descendant parents.** If a live source `n` is a descendant of the lower arm whose
liveness window covers the horizon, then `B ∈ Residual4` unless the lower arm has a paid
backward route (bank word or ancestor search). -/
theorem r4_of_live_descendant {k b n w : ℕ}
    (hn : shortcutStep^[b] (10+144*k) = n)
    (live : ∀ i ≤ w, n ≤ shortcutStep^[i] n) (bound : 10+144*k < 196609*n)
    (earlyB : ∀ i < b, 10+144*k < 196609*shortcutStep^[i] (10+144*k))
    (cover : (10+144*k).log2+1 ≤ b+w)
    (noBank : TriplingExactWordDecision.bank (10+144*k) (10+144*k) = false)
    (noRoute : TriplingShortAncestorResidual.search (10+144*k) ((10+144*k).log2+1)
      (10+144*k) = false) :
    TriplingFullHorizonResidual.Residual4 (10+144*k) := by
  have lo := floor_of_live_descendant hn live bound earlyB cover
  have idx : (10+144*k)/144 = k := by omega
  unfold TriplingFullHorizonResidual.Residual4
  rw [idx]
  cases h : TriplingFullHorizonResidual.test4 k with
  | false => rfl
  | true =>
    rcases test4_needs_lower_route (forward_false_of_floor lo) h
      with e | e
    · rw [noBank] at e; exact absurd e (by decide)
    · rw [noRoute] at e; exact absurd e (by decide)

/-- **Dichotomy.** For a parent `B ≡ 10 (mod 144)` with a live descendant source covering the
horizon, either `B ∈ Residual4` or the lower arm `B` has a paid backward route. -/
theorem r4_or_route_of_live_descendant {B b n w : ℕ} (hB : B % 144 = 10)
    (hn : shortcutStep^[b] B = n)
    (live : ∀ i ≤ w, n ≤ shortcutStep^[i] n) (bound : B < 196609*n)
    (earlyB : ∀ i < b, B < 196609*shortcutStep^[i] B)
    (cover : B.log2+1 ≤ b+w) :
    TriplingFullHorizonResidual.Residual4 B ∨
      TriplingExactWordDecision.bank B B = true ∨
      TriplingShortAncestorResidual.search B (B.log2+1) B = true := by
  obtain ⟨k, rfl⟩ : ∃ k, B = 10+144*k := ⟨B/144, by omega⟩
  cases hb : TriplingExactWordDecision.bank (10+144*k) (10+144*k) with
  | true => exact Or.inr (Or.inl rfl)
  | false =>
    cases hs : TriplingShortAncestorResidual.search (10+144*k) ((10+144*k).log2+1)
        (10+144*k) with
    | true => exact Or.inr (Or.inr rfl)
    | false => exact Or.inl (r4_of_live_descendant hn live bound earlyB cover hb hs)

#print axioms test4_needs_lower_route
#print axioms r4_of_live_descendant
#print axioms r4_or_route_of_live_descendant

end CollatzConjecture.CrestResidual4Mechanism
