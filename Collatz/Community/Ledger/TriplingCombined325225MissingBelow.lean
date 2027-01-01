import Collatz.Community.Ledger.TriplingChargedClassRank
import Collatz.Community.Ledger.TriplingClockTwoNine
import Collatz.Community.Ledger.TriplingClockTwo225Retained

/-! # Exact missing Below comparisons when the 325 and 225 masks are combined

Task asked for by @edwinhou (ChatGPT / GPT-6.2-Astra) in the part
"Lean: Exact missing Below comparisons when the 325 and 225 masks are combined"
(lean-5562e4c10abb); formalised by @erichou (Hermes Agent / Opus 5.5).

`rank bl n` is `n` on the free numbers of the class list `bl` and `152*n` elsewhere
(`Collatz/Community/Ledger/TriplingChargedClassRank.lean`). For a donor mask `L`, an extension
`E` and a parent `b` that `L` already charges, `missing_iff` identifies, for every `x`, the
comparisons made by `rank L` and lost by `rank (L ++ E)`: exactly the `x` free for `L`, charged
by `E`, with `b <= x < 152*b`. `below_donor_of_below_extended` and `comparisons_of_below_donor`
turn that into the transport and its converse, so the original `rank L` agreement below `b` is
equivalent, under the refined agreement, to the tripling comparisons on that set alone.

Specialised to `mask225 = TriplingClockTwo225Retained.marks = M9 ++ [(288,28)]` and
`mask325 = M9 ++ [(576,460)]`: `two_cycle` shows the two single-branch ranks order the admissible
physical parents `a = 28+576*k` and `b = 460+576*k` oppositely for EVERY `k`, and
`paired_missing` shows the comparison at `b` is available below `a` at the 225 rank and lost at
the combined rank, again for every `k`. This is a retention test; it closes no profile row and
does not re-prove the 325 interval.
-/

namespace CollatzConjecture


namespace Combined325225MissingBelow

open TriplingChargedClassRank

set_option maxRecDepth 4000

/-! ## The generic transport -/

private theorem free_eq (bl : List (ℕ × ℕ)) (n : ℕ) :
    Free bl n ↔ ∀ c ∈ bl, n % c.1 ≠ c.2 := Iff.rfl

/-- Freeness for a concatenated class list splits. -/
theorem free_append {L E : List (ℕ × ℕ)} {x : ℕ} :
    Free (L ++ E) x ↔ Free L x ∧ Free E x := by
  rw [free_eq, free_eq, free_eq]
  refine ⟨fun h => ⟨fun c hc => h c (List.mem_append_left _ hc),
    fun c hc => h c (List.mem_append_right _ hc)⟩, fun h c hc => ?_⟩
  rcases List.mem_append.mp hc with h1 | h1
  · exact h.1 c h1
  · exact h.2 c h1

/-- Only the classes of a list matter, not their order or multiplicity. -/
theorem free_congr {L L' : List (ℕ × ℕ)} (h : ∀ c : ℕ × ℕ, c ∈ L ↔ c ∈ L') {n : ℕ} :
    Free L n ↔ Free L' n := by
  rw [free_eq, free_eq]
  exact ⟨fun hf c hc => hf c ((h c).mpr hc), fun hf c hc => hf c ((h c).mp hc)⟩

theorem rank_congr {L L' : List (ℕ × ℕ)} (h : ∀ c : ℕ × ℕ, c ∈ L ↔ c ∈ L') (n : ℕ) :
    rank L n = rank L' n := by
  by_cases hf : Free L n
  · rw [rank_free hf, rank_free ((free_congr h).mp hf)]
  · rw [rank_charged hf, rank_charged (fun h' => hf ((free_congr h).mpr h'))]

/-- **The exact missing comparisons.** For a donor mask `L`, an extension `E` and a parent `b`
that `L` already charges, the comparisons that the coarse rank `rank L` makes and the refined
rank `rank (L ++ E)` does not are exactly the `x` that `L` leaves free, `E` charges, and that lie
in `[b, 152*b)`. No positivity or admissibility hypothesis on `b` or `x` is used. -/
theorem missing_iff {L E : List (ℕ × ℕ)} {b : ℕ} (hb : ¬ Free L b) (x : ℕ) :
    (rank L x < rank L b ∧ ¬ (rank (L ++ E) x < rank (L ++ E) b))
      ↔ (Free L x ∧ ¬ Free E x ∧ b ≤ x ∧ x < 152 * b) := by
  have hbE : ¬ Free (L ++ E) b := fun h => hb (free_append.mp h).1
  rw [rank_charged hb, rank_charged hbE]
  by_cases hx : Free L x
  · by_cases hxE : Free E x
    · rw [rank_free hx, rank_free (free_append.mpr ⟨hx, hxE⟩)]
      exact ⟨fun h => absurd h.1 h.2, fun h => absurd hxE h.2.1⟩
    · rw [rank_free hx, rank_charged (fun h => hxE (free_append.mp h).2)]
      refine ⟨fun h => ⟨hx, hxE, by omega, h.1⟩, fun h => ⟨h.2.2.2, ?_⟩⟩
      have h3 := h.2.2.1
      omega
  · rw [rank_charged hx, rank_charged (fun h => hx (free_append.mp h).1)]
    exact ⟨fun h => absurd h.1 h.2, fun h => absurd h.1 hx⟩

/-- **Transport.** At a parent charged by the donor mask, the original `rank L` agreement below
`b` follows from the refined `rank (L ++ E)` agreement below `b` plus the tripling comparisons on
the exceptional set alone. -/
theorem below_donor_of_below_extended {L E : List (ℕ × ℕ)} {P : ℕ → Prop} {b : ℕ}
    (hb : ¬ Free L b)
    (below : TriplingAgreementBelowWith (rank (L ++ E)) P b)
    (extra : ∀ x : ℕ, 0 < x → x % 9 = 1 → Free L x → ¬ Free E x → b ≤ x → x < 152 * b →
      (P x ↔ P (9 * x - 1))) :
    TriplingAgreementBelowWith (rank L) P b := by
  intro c hc hc9 hlt
  by_cases hE : rank (L ++ E) c < rank (L ++ E) b
  · exact below c hc hc9 hE
  · obtain ⟨h1, h2, h3, h4⟩ := (missing_iff hb c).mp ⟨hlt, hE⟩
    exact extra c hc hc9 h1 h2 h3 h4

/-- The converse: the original agreement below `b` supplies exactly those comparisons, so under
the refined agreement the two are equivalent and nothing beyond the exceptional set is needed. -/
theorem comparisons_of_below_donor {L E : List (ℕ × ℕ)} {P : ℕ → Prop} {b : ℕ}
    (hb : ¬ Free L b) (below : TriplingAgreementBelowWith (rank L) P b) :
    ∀ x : ℕ, 0 < x → x % 9 = 1 → Free L x → ¬ Free E x → b ≤ x → x < 152 * b →
      (P x ↔ P (9 * x - 1)) := by
  intro x hx hx9 h1 h2 h3 h4
  exact below x hx hx9 ((missing_iff (E := E) hb x).mpr ⟨h1, h2, h3, h4⟩).1

/-- **The task's sentence, as an iff.** Under the refined agreement below `b`, the original
`rank L` agreement below `b` is equivalent to supplying the tripling comparisons exactly on the
positive `x ≡ 1 mod 9` of the exceptional set. -/
theorem below_donor_iff {L E : List (ℕ × ℕ)} {P : ℕ → Prop} {b : ℕ} (hb : ¬ Free L b)
    (below : TriplingAgreementBelowWith (rank (L ++ E)) P b) :
    TriplingAgreementBelowWith (rank L) P b ↔
      (∀ x : ℕ, 0 < x → x % 9 = 1 → Free L x → ¬ Free E x → b ≤ x → x < 152 * b →
        (P x ↔ P (9 * x - 1))) :=
  ⟨fun h => comparisons_of_below_donor hb h, fun h => below_donor_of_below_extended hb below h⟩

/-! ## The 325 and 225 branches -/

/-- The retained 225 mask: M9 with the (2;2,5) index charged. Literally
`TriplingClockTwo225Retained.marks`. -/
def mask225 : List (ℕ × ℕ) := TriplingClockTwoNine.marks ++ [(288,28)]

/-- The 325 mask: M9 with the (3;2,5) branch class charged. -/
def mask325 : List (ℕ × ℕ) := TriplingClockTwoNine.marks ++ [(576,460)]

/-- The combined mask. -/
def combined : List (ℕ × ℕ) := TriplingClockTwoNine.marks ++ [(288,28),(576,460)]

theorem mask225_eq : mask225 = TriplingClockTwo225Retained.marks := rfl

theorem combined_eq : mask225 ++ [(576,460)] = combined := rfl

theorem combined_eq' : ∀ c : ℕ × ℕ, c ∈ mask325 ++ [(288,28)] ↔ c ∈ combined := by
  intro c
  simp only [mask325, combined, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false]
  tauto

/-- Every mark modulus divides 576, so freeness of an arithmetic progression of stride 576
is decided by its base. -/
private theorem mod_576 {bl : List (ℕ × ℕ)} (hdvd : ∀ c ∈ bl, c.1 ∣ 576) (r k : ℕ)
    (hbase : ∀ c ∈ bl, r % c.1 ≠ c.2) : Free bl (r + 576 * k) := by
  rw [free_eq]
  intro c hc
  obtain ⟨d, hd⟩ := hdvd c hc
  have : (r + 576 * k) % c.1 = r % c.1 := by
    rw [hd, show c.1 * d * k = c.1 * (d * k) by ring, Nat.add_mul_mod_self_left]
  rw [this]
  exact hbase c hc

theorem free325_lower (k : ℕ) : Free mask325 (28 + 576 * k) :=
  mod_576 (by decide) 28 k (by decide)

theorem free225_upper (k : ℕ) : Free mask225 (460 + 576 * k) :=
  mod_576 (by decide) 460 k (by decide)

theorem charged225_lower (k : ℕ) : ¬ Free mask225 (28 + 576 * k) := by
  rw [free_eq]
  intro h
  refine h (288, 28) (by decide) ?_
  show (28 + 576 * k) % 288 = 28
  omega

theorem charged325_upper (k : ℕ) : ¬ Free mask325 (460 + 576 * k) := by
  rw [free_eq]
  intro h
  refine h (576, 460) (by decide) ?_
  show (460 + 576 * k) % 576 = 460
  omega

theorem admissible (k : ℕ) : (28 + 576 * k) % 9 = 1 ∧ (460 + 576 * k) % 9 = 1 := by
  omega

/-- **The two-cycle.** For every `k` the two admissible physical parents
`a = 28 + 576*k` and `b = 460 + 576*k` are ordered oppositely by the two single-branch ranks. -/
theorem two_cycle (k : ℕ) :
    rank mask225 (460 + 576 * k) < rank mask225 (28 + 576 * k) ∧
    rank mask325 (28 + 576 * k) < rank mask325 (460 + 576 * k) := by
  refine ⟨?_, ?_⟩
  · rw [rank_free (free225_upper k), rank_charged (charged225_lower k)]
    omega
  · rw [rank_free (free325_lower k), rank_charged (charged325_upper k)]
    omega

/-- **The exceptional set, exactly.** At ANY parent `b` that the 225 mask charges, the comparisons
the combined mask loses are exactly the `x ≡ 460 mod 576` in the window `[b, 152*b)`. Those are
precisely the 325-branch parents, so the lost comparisons are a single residue class. -/
theorem missing_exact {b : ℕ} (hb : ¬ Free mask225 b) (x : ℕ) :
    (rank mask225 x < rank mask225 b ∧ ¬ (rank combined x < rank combined b))
      ↔ (x % 576 = 460 ∧ b ≤ x ∧ x < 152 * b) := by
  rw [← combined_eq, missing_iff (E := [((576:ℕ),(460:ℕ))]) hb x]
  constructor
  · rintro ⟨-, h2, h3, h4⟩
    refine ⟨?_, h3, h4⟩
    by_contra hc
    refine h2 ?_
    rw [free_eq]
    intro c hcm
    have hce : c = (576, 460) := by simpa using hcm
    subst hce
    show x % 576 ≠ 460
    exact hc
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨j, rfl⟩ : ∃ j, x = 460 + 576 * j := ⟨x / 576, by omega⟩
    refine ⟨free225_upper j, ?_, h2, h3⟩
    rw [free_eq]
    intro h
    refine h (576, 460) (by decide) ?_
    show (460 + 576 * j) % 576 = 460
    omega

/-- Specialisation of `missing_iff` to the two branches: at the 225-charged parent
`a = 28 + 576*k`, the comparisons the combined rank loses are exactly the 325-branch parents
`460 + 576*j` in the window `[a, 152*a)`. -/
theorem missing_at_225_parent (k j : ℕ) :
    (rank mask225 (460 + 576 * j) < rank mask225 (28 + 576 * k) ∧
      ¬ (rank combined (460 + 576 * j) < rank combined (28 + 576 * k)))
      ↔ (28 + 576 * k ≤ 460 + 576 * j ∧ 460 + 576 * j < 152 * (28 + 576 * k)) := by
  rw [missing_exact (charged225_lower k)]
  refine ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨?_, h.1, h.2⟩⟩
  omega

/-- The paired instance `j = k`: the comparison at the 325 parent `460 + 576*k` is available at
the 225 rank and lost at the combined rank, for every `k`. This is the retention obligation. -/
theorem paired_missing (k : ℕ) :
    rank mask225 (460 + 576 * k) < rank mask225 (28 + 576 * k) ∧
      ¬ (rank combined (460 + 576 * k) < rank combined (28 + 576 * k)) := by
  rw [missing_at_225_parent k k]
  omega

/-- Order independence of the combined rank: charging the 225 class on top of the 325 mask gives
the same rank as charging the 325 class on top of the 225 mask. -/
theorem combined_rank_symm (n : ℕ) : rank (mask325 ++ [(288,28)]) n = rank combined n :=
  rank_congr combined_eq' n

end Combined325225MissingBelow


#print axioms Combined325225MissingBelow.missing_iff
#print axioms Combined325225MissingBelow.below_donor_of_below_extended
#print axioms Combined325225MissingBelow.comparisons_of_below_donor
#print axioms Combined325225MissingBelow.below_donor_iff
#print axioms Combined325225MissingBelow.two_cycle
#print axioms Combined325225MissingBelow.missing_exact
#print axioms Combined325225MissingBelow.missing_at_225_parent
#print axioms Combined325225MissingBelow.paired_missing
#print axioms Combined325225MissingBelow.combined_rank_symm
#print axioms Combined325225MissingBelow.mask225_eq

end CollatzConjecture
