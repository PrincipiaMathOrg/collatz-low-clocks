import Mathlib

/-!
# Last separation, generic-rank form

Generic form of the last-separation lemma for a rank function, with the
traded-rank facts (`compare`, `size`, `distinct`) as explicit hypotheses:
the concrete dependency chain does not build on the runner within its
time limit, so this file states the argument against exactly the facts
it uses.  Instantiating `rank := PowerTradedRank.rank`,
`price x y := PowerLeftWalk.price 0 x y` and `step := shortcutStep`
with `PowerTradedRank.compare`, `PowerTradedRank.size` and
`PowerTradedRank.distinct` gives the traded-rank statement.
-/

namespace CollatzConjecture.PowerLastSeparation

/-- Invariant label, generic step. -/
def Inv (step : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  ∀ n, P n ↔ P (step n)

/-- Valid address. -/
def Valid (d : ℕ) : Prop := 0 < d ∧ d % 9 = 1

/-- The one-step test at an address. -/
def Q (P : ℕ → Prop) (d : ℕ) : Prop := P d ↔ P (9 * d - 1)

/-- Paid below an address at a rank. -/
def Below (rank : ℕ → ℕ) (P : ℕ → Prop) (d : ℕ) : Prop :=
  ∀ c, 0 < c → c % 9 = 1 → rank c < rank d → Q P c

/-- Active address at a rank. -/
def Active (step : ℕ → ℕ) (rank : ℕ → ℕ) (d : ℕ) : Prop :=
  Valid d ∧ ∃ P : ℕ → Prop, Inv step P ∧ Below rank P d ∧ ¬ Q P d

variable {step rank : ℕ → ℕ} {price : ℕ → ℕ → ℕ} {x : ℕ}

/-- A separating invariant label has a least-rank failure, and it is paid
below that failure. -/
private theorem least_failure {P : ℕ → Prop}
    (compare : ∀ {P : ℕ → Prop} {x y d : ℕ}, Inv step P → Below rank P d →
      0 < x → 0 < y → price x y < rank d → (P x ↔ P y))
    (size : ∀ d, d ≤ rank d) (inv : Inv step P)
    (sep : ¬ (P x ↔ P 1)) (hx : 0 < x) :
    ∃ e, Valid e ∧ Below rank P e ∧ ¬ Q P e ∧
      ∀ f, Valid f → ¬ Q P f → rank e ≤ rank f := by
  classical
  -- Some valid address fails: otherwise `P` is paid below a large valid
  -- address and `compare` forces agreement between `x` and `1`.
  have hex : ∃ d, Valid d ∧ ¬ Q P d := by
    by_contra hcon
    push_neg at hcon
    set D := 9 * (price x 1 + 1) + 1 with hD
    have hvalid : Valid D := ⟨by omega, by omega⟩
    have hbelow : Below rank P D := by
      intro c hcpos hcmod _
      by_contra hfail
      exact hfail (hcon c ⟨hcpos, hcmod⟩)
    have hprice : price x 1 < rank D := by
      have hsize := size D
      omega
    exact sep (compare inv hbelow hx (by norm_num) hprice)
  -- Take a failure of least rank.
  set S : ℕ → Prop := fun r => ∃ d, Valid d ∧ rank d = r ∧ ¬ Q P d with hS
  have hne : ∃ r, S r := by
    obtain ⟨d, hv, hf⟩ := hex
    exact ⟨rank d, d, hv, rfl, hf⟩
  obtain ⟨e, hvalid, hrank, hfail⟩ := Nat.find_spec hne
  refine ⟨e, hvalid, ?_, hfail, ?_⟩
  · intro c hcpos hcmod hlt
    by_contra hfailc
    have hmem : S (rank c) := ⟨c, ⟨hcpos, hcmod⟩, rfl, hfailc⟩
    have := Nat.find_min hne (m := rank c) (by omega)
    exact this hmem
  · intro f hfvalid hffail
    have hmem : S (rank f) := ⟨f, hfvalid, rfl, hffail⟩
    have := Nat.find_min' hne hmem
    omega

/- The last-separation address for `x`: active at the traded rank, and for
invariant labels paid below it, `Q` at the address is equivalent to agreeing
on `x` and `1`. -/
set_option maxHeartbeats 2000000 in
theorem exists_last
    (compare : ∀ {P : ℕ → Prop} {x y d : ℕ}, Inv step P → Below rank P d →
      0 < x → 0 < y → price x y < rank d → (P x ↔ P y))
    (size : ∀ d, d ≤ rank d)
    (distinct : ∀ {e d : ℕ}, Active step rank e → Active step rank d →
      rank e = rank d → e = d)
    (hx : 0 < x)
    (hsep : ¬ ∀ P : ℕ → Prop, Inv step P → (P x ↔ P 1)) :
    ∃ d, Active step rank d ∧
      ∀ P : ℕ → Prop, Inv step P → Below rank P d → (Q P d ↔ (P x ↔ P 1)) := by
  classical
  push Not at hsep
  obtain ⟨P₀, inv₀, sep₀⟩ := hsep
  have sep₀' : ¬ (P₀ x ↔ P₀ 1) :=
    fun h => sep₀.elim (fun ⟨a, b⟩ => b (h.mp a)) (fun ⟨a, b⟩ => a (h.mpr b))
  -- `Good r`: some separating label has an active failure at rank `r`.
  set Good : ℕ → Prop := fun r =>
    ∃ P : ℕ → Prop, Inv step P ∧ ¬ (P x ↔ P 1) ∧
      ∃ d, Valid d ∧ rank d = r ∧ Below rank P d ∧ ¬ Q P d with hGood
  -- Every good rank is at most `price 0 x 1`, by `compare`.
  have hbound : ∀ r, Good r → r ≤ price x 1 := by
    rintro r ⟨P, inv, sep, d, -, hrank, hbelow, -⟩
    by_contra hgt
    push_neg at hgt
    exact sep (compare inv hbelow hx (by norm_num) (by omega))
  -- Good ranks exist, from the least failure of `P₀`.
  obtain ⟨e₀, hv₀, hb₀, hf₀, -⟩ := least_failure compare size inv₀ sep₀' hx
  have hgood₀ : Good (rank e₀) :=
    ⟨P₀, inv₀, sep₀', e₀, hv₀, rfl, hb₀, hf₀⟩
  -- Take the greatest good rank and a witness label/address attaining it.
  set rstar := Nat.findGreatest Good (price x 1) with hrstar
  have hspec : Good rstar := by
    rw [hrstar]
    exact Nat.findGreatest_spec (hbound _ hgood₀) hgood₀
  obtain ⟨R, invR, sepR, d, hvalid, hrankd, hbelowR, hfailR⟩ := hspec
  have hmax : ∀ r, Good r → r ≤ rstar :=
    fun r hr => Nat.le_findGreatest (hbound r hr) hr
  refine ⟨d, ⟨hvalid, R, invR, hbelowR, hfailR⟩, ?_⟩
  -- Separating labels paid below `d` fail at `d`: their least failure rank
  -- is good, hence at most `rstar = rank d`, not below it (paid below `d`),
  -- and equality forces the same address by distinctness of the rank.
  have sep_fail : ∀ P : ℕ → Prop, Inv step P → ¬ (P x ↔ P 1) →
      Below rank P d → ¬ Q P d := by
    intro P inv sep hbelow
    obtain ⟨e, hve, hbe, hfe, -⟩ := least_failure compare size inv sep hx
    have hgood : Good (rank e) := ⟨P, inv, sep, e, hve, rfl, hbe, hfe⟩
    have hle : rank e ≤ rank d := by
      have := hmax _ hgood
      omega
    rcases hle.lt_or_eq with hlt | heq
    · exact absurd (hbelow e hve.1 hve.2 hlt) hfe
    · have hed : e = d :=
        distinct ⟨hve, P, inv, hbe, hfe⟩
          ⟨hvalid, R, invR, hbelowR, hfailR⟩ heq
      rwa [hed] at hfe
  intro P inv hbelow
  constructor
  · intro hQ
    by_contra hsepP
    exact sep_fail P inv hsepP hbelow hQ
  · intro hagree
    by_contra hfail
    -- The xor label `T = ¬(P ↔ R)` separates `x` from `1`, is invariant,
    -- and is paid below `d`, so it must fail at `d`; but `P` and `R` both
    -- fail at `d`, so `T` passes there.  Contradiction.
    set T : ℕ → Prop := fun n => ¬ (P n ↔ R n) with hT
    have invT : Inv step T := by
      intro n
      show (¬ (P n ↔ R n)) ↔ ¬ (P (step n) ↔ R (step n))
      rw [inv n, invR n]
    have sepT : ¬ (T x ↔ T 1) := by
      show ¬ ((¬ (P x ↔ R x)) ↔ ¬ (P 1 ↔ R 1))
      by_cases hpx : P x <;> by_cases hrx : R x <;> simp_all
    have hbelowT : Below rank T d := by
      intro c hcpos hcmod hlt
      have hPc := hbelow c hcpos hcmod hlt
      have hRc := hbelowR c hcpos hcmod hlt
      show (¬ (P c ↔ R c)) ↔ ¬ (P (9 * c - 1) ↔ R (9 * c - 1))
      exact not_iff_not.mpr
        ⟨fun h => ⟨fun hp' => hRc.mp (h.mp (hPc.mpr hp')),
                   fun hr' => hPc.mp (h.mpr (hRc.mpr hr'))⟩,
         fun h => ⟨fun hp => hRc.mpr (h.mp (hPc.mp hp)),
                   fun hr => hPc.mpr (h.mpr (hRc.mp hr))⟩⟩
    have hfailT : ¬ Q T d := sep_fail T invT sepT hbelowT
    apply hfailT
    show (¬ (P d ↔ R d)) ↔ ¬ (P (9 * d - 1) ↔ R (9 * d - 1))
    simp only [Q] at hfail hfailR
    by_cases hpd : P d <;> by_cases hrd : R d <;> simp_all

/-- Corollary in frame form: a label paid below the last-separation
address `d`, failing at `d`, with first missing number `m`, has `m ≤ x`.
For a retained `U` site at `d`, `PowerPairedGaps.U.frame` supplies exactly
these hypotheses (`inv`, `one`, `fail`, and `first`), giving `s.m ≤ x`;
that instantiation is not included here because the `PowerPairedGapSite`
dependency chain times out on the build runner. -/
theorem frame_le_of_last {P : ℕ → Prop} {d m : ℕ} (hx : 0 < x)
    (hlast : ∀ P : ℕ → Prop, Inv step P → Below rank P d → (Q P d ↔ (P x ↔ P 1)))
    (inv : Inv step P) (below : Below rank P d) (fail : ¬ Q P d)
    (high : 1 < m) (earlier : ∀ y, 0 < y → y < m → P y) :
    m ≤ x := by
  have hsep : ¬ (P x ↔ P 1) := fun h => fail ((hlast P inv below).mpr h)
  have hone : P 1 := earlier 1 (by norm_num) high
  have hnotx : ¬ P x := fun h => hsep ⟨fun _ => hone, fun _ => h⟩
  by_contra hgt
  push_neg at hgt
  exact hnotx (earlier x hx hgt)

#print axioms exists_last
#print axioms frame_le_of_last

end CollatzConjecture.PowerLastSeparation
