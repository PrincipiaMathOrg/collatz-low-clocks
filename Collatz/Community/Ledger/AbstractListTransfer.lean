import Collatz.Community.Ledger.WalletUnifiedResidual
/-!
# Abstract list transfer (uimspeedrun, Principia n-32a9a2bc71, Theorem 2)

Formalizes the arithmetic-free part of "Induction at one rank" in uimspeedrun's note
n-32a9a2bc71: given a rank `V`, a residual set `R` whose callback test at `V` is equivalent to the
goal, and for each index `B` a finite list `L B` of comparisons whose truth implies `Q B`, one may
change the rank on the union `D` of the lists to `W c = 2 b(c) - 1` (`b(c)` the least index whose
list contains `c`) and keep `2 V` elsewhere. Then the callback test at `W` on `D` alone proves the
goal. The proof is the paper's strong induction on `W` below `2 V(B) = 2 B`.

`transfer` is the generic core (any `W` with `2 V ≤ W` off `D` and `W c < 2 V B` on the list of a
residual `B`); `transfer_first` uses the concrete first-requester rank `listW`; `wallet_list_iff`
specializes to `WalletUnifiedResidual` (`Residual J`, `V J`, `TriplingAgreementBelowWith`); the
nonresidual members of `D` are a hypothesis there (the paper's "Why the original payments
survive" arithmetic is not formalized here). `wallet_anton` plugs in a list interface of the shape
`∀ x>0, x%9=1 → ∃ L, L.length ≤ 28 ∧ (∀ c∈L, c%576=532 ∧ 35*x<c ∧ c ≤ 2^21*x) ∧ ((∀ c∈L, Q P c) → Q P x)`.
-/
namespace CollatzConjecture.AbstractListTransfer

/-- `Q` holds at every eligible `c` strictly cheaper than `b` at rank `U`. -/
def BelowAt (Elig Q : ℕ → Prop) (U : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ c, Elig c → U c < U b → Q c

/-- Generic list transfer. -/
theorem transfer {Elig Q R D : ℕ → Prop} {V W : ℕ → ℕ} {L : ℕ → List ℕ}
    (crit : (∀ B, R B → BelowAt Elig Q V B → Q B) → ∀ x, Elig x → Q x)
    (out : ∀ c, ¬ D c → 2 * V c ≤ W c)
    (inD : ∀ B, R B → ∀ c ∈ L B, D c ∧ W c < 2 * V B)
    (impl : ∀ B, R B → (∀ c ∈ L B, Q c) → Q B)
    (test : ∀ d, D d → BelowAt Elig Q W d → Q d) :
    ∀ x, Elig x → Q x := by
  apply crit
  intro B hR hB
  have key : ∀ n, ∀ d, D d → W d = n → n < 2 * V B → Q d := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd hn hlt
      apply test d hd
      intro c hc hcd
      by_cases hcD : D c
      · exact ih (W c) (by omega) c hcD rfl (by omega)
      · apply hB c hc
        have := out c hcD
        omega
  apply impl B hR
  intro c hc
  obtain ⟨hcD, hlt⟩ := inD B hR c hc
  exact key _ c hcD rfl hlt

/-- Generic list transfer as an equivalence, when the list members are eligible. -/
theorem transfer_iff {Elig Q R D : ℕ → Prop} {V W : ℕ → ℕ} {L : ℕ → List ℕ}
    (crit : (∀ B, R B → BelowAt Elig Q V B → Q B) → ∀ x, Elig x → Q x)
    (out : ∀ c, ¬ D c → 2 * V c ≤ W c)
    (inD : ∀ B, R B → ∀ c ∈ L B, D c ∧ W c < 2 * V B)
    (impl : ∀ B, R B → (∀ c ∈ L B, Q c) → Q B)
    (sub : ∀ d, D d → Elig d) :
    (∀ x, Elig x → Q x) ↔ ∀ d, D d → BelowAt Elig Q W d → Q d :=
  ⟨fun all d hd _ => all d (sub d hd), transfer crit out inD impl⟩

/-- The union of the lists of the indices. -/
def ListD (Idx : ℕ → Prop) (L : ℕ → List ℕ) (c : ℕ) : Prop := ∃ B, Idx B ∧ c ∈ L B

/-- First-requester rank: `2 b(c) - 1` on the union, `2 V` elsewhere. -/
noncomputable def listW (Idx : ℕ → Prop) (L : ℕ → List ℕ) (V : ℕ → ℕ) (c : ℕ) : ℕ := by
  classical
  exact if h : ListD Idx L c then 2 * Nat.find h - 1 else 2 * V c

theorem listW_out {Idx : ℕ → Prop} {L : ℕ → List ℕ} {V : ℕ → ℕ} {c : ℕ}
    (h : ¬ ListD Idx L c) : listW Idx L V c = 2 * V c := by
  unfold listW
  rw [dif_neg h]

theorem listW_le {Idx : ℕ → Prop} {L : ℕ → List ℕ} {V : ℕ → ℕ} {B c : ℕ}
    (hB : Idx B) (hc : c ∈ L B) : listW Idx L V c ≤ 2 * B - 1 := by
  classical
  have h : ListD Idx L c := ⟨B, hB, hc⟩
  unfold listW
  rw [dif_pos h]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (Nat.find_min' h ⟨hB, hc⟩)) 1

/-- List transfer with the first-requester rank. -/
theorem transfer_first {Elig Q R Idx : ℕ → Prop} {V : ℕ → ℕ} {L : ℕ → List ℕ}
    (crit : (∀ B, R B → BelowAt Elig Q V B → Q B) → ∀ x, Elig x → Q x)
    (hIdx : ∀ B, R B → Idx B) (hV : ∀ B, R B → V B = B) (hpos : ∀ B, R B → 0 < B)
    (impl : ∀ B, R B → (∀ c ∈ L B, Q c) → Q B)
    (test : ∀ d, ListD Idx L d → BelowAt Elig Q (listW Idx L V) d → Q d) :
    ∀ x, Elig x → Q x := by
  refine transfer crit (fun c h => (listW_out h).ge) ?_ impl test
  intro B hR c hc
  refine ⟨⟨B, hIdx B hR, hc⟩, ?_⟩
  have h1 := listW_le (V := V) (hIdx B hR) hc
  have h2 := hV B hR
  have h3 := hpos B hR
  omega

/-- Equivalence form of `transfer_first`. -/
theorem transfer_first_iff {Elig Q R Idx : ℕ → Prop} {V : ℕ → ℕ} {L : ℕ → List ℕ}
    (crit : (∀ B, R B → BelowAt Elig Q V B → Q B) → ∀ x, Elig x → Q x)
    (hIdx : ∀ B, R B → Idx B) (hV : ∀ B, R B → V B = B) (hpos : ∀ B, R B → 0 < B)
    (impl : ∀ B, R B → (∀ c ∈ L B, Q c) → Q B)
    (sub : ∀ d, ListD Idx L d → Elig d) :
    (∀ x, Elig x → Q x) ↔ ∀ d, ListD Idx L d → BelowAt Elig Q (listW Idx L V) d → Q d :=
  ⟨fun all d hd _ => all d (sub d hd), transfer_first crit hIdx hV hpos impl⟩

/-- Choose one list per index from a pointwise list interface. -/
theorem choose_lists {Idx Q : ℕ → Prop} {S : ℕ → List ℕ → Prop}
    (h : ∀ B, Idx B → ∃ l, S B l ∧ ((∀ c ∈ l, Q c) → Q B)) :
    ∃ L : ℕ → List ℕ, ∀ B, Idx B → S B (L B) ∧ ((∀ c ∈ L B, Q c) → Q B) := by
  classical
  refine ⟨fun B => if hB : Idx B then Classical.choose (h B hB) else [], ?_⟩
  intro B hB
  simp only [dif_pos hB]
  exact Classical.choose_spec (h B hB)

open WalletUnifiedResidual (Residual V)
open WalletFiveEqualRank (Q)
open TriplingNineStackedThree (Bottom)

/-- The indices: positive Bottom inputs that are 1 mod 9. -/
abbrev BottomIdx (B : ℕ) : Prop := 0 < B ∧ B % 9 = 1 ∧ Bottom B

theorem below_iff (U : ℕ → ℕ) (P : ℕ → Prop) (b : ℕ) :
    BelowAt (fun x => 0 < x ∧ x % 9 = 1) (Q P) U b ↔ TriplingAgreementBelowWith U P b := by
  unfold BelowAt TriplingAgreementBelowWith
  exact ⟨fun h c p u lt => h c ⟨p, u⟩ lt, fun h c e lt => h c e.1 e.2 lt⟩

/-- uimspeedrun's Theorem 2 over `WalletUnifiedResidual`: with one list per Bottom index, the
callback test at the first-requester rank on the listed integers is equivalent to all eligible `Q`,
given the nonresidual listed integers. -/
theorem wallet_list_iff (J : ℕ → ℕ) {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ → List ℕ)
    (impl : ∀ B, BottomIdx B → (∀ c ∈ L B, Q P c) → Q P B)
    (unit : ∀ B, BottomIdx B → ∀ c ∈ L B, 0 < c ∧ c % 9 = 1)
    (nonres : ∀ d, ListD BottomIdx L d → ¬ Residual J d →
      TriplingAgreementBelowWith (listW BottomIdx L (V J)) P d → Q P d) :
    (∀ x, 0 < x → x % 9 = 1 → Q P x) ↔
    ∀ d, ListD BottomIdx L d → Residual J d →
      TriplingAgreementBelowWith (listW BottomIdx L (V J)) P d → Q P d := by
  have crit : (∀ B, Residual J B → BelowAt (fun x => 0 < x ∧ x % 9 = 1) (Q P) (V J) B → Q P B) →
      ∀ x, (0 < x ∧ x % 9 = 1) → Q P x := by
    intro cb x hx
    exact (WalletUnifiedResidual.criterion J hp).mpr
      (fun B hR hB => cb B hR ((below_iff _ _ _).mpr hB)) x hx.1 hx.2
  have key := transfer_first_iff (Elig := fun x => 0 < x ∧ x % 9 = 1) (Q := Q P)
    (R := Residual J) (Idx := BottomIdx) (V := V J) (L := L) crit
    (fun B hR => ⟨hR.1, hR.2.1, hR.2.2.1⟩)
    (fun B hR => WalletSelectiveQuote.bottom_price (WalletUnifiedResidual.program J) hR.2.2.1)
    (fun B hR => hR.1)
    (fun B hR => impl B ⟨hR.1, hR.2.1, hR.2.2.1⟩)
    (fun d hd => by obtain ⟨B, hB, hc⟩ := hd; exact unit B hB d hc)
  constructor
  · intro all d hd _ _
    obtain ⟨B, hB, hc⟩ := hd
    exact all d (unit B hB d hc).1 (unit B hB d hc).2
  · intro test x px ux
    refine key.mpr ?_ x ⟨px, ux⟩
    intro d hd hb
    have hb' := (below_iff _ _ _).mp hb
    by_cases hr : Residual J d
    · exact test d hd hr hb'
    · exact nonres d hd hr hb'

/-- The list interface of the shape anton proposed plugs in: one gets lists with the stated
per-entry bounds on which the test at the first-requester rank is equivalent to all eligible `Q`
(given the nonresidual listed integers). -/
theorem wallet_anton (J : ℕ → ℕ) {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (lists : ∀ x, 0 < x → x % 9 = 1 → ∃ l : List ℕ, l.length ≤ 28 ∧
      (∀ c ∈ l, c % 576 = 532 ∧ 35 * x < c ∧ c ≤ 2 ^ 21 * x) ∧ ((∀ c ∈ l, Q P c) → Q P x)) :
    ∃ L : ℕ → List ℕ,
      (∀ B, BottomIdx B → (L B).length ≤ 28 ∧
        ∀ c ∈ L B, c % 576 = 532 ∧ 35 * B < c ∧ c ≤ 2 ^ 21 * B) ∧
      ((∀ d, ListD BottomIdx L d → ¬ Residual J d →
          TriplingAgreementBelowWith (listW BottomIdx L (V J)) P d → Q P d) →
        ((∀ x, 0 < x → x % 9 = 1 → Q P x) ↔
          ∀ d, ListD BottomIdx L d → Residual J d →
            TriplingAgreementBelowWith (listW BottomIdx L (V J)) P d → Q P d)) := by
  obtain ⟨L, hL⟩ := choose_lists (Idx := BottomIdx) (Q := Q P)
    (S := fun B l => l.length ≤ 28 ∧ ∀ c ∈ l, c % 576 = 532 ∧ 35 * B < c ∧ c ≤ 2 ^ 21 * B)
    (fun B hB => by
      obtain ⟨l, h1, h2, h3⟩ := lists B hB.1 hB.2.1
      exact ⟨l, ⟨h1, h2⟩, h3⟩)
  refine ⟨L, fun B hB => (hL B hB).1, fun nonres => ?_⟩
  refine wallet_list_iff J hp L (fun B hB => (hL B hB).2) ?_ nonres
  intro B hB c hc
  have h := (hL B hB).1.2 c hc
  omega

/-- anton's `WalletSinglePaths.cover` shape (lists independent of `P`) plugs in: one gets fixed
lists with the stated bounds on which, for every schedule `J` and invariant `P`, the test at the
first-requester rank is equivalent to all eligible `Q` (given the nonresidual listed integers). -/
theorem wallet_cover
    (cover : ∀ x : ℕ, x % 9 = 1 → ∃ L : List ℕ, L.length ≤ 28 ∧
      (∀ c ∈ L, c % 576 = 532 ∧ 35 * x < c ∧ c ≤ 2 ^ 21 * x) ∧
      ∀ P : ℕ → Prop, (∀ y, P y ↔ P (shortcutStep y)) → (∀ c ∈ L, Q P c) → Q P x) :
    ∃ L : ℕ → List ℕ,
      (∀ B, BottomIdx B → (L B).length ≤ 28 ∧
        ∀ c ∈ L B, c % 576 = 532 ∧ 35 * B < c ∧ c ≤ 2 ^ 21 * B) ∧
      ∀ (J : ℕ → ℕ) (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ d, ListD BottomIdx L d → ¬ Residual J d →
          TriplingAgreementBelowWith (listW BottomIdx L (V J)) P d → Q P d) →
        ((∀ x, 0 < x → x % 9 = 1 → Q P x) ↔
          ∀ d, ListD BottomIdx L d → Residual J d →
            TriplingAgreementBelowWith (listW BottomIdx L (V J)) P d → Q P d) := by
  classical
  refine ⟨fun B => if h : B % 9 = 1 then Classical.choose (cover B h) else [], ?_, ?_⟩
  · intro B hB
    have s := Classical.choose_spec (cover B hB.2.1)
    simp only [dif_pos hB.2.1]
    exact ⟨s.1, s.2.1⟩
  · intro J P hp nonres
    refine wallet_list_iff J hp _ ?_ ?_ nonres
    · intro B hB
      have s := Classical.choose_spec (cover B hB.2.1)
      simp only [dif_pos hB.2.1]
      exact s.2.2 P hp
    · intro B hB c hc
      simp only [dif_pos hB.2.1] at hc
      have h := (Classical.choose_spec (cover B hB.2.1)).2.1 c hc
      omega

#print axioms wallet_cover
#print axioms transfer
#print axioms transfer_first_iff
#print axioms wallet_list_iff
#print axioms wallet_anton
end CollatzConjecture.AbstractListTransfer
