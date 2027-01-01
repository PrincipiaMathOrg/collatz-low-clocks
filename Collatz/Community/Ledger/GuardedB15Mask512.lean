import Collatz.Community.Ledger.CompFivePickNe143
import Collatz.Community.Ledger.GuardedB15PaidLines

/-!
# Guarded B15 at the original rank on 499 of 512 classes

Part lean-832a80dfbbc9 (n-604be2d3b9 by ryansandford; draft n-a8678ab03b).  With
`B t = 6582034 + 18874368 t` and `W = Row314CrossedFloorBatchCriterion.weight`: whenever
`t % 512` lies outside the 13-element mask
`{23, 58, 122, 156, 186, 234, 250, 314, 368, 378, 442, 490, 506}`, we get
`Supports W (B t) (W (B t))` and no `h` with `parent h = B t` is a
`Row314ResidualBuyerRank.Source`.

This sharpens `GuardedB15Paid.guarded_b15` (27/32, jtsonis) and reuses
`GuardedB15PaidLines`' split:
* Shield: the five `GuardedB15ShieldLines.ShieldLine` progressions lie in
  `t % 512 ∈ {23, 156}` or `t % 64 = 58`, all inside the mask.
* Mark: every listed `GuardedB15KeepLines.table` progression lies in the mask except the
  single one of owner node `143` (it sits at `t ≡ 119 mod 512`).  Node `143` is never the
  start of a used terminal here, because the selector never returns it
  (`CompFivePickNe143.pick_ne_143`: no selector tree has a leaf `143`).
-/

namespace CollatzConjecture.GuardedB15Mask512
open ThreeHeightSixGateCertificates (value)
open GuardedB15Owners (fams In)
open GuardedB15KeepLines (table)
open Row314CommonRank (parent)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 160000
set_option maxHeartbeats 100000000

/-- The 13 residues mod 512 left open. -/
def mask : List ℕ := [23, 58, 122, 156, 186, 234, 250, 314, 368, 378, 442, 490, 506]

/-- The Mark progressions of every owner family except node 143 (the one with `r = 29058`). -/
def MarkTail (t : ℕ) : Prop :=
  ∃ p ∈ table, p.1.2.2.1 ≠ 29058 ∧ ∃ e ∈ p.2, ∃ j,
    t = p.1.2.2.1 + p.1.2.2.2 * e.2.2 + p.1.2.2.2 * (e.2.1 / Nat.gcd p.1.2.1 e.2.1) * j

def tailOK : Bool := table.all fun p => p.1.2.2.1 == 29058 || p.2.all fun e =>
  decide ((p.1.2.2.1 + p.1.2.2.2 * e.2.2) % 512 ∈ mask) &&
  (p.1.2.2.2 * (e.2.1 / Nat.gcd p.1.2.1 e.2.1)) % 512 == 0

theorem tail_ok : tailOK = true := by decide +kernel

theorem markTail_mask {t : ℕ} (h : MarkTail t) : t % 512 ∈ mask := by
  obtain ⟨p, pm, pr, e, em, j, rfl⟩ := h
  have hp := List.all_eq_true.mp tail_ok p pm
  simp only [Bool.or_eq_true, beq_iff_eq, pr, false_or] at hp
  have he := List.all_eq_true.mp hp e em
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨hm, hs⟩ := he
  generalize p.1.2.2.1 + p.1.2.2.2 * e.2.2 = a at hm ⊢
  generalize p.1.2.2.2 * (e.2.1 / Nat.gcd p.1.2.1 e.2.1) = s at hs ⊢
  have d : 512 ∣ s * j := Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero hs) j
  have : (a + s * j) % 512 = a % 512 := by omega
  rw [this]; exact hm

theorem shield_mask {t : ℕ} (h : GuardedB15ShieldLines.ShieldLine t) : t % 512 ∈ mask := by
  obtain ⟨q, h | h | h | h | h⟩ := h <;> subst h <;> simp only [mask, List.mem_cons,
    List.not_mem_nil, or_false] <;> omega

theorem r_node : ∀ f ∈ fams, f.r = 29058 → f.node = 143 := by decide

/-- `GuardedB15KeepLines.avoid` for owners other than node 143. -/
theorem avoid_tail {x w i u t : ℕ} {cl : Row314EnvelopePaths.Claim}
    (ok : GuardedB15KeepLines.safe x w = true) (hin : In i u t) (hi : i ≠ 143)
    (hc : Row314CompFiveData.header i = some cl) (good : ¬ MarkTail t) :
    value cl.form u % w ≠ x % w := by
  obtain ⟨f, fmem, node, k, hu, ht⟩ := hin
  have ok1 := List.all_eq_true.mp GuardedB15Keep.hdr_ok f fmem
  rw [node, hc] at ok1
  simp only [List.any_eq_true, beq_iff_eq] at ok1
  obtain ⟨o, omem, oe⟩ := ok1
  have hr : f.r ≠ 29058 := fun e => hi (node ▸ r_node f fmem e)
  rw [← GuardedB15KeepLines.table_owners] at omem
  obtain ⟨p, pmem, rfl⟩ := List.mem_map.mp omem
  have po := List.all_eq_true.mp ok p pmem
  simp only [GuardedB15KeepLines.ownSafe, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at po
  have hv : value cl.form u = p.1.1 + p.1.2.1 * k := by
    rw [oe, hu]; simp only [value]; ring
  have htk : t = p.1.2.2.1 + p.1.2.2.2 * k := by rw [oe, ht]
  have pr : p.1.2.2.1 ≠ 29058 := by rw [oe]; exact hr
  rw [hv]
  rcases po with miss | ⟨e, emem, ⟨⟨⟨⟨ew, ex⟩, wpos⟩, lt⟩, e0⟩⟩
  · exact GuardedB15Keep.of_off miss k
  intro hit
  obtain ⟨j, hj⟩ := GuardedB15KeepLines.lift_class wpos hit e0 lt
  exact good ⟨p, pmem, pr, e, emem, j, by rw [htk, hj, ew]; ring⟩

/-- **Mark half off node 143.** -/
theorem not_keep_tail {i u t : ℕ} {cl : Row314EnvelopePaths.Claim} (hin : In i u t)
    (hi : i ≠ 143) (hc : Row314CompFiveData.header i = some cl) (good : ¬ MarkTail t) :
    ¬ Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors (fun _ => False)
      (value cl.form u) := by
  intro k
  rcases GuardedB15Keep.cong_of_keep k with ⟨gs, book, g, mem, e⟩ | ⟨gs, book, g, mem, e⟩ |
      ⟨rs, book, r, mem, e⟩ | e | e
  · exact avoid_tail (List.all_eq_true.mp (GuardedB15KeepLines.foot_safe gs book) g mem) hin hi hc good e
  · exact avoid_tail (List.all_eq_true.mp (GuardedB15KeepLines.cheap_safe gs book) g mem) hin hi hc good e
  · exact avoid_tail (List.all_eq_true.mp (GuardedB15KeepLines.interior_safe rs book) r mem) hin hi hc good e
  · exact avoid_tail GuardedB15KeepLines.image_safe.1 hin hi hc good e
  · exact avoid_tail GuardedB15KeepLines.image_safe.2 hin hi hc good e

set_option maxHeartbeats 4000000 in
theorem no_callback (t h : ℕ) (hp : parent h = 6582034 + 18874368*t)
    (hmask : t % 512 ∉ mask) : ¬ Callback h := by
  intro cb
  have hp' : 82 + 288*h = 6582034 + 18874368*t := hp
  rcases cb with ⟨res, _⟩ | disc
  · rcases res.1 with ⟨_, held⟩ | ⟨five, _⟩
    · have held' : Row314TwoFamilyIndependentFootprints.Shield (6582034 + 18874368*t) := by
        rw [← hp]; exact held
      exact GuardedB15ShieldLines.no_shield_lines t (fun s => hmask (shield_mask s)) held'
    · omega
  · obtain ⟨_, h', _, res', five', term, _⟩ := disc
    obtain ⟨z, pk, used, _⟩ := term
    have hi : z.index ≠ 143 := CompFivePickNe143.pick_ne_143 _ z pk
    obtain ⟨z', pk', hz, hv, _⟩ := Row314CompFiveLocate.pick_spec (h'/8)
    rw [pk] at pk'
    cases pk'
    rcases res'.1 with ⟨ev, _⟩ | ⟨_, keep⟩
    · omega
    have pv : parent h' = ThreeHeightSixGateCertificates.value z.claim.form z.parameter := by
      show 82 + 288*h' = _
      rw [hv]; omega
    have used' : Row314CompFiveGraph.Used z.index z.parameter (6582034 + 18874368*t) := by
      rw [← hp]; exact used
    have keep' : Row314TwoFamilyIndependentPointed.Keep
        (ThreeHeightSixGateCertificates.value z.claim.form z.parameter) := by
      rw [← pv]; exact keep
    exact not_keep_tail (GuardedB15OwnersGraph.owners used') hi hz
      (fun m => hmask (markTail_mask m)) keep'

/-- **Guarded B15, 499/512.** For `t % 512` outside the 13-element mask, the original
callback holds at `B t = 6582034 + 18874368 t` and no buyer over `B t` is a residual Source. -/
theorem guarded_b15_512 (t : ℕ)
    (hmask : t % 512 ∉ [23, 58, 122, 156, 186, 234, 250, 314, 368, 378, 442, 490, 506]) :
    Row314CertifiedBudgetRank.Supports Row314CrossedFloorBatchCriterion.weight
        (6582034 + 18874368*t) (Row314CrossedFloorBatchCriterion.weight (6582034 + 18874368*t)) ∧
      ∀ h, parent h = 6582034 + 18874368*t → ¬ Row314ResidualBuyerRank.Source h := by
  refine ⟨?_, fun h hp src => no_callback t h hp hmask src.callback⟩
  intro P inv below
  by_contra bad
  have act : Row314CriticalTransfer.Active Row314CriticalOriginal.old (6582034 + 18874368*t) :=
    ⟨⟨by omega, by omega⟩, P, inv, fun c c0 c9 lt => below c c0 c9 lt, bad⟩
  obtain ⟨h, eq, _, cb, _⟩ := Row314CriticalOriginal.critical act
  exact no_callback t h eq.symm hmask cb

/-- The mask has 13 residues, so 499 of the 512 classes are paid. -/
theorem mask_card : mask.length = 13 ∧ mask.Nodup ∧ ∀ r ∈ mask, r < 512 := by decide

#print axioms guarded_b15_512
end CollatzConjecture.GuardedB15Mask512
