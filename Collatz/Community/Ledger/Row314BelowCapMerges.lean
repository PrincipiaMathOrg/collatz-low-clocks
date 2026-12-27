import Collatz.Community.Ledger.Row314BelowCapTrie
import Collatz.Community.Ledger.Row314UsedRayList

/-! Merge certificates for Row314BelowCapFive: the 29 certified pairs have equal terminal sets below every common target. -/

namespace CollatzConjecture.Row314BelowCapFive

open ThreeHeightSixGateCertificates (Form value)
open Row314CompFiveGraph (Used)
open Row314UsedRayList (raysAt used_iff)

/-! ### Merge certificates: equal terminal sets below the common target -/

/-- `f` is a ray of the leaf with form `F`; at a target `c = value F v` its value is
`(f.slope*c + key F f) / F.slope`. -/
def key (F f : Form) : ℤ := (f.constant : ℤ)*F.slope - (f.slope : ℤ)*F.constant

/-- Every ray of `rx` is either never below the target (`c ≥ lo`) or matched by a ray of
`ry` with the same affine dependence on the target. -/
def side (rx : List Form) (F : Form) (ry : List Form) (G : Form) (lo : ℕ) : Bool :=
  rx.all fun f =>
    decide (F.slope ≤ f.slope ∧ 0 ≤ ((f.slope : ℤ)-F.slope)*lo + key F f) ||
    ry.any fun g => decide ((f.slope : ℤ)*G.slope = (g.slope : ℤ)*F.slope ∧
      key F f*G.slope = key G g*F.slope)

theorem scaled (F f : Form) (v : ℕ) :
    (F.slope : ℤ)*(value f v) = (f.slope : ℤ)*(value F v) + key F f := by
  unfold key value; push_cast; ring

theorem side_sound {rx ry : List Form} {F G : Form} {lo : ℕ} (ok : side rx F ry G lo = true)
    (pF : 0 < F.slope) (pG : 0 < G.slope) {v v' : ℕ} (meet : value F v = value G v')
    (above : lo ≤ value F v) {f : Form} (mem : f ∈ rx) (lt : value f v < value F v) :
    ∃ g ∈ ry, value g v' = value f v := by
  have hf := List.all_eq_true.mp ok f mem
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hf
  rcases hf with ⟨steep, nonneg⟩ | ⟨g, gm, slope, shift⟩
  · exfalso
    have e := scaled F f v
    have s : (F.slope : ℤ) ≤ f.slope := by exact_mod_cast steep
    have lo' : (lo : ℤ) ≤ value F v := by exact_mod_cast above
    have lt' : (value f v : ℤ) < value F v := by exact_mod_cast lt
    have pF' : (0 : ℤ) < F.slope := by exact_mod_cast pF
    nlinarith
  · refine ⟨g, gm, ?_⟩
    have e1 := scaled F f v
    have e2 := scaled G g v'
    have m : (value F v : ℤ) = value G v' := by exact_mod_cast meet
    have pF' : (0 : ℤ) < F.slope := by exact_mod_cast pF
    have pG' : (0 : ℤ) < G.slope := by exact_mod_cast pG
    have prod : ((F.slope : ℤ)*G.slope)*value g v' = ((F.slope : ℤ)*G.slope)*value f v := by
      calc ((F.slope : ℤ)*G.slope)*value g v'
          = F.slope*((G.slope : ℤ)*value g v') := by ring
        _ = F.slope*((g.slope : ℤ)*value G v' + key G g) := by rw [e2]
        _ = (g.slope*F.slope : ℤ)*value F v + key G g*F.slope := by rw [m]; ring
        _ = (f.slope*G.slope : ℤ)*value F v + key F f*G.slope := by rw [← slope, ← shift]
        _ = G.slope*((f.slope : ℤ)*value F v + key F f) := by ring
        _ = G.slope*((F.slope : ℤ)*value f v) := by rw [e1]
        _ = ((F.slope : ℤ)*G.slope)*value f v := by ring
    have ne : ((F.slope : ℤ)*G.slope) ≠ 0 := by positivity
    exact_mod_cast mul_left_cancel₀ ne prod

def mergeCert (k : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let F : Form := ⟨k.2.1, k.2.2.1⟩
  let G : Form := ⟨k.2.2.2.2.1, k.2.2.2.2.2⟩
  let lo := max F.constant G.constant
  decide (0 < F.slope ∧ 0 < G.slope) &&
  side (raysAt (k.1+1) k.1) F (raysAt (k.2.2.2.1+1) k.2.2.2.1) G lo &&
  side (raysAt (k.2.2.2.1+1) k.2.2.2.1) G (raysAt (k.1+1) k.1) F lo

/-- A certified merge: at every common target `c`, the two leaves have the same
terminals below `c`. -/
theorem merge_below {j a s j' a' s' : ℕ} (ok : mergeCert (j, a, s, j', a', s') = true)
    {v v' c : ℕ} (hc : c = value ⟨a, s⟩ v) (hc' : c = value ⟨a', s'⟩ v') :
    ∀ w < c, Used j v w ↔ Used j' v' w := by
  simp only [mergeCert, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pF, pG⟩, one⟩, two⟩ := ok
  have meet : value ⟨a, s⟩ v = value ⟨a', s'⟩ v' := hc.symm.trans hc'
  have loF : max a a' ≤ value ⟨a, s⟩ v := by
    apply max_le
    · simp only [value]; omega
    · rw [meet]; simp only [value]; omega
  have loG : max a' a ≤ value ⟨a', s'⟩ v' := by rw [← meet, max_comm]; exact loF
  intro w lt
  rw [hc] at lt
  constructor
  · intro hit
    obtain ⟨f, mem, rfl⟩ := used_iff.mp hit
    obtain ⟨g, gm, eq⟩ := side_sound one pF pG meet loF mem lt
    exact used_iff.mpr ⟨g, gm, eq.symm⟩
  · intro hit
    obtain ⟨g, mem, rfl⟩ := used_iff.mp hit
    rw [max_comm] at two
    have lt' : value g v' < value ⟨a', s'⟩ v' := by rw [← meet]; exact lt
    obtain ⟨f, fm, eq⟩ := side_sound two pG pF meet.symm loG mem lt'
    exact used_iff.mpr ⟨f, fm, eq.symm⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem merges_ok : mergeKeys.all mergeCert = true := by decide +kernel

theorem merge_of_contains {k : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (h : mergeKeys.contains k = true) :
    mergeCert k = true :=
  List.all_eq_true.mp merges_ok k (List.contains_iff_mem.mp h)

#print axioms merge_below
#print axioms merges_ok

end CollatzConjecture.Row314BelowCapFive
