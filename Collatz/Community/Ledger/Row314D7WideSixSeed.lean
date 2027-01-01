import Collatz.Community.Ledger.Row314D7SafeHelperTwelve
import Collatz.Community.Ledger.Row314D7StraightHelper

/-! # Row 7: the Interior source `b`, its only Transition `s`, and `Safe` exactly (part lean-bc90fc71089d)

Notation: `b w = 117360281746 + 705277476864 w`, the source of `Row314D7StraightHelper`, and
`s w = 66015158482 + 396718580736 w`. On `w = 12 + 16 v`, `s` equals `Row314D7SafeHelperTwelve.c2 v`.

For every `w`:
* `transition_b`: every `Row314ConditionalInterior.Transition (b w) y` has `y = s w`. `step_b` shows the
  Transition exists: it uses source `p13824_10930` with parameter `29475 + 177147 w` and the first gate
  `⟨6249682, 2239488⟩` of its book. For every other registered source, either the ray `b` misses it or
  every receipt gate avoids `82 (mod 576)`. This is one `decide +kernel` pass per constructor.
* `no_transition_s`: no Transition leaves `s`.
* `safe_s_iff`: `Safe (s w) ↔ w % 16 = 12`. The index `229219300 + 1377495072 w` lies in an Interior
  cell only on `w ≡ 12 (mod 16)`. The converse direction is `Row314D7SafeHelperTwelve.safe`.
* `eligible_b`: `b ≡ 82 (mod 576)`, and its index is `≡ 10930 (mod 13824)`, a `Part0` cell.
* `safe_b_iff`: `Safe (b w) ↔ Splus (s w)`, by `Row314D7Kernel.safe_iff`. Equivalently
  (`safe_b_iff'`), `Safe (b w) ↔ w % 16 = 12 ∨ Shield (s w)`.

`Row314D7HelperNotSplus.not_splus` already shows the all-`w` helper `c` is never in `Splus`. -/

namespace CollatzConjecture.Row314D7WideSixSeed

open ThreeHeightSixGateCertificates (Form value Avoids)
open Row314TariffBottom (parent)
open Row314ConditionalInterior (Transition Registered)
open Row314FootInterior (Receipt)
open Row314TwoFamilyIndependentFootprints (Shield)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def b (w : ℕ) : ℕ := 117360281746+705277476864*w
def s (w : ℕ) : ℕ := 66015158482+396718580736*w
def hs (w : ℕ) : ℕ := 229219300+1377495072*w

theorem order (w : ℕ) : s w < b w ∧ b w < Row314D7StraightHelper.c w := by
  unfold s b Row314D7StraightHelper.c
  omega

theorem phases (w : ℕ) : b w % 576 = 82 ∧ s w % 576 = 82 ∧ b w % 9 = 1 ∧ s w % 9 = 1 := by
  unfold b s
  omega

theorem s_parent (w : ℕ) : s w = parent (hs w) := by
  show 66015158482+396718580736*w = 82+288*(229219300+1377495072*w)
  omega

/-- Per source: the ray `b` misses it, or each receipt avoids `82 (mod 576)` or is the gate to `s`. -/
def ClearB (f : Form) (rs : List Receipt) : Prop :=
  Avoids 117360281746 705277476864 f.slope (f.constant % f.slope) ∨
    ∀ r ∈ rs, Avoids r.gate.form.constant r.gate.form.slope 576 82 ∨
      (f.constant = 11110546 ∧ f.slope = 3981312 ∧
        r.gate.form.constant = 6249682 ∧ r.gate.form.slope = 2239488)

instance (f : Form) (rs : List Receipt) : Decidable (ClearB f rs) := by
  unfold ClearB
  infer_instance

def ClearS (f : Form) (rs : List Receipt) : Prop :=
  Avoids 66015158482 396718580736 f.slope (f.constant % f.slope) ∨
    ∀ r ∈ rs, Avoids r.gate.form.constant r.gate.form.slope 576 82

instance (f : Form) (rs : List Receipt) : Decidable (ClearS f rs) := by
  unfold ClearS
  infer_instance

theorem clearB {f : Form} {rs : List Receipt} (pair : Registered f rs) : ClearB f rs := by
  cases pair <;> decide +kernel

theorem clearS {f : Form} {rs : List Receipt} (pair : Registered f rs) : ClearS f rs := by
  cases pair <;> decide +kernel

theorem transition_b {w y : ℕ} (step : Transition (b w) y) : y = s w := by
  obtain ⟨yphase, f, rs, pair, r, mem, t, src, tgt⟩ := step
  have e1 : 117360281746+705277476864*w = f.constant+f.slope*t := src
  have e2 : y = r.gate.form.constant+r.gate.form.slope*t := tgt
  rcases clearB pair with miss | all
  · exact (avoids_at miss w (by rw [e1, Nat.add_mul_mod_self_left])).elim
  · rcases all r mem with av | ⟨fc, fs, rc, rsl⟩
    · exact (avoids_at av t (by rw [← e2]; exact yphase)).elim
    · rw [fc, fs] at e1
      rw [rc, rsl] at e2
      unfold s
      omega

theorem step_b (w : ℕ) : Transition (b w) (s w) := by
  refine ⟨(phases w).2.1, ⟨11110546,3981312⟩, _, .p13824_10930, ?_⟩
  delta Row314JointInterior.b13824_10930
  exact ⟨_, List.mem_cons.mpr (Or.inl rfl), 29475+177147*w,
    show 117360281746+705277476864*w = 11110546+3981312*(29475+177147*w) by omega,
    show 66015158482+396718580736*w = 6249682+2239488*(29475+177147*w) by omega⟩

theorem transition_b_iff (w y : ℕ) : Transition (b w) y ↔ y = s w :=
  ⟨transition_b, fun eq => eq ▸ step_b w⟩

theorem no_transition_s (w y : ℕ) : ¬ Transition (s w) y := by
  rintro ⟨yphase, f, rs, pair, r, mem, t, src, tgt⟩
  have e1 : 66015158482+396718580736*w = f.constant+f.slope*t := src
  have e2 : y = r.gate.form.constant+r.gate.form.slope*t := tgt
  rcases clearS pair with miss | all
  · exact avoids_at miss w (by rw [e1, Nat.add_mul_mod_self_left])
  · exact avoids_at (all r mem) t (by rw [← e2]; exact yphase)

theorem interior_s_iff (w : ℕ) : Row314JointInterior.Interior (hs w) → w % 16 = 12 := by
  intro hit
  by_contra off
  have e : hs w = 229219300+1377495072*w := rfl
  rcases hit with a|a|a
  · unfold Row314JointInterior.Part0 at a
    repeat' first | cases a | omega
  · unfold Row314JointInterior.Part1 at a
    repeat' first | cases a | omega
  · unfold Row314JointInterior.Part2 at a
    omega

theorem safe_s_iff (w : ℕ) : Row314D7Kernel.Safe (s w) ↔ w % 16 = 12 := by
  constructor
  · intro safe
    rw [s_parent] at safe
    exact interior_s_iff w (Row314D7Kernel.safe_inside safe)
  · intro twelve
    have eq : s w = Row314D7SafeHelperTwelve.c2 (w/16) := by
      unfold s Row314D7SafeHelperTwelve.c2
      omega
    rw [eq]
    exact Row314D7SafeHelperTwelve.safe _

theorem eligible_b (w : ℕ) : Row314D7Kernel.Eligible (b w) := by
  refine ⟨(phases w).1, fun h eq => ?_⟩
  have e : 117360281746+705277476864*w = 82+288*h := eq
  have r : h % 13824 = 10930 := by omega
  exact Or.inl (by unfold Row314JointInterior.Part0; omega)

theorem safe_b_iff (w : ℕ) : Row314D7Kernel.Safe (b w) ↔ Row314D7Kernel.Splus (s w) := by
  rw [Row314D7Kernel.safe_iff]
  constructor
  · rintro ⟨_, nexts⟩
    exact nexts _ (step_b w)
  · intro sp
    refine ⟨eligible_b w, fun y st => ?_⟩
    rw [transition_b st]
    exact sp

theorem safe_b_iff' (w : ℕ) : Row314D7Kernel.Safe (b w) ↔ w % 16 = 12 ∨ Shield (s w) := by
  rw [safe_b_iff]
  show Shield (s w) ∨ Row314D7Kernel.Safe (s w) ↔ _
  rw [safe_s_iff]
  exact or_comm

#print axioms transition_b_iff
#print axioms no_transition_s
#print axioms safe_s_iff
#print axioms safe_b_iff'
end CollatzConjecture.Row314D7WideSixSeed
