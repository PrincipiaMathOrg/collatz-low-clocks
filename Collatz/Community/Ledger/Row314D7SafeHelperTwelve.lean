import Collatz.Community.Ledger.Row314D7Pairs

/-! # Row 7: the Safe helper `c2` buys the caller on `w ≡ 12 (mod 16)` (part lean-ae3ae14c1d79)

Notation, for `v : ℕ` and `w = 12 + 16 v`, with `t w = 63600213 + 382205952 w` from `Row314D7Pencil`:
- `Dv v = D 7 (t w) = 1157086625739922 + 1521681143169024 v`, the row-7 helper `D`;
- `c2 v = 4826638127314 + 6347497291776 v`;
- the caller is `parent (Row314D7Pencil.h w) = B 7 (t w) = 87767163315383698 + 115422332637413376 v`.

Results:
* `contacts`: `T^31 D = T^12 c2` and `T^31 (9D-1) = T^12 (9c2-1)`. These are affine endpoint identities.
* `eligible`: `c2 ≡ 82 (mod 576)`, and its index is `≡ 34660 (mod 41472)`, a `Part1` Interior cell.
* `no_transition`: no `Row314ConditionalInterior.Transition` leaves `c2`. For each `Registered f rs`,
  either the ray `c2` misses `f`, or every receipt gate avoids `82 (mod 576)`. This is one
  `decide +kernel` pass per constructor.
* `safe`: `Row314D7Kernel.Safe c2`, by `safe_iff`. `live`: `ThreeRow224Price.Live c2`.
* `cheaper`: `V L c2 = 2^30 c2 < 2^30 B7 = V L B7`. Here `c2` is Safe, and `B7` is Shield by `Row314D7Pencil.held`.
* `path`: the comparison `D ~ 9D-1` is a `Row314D7Cost.Path` at budget `V L B7`, through `c2`.
* `funded`: if every comparison below `V L B7` holds, then `P D ↔ P (9D-1)`.
* `bought`/`pay`: through `Row314D7Pencil.bought_iff`, the whole row-7 caller is `Bought` at `U L`,
  and `Goal (U L) P` holds on all of `w ≡ 12 (mod 16)`. -/

namespace CollatzConjecture.Row314D7SafeHelperTwelve

open Function
open ThreeHeightSixGateCertificates (Form value upper endpoint Avoids)
open Row314TariffBottom (parent Goal)
open Row314D7Unified (U V Bought)
open Row314D7Cost (Path)
open ThreeLowPairRank (Q)
open TwoHelperBook (D)
open private endpoint_value upper_value avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def c2 (v : ℕ) : ℕ := 4826638127314+6347497291776*v
def Dv (v : ℕ) : ℕ := 1157086625739922+1521681143169024*v

def cForm : Form := ⟨4826638127314, 6347497291776⟩
def DForm : Form := ⟨1157086625739922, 1521681143169024⟩

private theorem c_val (v : ℕ) : c2 v = value cForm v := rfl
private theorem D_val (v : ℕ) : Dv v = value DForm v := rfl

theorem D_eq (v : ℕ) : D 7 (Row314D7Pencil.t (12+16*v)) = Dv v := by
  change 161938+248832*(63600213+382205952*(12+16*v)) = 1157086625739922+1521681143169024*v
  omega

theorem caller_eq (v : ℕ) :
    parent (Row314D7Pencil.h (12+16*v)) = 87767163315383698+115422332637413376*v := by
  rw [Row314D7Pencil.buyer]
  change 12283282+18874368*(63600213+382205952*(12+16*v)) = _
  omega

theorem contacts (v : ℕ) :
    shortcutStep^[31] (Dv v) = shortcutStep^[12] (c2 v) ∧
      shortcutStep^[31] (9*Dv v-1) = shortcutStep^[12] (9*c2 v-1) := by
  have lo : endpoint DForm 31 = endpoint cForm 12 := by decide +kernel
  have hi : endpoint (upper DForm) 31 = endpoint (upper cForm) 12 := by decide +kernel
  constructor
  · rw [c_val, D_val, endpoint_value DForm 31 v (by decide +kernel), lo,
      endpoint_value cForm 12 v (by decide +kernel)]
  · rw [c_val, D_val, ← upper_value DForm v (by decide), ← upper_value cForm v (by decide),
      endpoint_value (upper DForm) 31 v (by decide +kernel), hi,
      endpoint_value (upper cForm) 12 v (by decide +kernel)]

theorem phase (v : ℕ) : c2 v % 576 = 82 := by
  unfold c2
  omega

theorem eligible (v : ℕ) : Row314D7Kernel.Eligible (c2 v) := by
  refine ⟨phase v, fun h eq => ?_⟩
  have e : 4826638127314+6347497291776*v = 82+288*h := eq
  have r : h % 41472 = 34660 := by omega
  refine Or.inr (Or.inl ?_)
  unfold Row314JointInterior.Part1
  iterate 28 right
  left
  exact r

/-- Either the ray `c2` misses the source form, or no receipt gate is ever `≡ 82 (mod 576)`. -/
def Clear (f : Form) (rs : List Row314FootInterior.Receipt) : Prop :=
  Avoids 4826638127314 6347497291776 f.slope (f.constant % f.slope) ∨
    ∀ r ∈ rs, Avoids r.gate.form.constant r.gate.form.slope 576 82

instance (f : Form) (rs : List Row314FootInterior.Receipt) : Decidable (Clear f rs) := by
  unfold Clear
  infer_instance

theorem registered_clear {f : Form} {rs : List Row314FootInterior.Receipt}
    (pair : Row314ConditionalInterior.Registered f rs) : Clear f rs := by
  cases pair <;> decide +kernel

theorem no_transition (v y : ℕ) : ¬ Row314ConditionalInterior.Transition (c2 v) y := by
  rintro ⟨yphase, f, rs, pair, r, mem, t, src, tgt⟩
  rcases registered_clear pair with miss | all
  · apply avoids_at miss v
    have e : 4826638127314+6347497291776*v = f.constant+f.slope*t := src
    rw [e, Nat.add_mul_mod_self_left]
  · apply avoids_at (all r mem) t
    have e : y = r.gate.form.constant+r.gate.form.slope*t := tgt
    rw [← e]
    exact yphase

theorem safe (v : ℕ) : Row314D7Kernel.Safe (c2 v) :=
  Row314D7Kernel.safe_iff.mpr ⟨eligible v, fun y step => (no_transition v y step).elim⟩

theorem live (v : ℕ) : ThreeRow224Price.Live (c2 v) := by
  have eq : c2 v = 82+576*(c2 v/576) := by have := phase v; omega
  rw [eq]
  exact Original54HeightOneRank.live _

theorem cheaper (L v : ℕ) : V L (c2 v) < V L (parent (Row314D7Pencil.h (12+16*v))) := by
  have held := Row314D7Pencil.held (12+16*v)
  have pb : parent (Row314D7Pencil.h (12+16*v)) % 576 = 82 := by rw [caller_eq]; omega
  have lt : c2 v < parent (Row314D7Pencil.h (12+16*v)) := by rw [caller_eq]; unfold c2; omega
  change Row314ShieldFloorDiscount.weight Row314D7Kernel.Safe L (c2 v) <
    Row314ShieldFloorDiscount.weight Row314D7Kernel.Safe L (parent (Row314D7Pencil.h (12+16*v)))
  rw [Row314ShieldFloorDiscount.one_weight L (phase v) (Or.inr (safe v)),
    Row314ShieldFloorDiscount.one_weight L pb (Or.inl held)]
  exact Nat.mul_lt_mul_of_pos_left lt (by decide)

theorem run_path {W : ℕ → ℕ} {k : ℕ} (x n : ℕ) : Path W k x (shortcutStep^[n] x) := by
  induction n with
  | zero => exact .refl x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact .trans _ _ _ ih (.rel _ _ (Or.inl rfl))

theorem path (L v : ℕ) :
    Path (V L) (V L (parent (Row314D7Pencil.h (12+16*v)))) (Dv v) (9*Dv v-1) := by
  obtain ⟨lo, hi⟩ := contacts v
  have a := run_path (W := V L) (k := V L (parent (Row314D7Pencil.h (12+16*v)))) (Dv v) 31
  have b := run_path (W := V L) (k := V L (parent (Row314D7Pencil.h (12+16*v)))) (c2 v) 12
  have d := run_path (W := V L) (k := V L (parent (Row314D7Pencil.h (12+16*v)))) (9*c2 v-1) 12
  have e := run_path (W := V L) (k := V L (parent (Row314D7Pencil.h (12+16*v)))) (9*Dv v-1) 31
  have cmp : Path (V L) (V L (parent (Row314D7Pencil.h (12+16*v)))) (c2 v) (9*c2 v-1) :=
    .rel _ _ (Or.inr ⟨by unfold c2; omega, by unfold c2; omega, cheaper L v, rfl⟩)
  rw [lo] at a
  rw [hi] at e
  exact .trans _ _ _ a (.trans _ _ _ (.symm _ _ b) (.trans _ _ _ cmp (.trans _ _ _ d (.symm _ _ e))))

/-- The `D` comparison is funded by any invariant that is paid below the caller's weight. -/
theorem funded {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L v : ℕ)
    (paid : ∀ c, 0<c → c%9=1 → V L c < V L (parent (Row314D7Pencil.h (12+16*v))) → Q P c) :
    P (Dv v) ↔ P (9*Dv v-1) :=
  Row314D7Cost.labels inv paid (path L v)

/-- The row-7 caller is bought at `U L` on the whole class `w ≡ 12 (mod 16)`. -/
theorem bought (L v : ℕ) : Bought L (Row314D7Pencil.h (12+16*v)) := by
  apply (Row314D7Pencil.bought_iff L (12+16*v)).mpr
  rw [D_eq]
  exact path L v

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L v : ℕ) :
    Goal (U L) P (Row314D7Pencil.h (12+16*v)) :=
  Row314D7Pencil.pay inv L (12+16*v) (by rw [D_eq]; exact path L v)

#print axioms contacts
#print axioms safe
#print axioms cheaper
#print axioms funded
#print axioms bought
#print axioms pay
end CollatzConjecture.Row314D7SafeHelperTwelve
