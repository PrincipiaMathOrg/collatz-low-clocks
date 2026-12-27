import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Merge-survivor arm labels on the `B(s)` line
(part `lean-d2615655272c`, triage `n-0b16f3c3b0`, building on
jackrichardson `n-444b5f959d`).

For `B(s) = 178487402196754 + 190210142896128 * s`, a class
`s < 2^d` is merged when the two arms `B(s)` and `9 * B(s) - 1`
meet at some clock `t ≤ 30 + d` with odd-count difference `2`;
otherwise it is a survivor.  The arm label is the endpoint at
clock `30 + d` reduced mod `2^30`, together with the odd count.

Proved here: the survivor predicate is exactly the negation of
the merged existential; dyadic transport over the first `30`
steps (the slope is `2^30 * 3^11`, so the first-30 parity word is
constant in `s`) giving the after-30 states
`88341090373 + 3^23 * s` and `3 * (88341090373 + 3^23 * s) - 1`;
the label decomposition over the remaining `d` steps; the key
encoding `endpoint * 64 + odd` is injective for `d ≤ 33`; the
arm list has length `2 * survivorCount d` and is nodup; and the
packing consequence: under the explicit finite-census inputs
(survivor count and pairwise-distinct labels, exact in
`n-444b5f959d` for `d = 12, 16, 20`), the key list is nodup of
length `2 * R_d`, and any exact-state ticket assignment through
which the label factors is injective on survivor arms, so its
image has `2 * R_d` distinct tickets.

Explicit remaining inputs, not proved here: the finite census
itself (survivor counts `R_12 = 3241`, `R_16 = 50033`,
`R_20 = 779725` and pairwise label distinctness at those depths;
a kernel `decide` census OOM-killed locally, so it enters as a
hypothesis, not a kernel check), general-`d` label injectivity,
identification of ticket assignments with landed Merge-replay
certificates, and transfer to other rays.  No callback is
discharged by this file.
-/

namespace MergeSurvivorArmLabels

/-- Shortcut Collatz step. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- `run n x = (endpoint after n steps, odd count over those steps)`. -/
def run : Nat → Nat → Nat × Nat
  | 0, x => (x, 0)
  | n + 1, x => let r := run n (T x); (r.1, r.2 + x % 2)

theorem run_succ (n x : Nat) :
    run (n + 1) x = ((run n (T x)).1, x % 2 + (run n (T x)).2) := by
  simp [run, Nat.add_comm]

theorem run_odd_le (n x : Nat) : (run n x).2 ≤ n := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih =>
      rw [run_succ]
      have h1 : x % 2 < 2 := Nat.mod_lt x (by norm_num)
      have h2 := ih (T x)
      omega

theorem run_add (m n x : Nat) :
    run (m + n) x =
      ((run n (run m x).1).1, (run m x).2 + (run n (run m x).1).2) := by
  induction m generalizing x with
  | zero => simp [run]
  | succ m ih =>
      rw [show m + 1 + n = (m + n) + 1 from by omega, run_succ, ih (T x)]
      simp [run_succ]
      omega

/-- Dyadic transport: shifting the input by `2^n * u` keeps the
length-`n` parity word (hence the odd count) and shifts the
endpoint by `3 ^ oddCount * u`. -/
theorem run_transport (n x u : Nat) :
    run n (x + 2 ^ n * u) =
      ((run n x).1 + 3 ^ (run n x).2 * u, (run n x).2) := by
  induction n generalizing x u with
  | zero => simp [run]
  | succ n ih =>
      have hshift : 2 ^ (n + 1) * u = 2 * (2 ^ n * u) := by
        rw [pow_succ]; ring
      have hpar : (x + 2 ^ (n + 1) * u) % 2 = x % 2 := by
        rw [hshift]; omega
      have hstep : T (x + 2 ^ (n + 1) * u) =
          T x + 2 ^ n * (3 ^ (x % 2) * u) := by
        unfold T
        rw [hpar, hshift]
        split_ifs with hx
        · rw [hx]
          simp
          omega
        · have hx1 : x % 2 = 1 := by omega
          rw [hx1]
          simp only [pow_one]
          have h3 : 2 ^ n * (3 * u) = 3 * (2 ^ n * u) := by ring
          rw [h3]
          omega
      rw [run_succ, run_succ, hstep, ih (T x) (3 ^ (x % 2) * u), hpar]
      congr 1
      show (run n (T x)).1 + 3 ^ (run n (T x)).2 * (3 ^ (x % 2) * u) =
        (run n (T x)).1 + 3 ^ (x % 2 + (run n (T x)).2) * u
      rw [← mul_assoc, ← pow_add, Nat.add_comm ((run n (T x)).2) (x % 2)]

/-- The buyer line.  Slope `190210142896128 = 2^30 * 3^11`. -/
def B (s : Nat) : Nat := 178487402196754 + 190210142896128 * s

theorem B_slope : 190210142896128 = 2 ^ 30 * 3 ^ 11 := by norm_num

theorem run30_lower (s : Nat) :
    run 30 (B s) = (88341090373 + 3 ^ 23 * s, 12) := by
  have hB : B s = B 0 + 2 ^ 30 * (3 ^ 11 * s) := by
    unfold B
    rw [B_slope]
    ring
  have hbase : run 30 (B 0) = (88341090373, 12) := by decide
  rw [hB, run_transport, hbase]
  congr 1
  congr 1
  rw [← mul_assoc, ← pow_add]

theorem run30_upper (s : Nat) :
    run 30 (9 * B s - 1) = (265023271118 + 3 ^ 24 * s, 11) := by
  have hB : 9 * B s - 1 = (9 * B 0 - 1) + 2 ^ 30 * (3 ^ 13 * s) := by
    unfold B
    rw [B_slope]
    have h : 9 * (178487402196754 + 2 ^ 30 * 3 ^ 11 * s) - 1 =
        (9 * 178487402196754 - 1) + 2 ^ 30 * (3 ^ 13 * s) := by
      ring_nf
      omega
    simpa using h
  have hbase : run 30 (9 * B 0 - 1) = (265023271118, 11) := by decide
  rw [hB, run_transport, hbase]
  congr 1
  congr 1
  rw [← mul_assoc, ← pow_add]

/-- After-30 upper state is `3 * lower - 1` (the pivot relation). -/
theorem run30_pivot (s : Nat) :
    (run 30 (9 * B s - 1)).1 = 3 * (run 30 (B s)).1 - 1 := by
  rw [run30_lower, run30_upper]
  simp
  ring_nf
  omega

/-- Arm value: `false` is the lower arm `B s`, `true` the upper
arm `9 * B s - 1`. -/
def armVal (arm : Bool) (s : Nat) : Nat :=
  if arm then 9 * B s - 1 else B s

/-- Arm label at depth `d`: endpoint at clock `30 + d` mod `2^30`,
with the total odd count. -/
def label (d : Nat) (arm : Bool) (s : Nat) : Nat × Nat :=
  let r := run (30 + d) (armVal arm s)
  (r.1 % 2 ^ 30, r.2)

theorem label_odd_le (d : Nat) (arm : Bool) (s : Nat) :
    (label d arm s).2 ≤ 30 + d :=
  run_odd_le (30 + d) (armVal arm s)

/-- Label decomposition over the remaining `d` steps after the
constant first-30 word. -/
theorem label_lower (d s : Nat) :
    label d false s =
      ((run d (88341090373 + 3 ^ 23 * s)).1 % 2 ^ 30,
        12 + (run d (88341090373 + 3 ^ 23 * s)).2) := by
  unfold label armVal
  simp only [Bool.false_eq_true, ite_false]
  rw [run_add 30 d (B s), run30_lower]

theorem label_upper (d s : Nat) :
    label d true s =
      ((run d (265023271118 + 3 ^ 24 * s)).1 % 2 ^ 30,
        11 + (run d (265023271118 + 3 ^ 24 * s)).2) := by
  unfold label armVal
  simp only [ite_true]
  rw [run_add 30 d (9 * B s - 1), run30_upper]

/-- Key encoding of a label; injective while the odd count is
below `64`. -/
def keyOf (l : Nat × Nat) : Nat := l.1 * 64 + l.2

theorem keyOf_injective {a b : Nat × Nat} (ha : a.2 < 64)
    (hb : b.2 < 64) (h : keyOf a = keyOf b) : a = b := by
  unfold keyOf at h
  have h1 : a.1 = b.1 := by omega
  have h2 : a.2 = b.2 := by omega
  exact Prod.ext h1 h2

def key (d : Nat) (arm : Bool) (s : Nat) : Nat := keyOf (label d arm s)

/-- Merged check over a fuel bound, tracking both arms and their
odd counts. -/
def mergedAux : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, x, y, ox, oy => decide (x = y ∧ ox = oy + 2)
  | n + 1, x, y, ox, oy =>
      decide (x = y ∧ ox = oy + 2) ||
      mergedAux n (T x) (T y) (ox + x % 2) (oy + y % 2)

theorem mergedAux_iff (fuel x y ox oy : Nat) :
    mergedAux fuel x y ox oy = true ↔
      ∃ t ≤ fuel, (run t x).1 = (run t y).1 ∧
        ox + (run t x).2 = oy + (run t y).2 + 2 := by
  induction fuel generalizing x y ox oy with
  | zero =>
      simp [mergedAux, run]
  | succ fuel ih =>
      rw [mergedAux, Bool.or_eq_true, ih]
      constructor
      · rintro (h | ⟨t, ht, h1, h2⟩)
        · have h' := of_decide_eq_true h
          exact ⟨0, Nat.zero_le _, by simpa [run] using h'.1,
            by have h2 := h'.2; simp [run]; omega⟩
        · refine ⟨t + 1, by omega, ?_, ?_⟩
          · rw [run_succ, run_succ]; exact h1
          · rw [run_succ, run_succ]; simp; omega
      · rintro ⟨t, ht, h1, h2⟩
        match t with
        | 0 =>
            left
            exact decide_eq_true_eq.mpr ⟨by simpa [run] using h1, by simpa [run] using h2⟩
        | t + 1 =>
            right
            refine ⟨t, by omega, ?_, ?_⟩
            · rw [run_succ, run_succ] at h1; exact h1
            · rw [run_succ, run_succ] at h2; simp at h2; omega

/-- Survivor predicate at depth `d` (representative semantics). -/
def survivorBool (d s : Nat) : Bool :=
  !mergedAux (30 + d) (B s) (9 * B s - 1) 0 0

theorem survivorBool_iff (d s : Nat) :
    survivorBool d s = true ↔
      ¬ ∃ t ≤ 30 + d, (run t (B s)).1 = (run t (9 * B s - 1)).1 ∧
        (run t (B s)).2 = (run t (9 * B s - 1)).2 + 2 := by
  unfold survivorBool
  constructor
  · intro h hex
    have hex' : ∃ t ≤ 30 + d, (run t (B s)).1 = (run t (9 * B s - 1)).1 ∧
        0 + (run t (B s)).2 = 0 + (run t (9 * B s - 1)).2 + 2 := by
      simpa using hex
    rw [← mergedAux_iff] at hex'
    simp [hex'] at h
  · intro h
    by_cases hm : mergedAux (30 + d) (B s) (9 * B s - 1) 0 0 = true
    · exfalso
      have hex := (mergedAux_iff (30 + d) (B s) (9 * B s - 1) 0 0).mp hm
      exact h (by simpa using hex)
    · simp [hm]

/-- Survivor count `R_d`. -/
def survivorCount (d : Nat) : Nat :=
  ((List.range (2 ^ d)).filter (survivorBool d)).length

/-- Survivor arms as `(arm, s)` pairs. -/
def arms (d : Nat) : List (Bool × Nat) :=
  ((List.range (2 ^ d)).filter (survivorBool d)).flatMap
    fun s => [(false, s), (true, s)]

theorem arms_length (d : Nat) :
    (arms d).length = 2 * survivorCount d := by
  unfold arms survivorCount
  induction (List.range (2 ^ d)).filter (survivorBool d) with
  | nil => rfl
  | cons a l ih => simp [ih]; omega

theorem mem_flatMap_pairs {l : List Nat} {p : Bool × Nat} :
    p ∈ l.flatMap (fun s => [(false, s), (true, s)]) ↔ p.2 ∈ l := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.flatMap_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, ih]
      constructor
      · rintro ((rfl | rfl) | h)
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr h
      · rintro (h | h)
        · cases p with
          | mk arm s =>
              cases arm <;> simp only [Prod.mk.injEq, Bool.false_eq_true,
              Bool.true_eq_false, false_and, true_and, false_or,
              or_false] <;> exact Or.inl h
        · exact Or.inr h

theorem arms_nodup (d : Nat) : (arms d).Nodup := by
  unfold arms
  have hbase : ((List.range (2 ^ d)).filter (survivorBool d)).Nodup :=
    List.nodup_range.filter _
  revert hbase
  induction (List.range (2 ^ d)).filter (survivorBool d) with
  | nil => intro _; exact List.nodup_nil
  | cons a l ih =>
      intro hbase
      simp only [List.nodup_cons] at hbase
      obtain ⟨ha, hl⟩ := hbase
      rw [List.flatMap_cons]
      simp only [List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, Prod.mk.injEq, Bool.false_eq_true, false_and,
        mem_flatMap_pairs]
      refine ⟨?_, ha, ih hl⟩
      rintro (h | h)
      · exact h.elim
      · exact ha h

theorem mem_arms {d : Nat} {arm : Bool} {s : Nat} :
    (arm, s) ∈ arms d ↔ s < 2 ^ d ∧ survivorBool d s = true := by
  unfold arms
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨b, ⟨hb, hsurv⟩, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact ⟨hb, hsurv⟩
    · exact ⟨hb, hsurv⟩
  · rintro ⟨hs, hsurv⟩
    exact ⟨s, ⟨hs, hsurv⟩, by cases arm <;> simp⟩

/-- Key list of survivor arm labels. -/
def keys (d : Nat) : List Nat :=
  (arms d).map fun p => key d p.1 p.2

theorem keys_length (d : Nat) :
    (keys d).length = 2 * survivorCount d := by
  unfold keys
  rw [List.length_map, arms_length]

theorem nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y)
    (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd ⊢
      refine ⟨?_, ih (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx)
        y (List.mem_cons_of_mem a hy) h) hnd.2⟩
      simp only [List.mem_map]
      rintro ⟨b, hb, hfb⟩
      exact hnd.1 (hinj b (List.mem_cons_of_mem a hb) a
        List.mem_cons_self hfb ▸ hb)

/-- Pairwise-distinct labels (the finite-census input) make the
key list nodup, for `d ≤ 33` so the key encoding is injective. -/
theorem keys_nodup_of_label_injective {d : Nat} (hd : d ≤ 33)
    (hinj : ∀ arm s arm' t, s < 2 ^ d → t < 2 ^ d →
      survivorBool d s = true → survivorBool d t = true →
      label d arm s = label d arm' t → arm = arm' ∧ s = t) :
    (keys d).Nodup := by
  unfold keys
  refine nodup_map_on ?_ (arms_nodup d)
  rintro ⟨arm, s⟩ hmem ⟨arm', t⟩ hmem' hkey
  rw [mem_arms] at hmem hmem'
  simp only [] at hkey
  have hlabel : label d arm s = label d arm' t := by
    refine keyOf_injective ?_ ?_ hkey
    · have := label_odd_le d arm s; omega
    · have := label_odd_le d arm' t; omega
  obtain ⟨rfl, rfl⟩ := hinj arm s arm' t hmem.1 hmem'.1 hmem.2 hmem'.2 hlabel
  rfl

/-- Packing consequence: any exact-state ticket assignment through
which the label factors is injective on survivor arms. -/
theorem ticket_injective_of_label_injective {d : Nat} {Ticket : Type}
    (hinj : ∀ arm s arm' t, s < 2 ^ d → t < 2 ^ d →
      survivorBool d s = true → survivorBool d t = true →
      label d arm s = label d arm' t → arm = arm' ∧ s = t)
    (ticket : Bool → Nat → Ticket) (decode : Ticket → Nat × Nat)
    (hfactor : ∀ arm s, label d arm s = decode (ticket arm s)) :
    ∀ arm s arm' t, s < 2 ^ d → t < 2 ^ d →
      survivorBool d s = true → survivorBool d t = true →
      ticket arm s = ticket arm' t → arm = arm' ∧ s = t := by
  intro arm s arm' t hs ht hsurv hsurv' hticket
  refine hinj arm s arm' t hs ht hsurv hsurv' ?_
  rw [hfactor, hfactor, hticket]

/-- Census packaging at the three recorded depths.  The survivor
counts and pairwise label distinctness are the exact finite-census
inputs from `n-444b5f959d`; everything else is proved here. -/
theorem census_packaging
    (hcount12 : survivorCount 12 = 3241)
    (hcount16 : survivorCount 16 = 50033)
    (hcount20 : survivorCount 20 = 779725)
    (hinj12 : ∀ arm s arm' t, s < 2 ^ 12 → t < 2 ^ 12 →
      survivorBool 12 s = true → survivorBool 12 t = true →
      label 12 arm s = label 12 arm' t → arm = arm' ∧ s = t)
    (hinj16 : ∀ arm s arm' t, s < 2 ^ 16 → t < 2 ^ 16 →
      survivorBool 16 s = true → survivorBool 16 t = true →
      label 16 arm s = label 16 arm' t → arm = arm' ∧ s = t)
    (hinj20 : ∀ arm s arm' t, s < 2 ^ 20 → t < 2 ^ 20 →
      survivorBool 20 s = true → survivorBool 20 t = true →
      label 20 arm s = label 20 arm' t → arm = arm' ∧ s = t) :
    (keys 12).Nodup ∧ (keys 12).length = 6482 ∧
    (keys 16).Nodup ∧ (keys 16).length = 100066 ∧
    (keys 20).Nodup ∧ (keys 20).length = 1559450 := by
  refine ⟨keys_nodup_of_label_injective (by norm_num) hinj12, ?_,
    keys_nodup_of_label_injective (by norm_num) hinj16, ?_,
    keys_nodup_of_label_injective (by norm_num) hinj20, ?_⟩ <;>
    rw [keys_length] <;> omega

#print axioms run_transport
#print axioms label_lower
#print axioms survivorBool_iff
#print axioms keys_nodup_of_label_injective
#print axioms census_packaging

end MergeSurvivorArmLabels
