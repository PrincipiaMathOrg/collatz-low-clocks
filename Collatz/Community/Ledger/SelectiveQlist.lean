import Mathlib
import Collatz.Community.Ledger.TriplingChargedClassRank
import Collatz.Community.Ledger.TriplingJoint224225SevenInterval

/-!
# Selective cover descent gate lists: initial run queries `B` itself

Part `lean-050b09019857`.  `Qboth`/`Qlist` are computable list mirrors of
the selective `Queried` descent (gate values op 4/5 encountered descending
through the checked 38-cover; exact two/three branch, both fork branches
for `Qboth`, chosen fork branch for `Qlist`), with bridge
`queried_iff_mem_Qboth`.  Main results:

* `initial_run`: for `B = 154 + 144j` with `4 ∣ j`, `j % 9 ∈ {0,3,6,8}`
  and tower data `T^[3] (9B-1) = 2^L * (6u) - 1`, every clock `i ≤ L` has
  `Qboth (T^i (9B-1)) = [B] ++ Qboth B` and same for `Qlist`: the upper
  selective certificate queries the goal gate `B` itself, so no selective
  stop at these clocks can fund it.  CRT witnesses `H ≠ 1` supply the
  hypotheses (`j % 9 ∈ {6,8}`, `L = 4H+100`).
* `lower_arm`: for `j ≡ 20 (mod 256)`, `2^120 ∣ 260+243j`,
  `(260+243j) % 6561 = 17` (CRT `H ≥ 5`), every queried gate `c` at `B`
  satisfies `1769481 * c < B`, hence is funded at the sparse tariff.

Definitions `gateForm/GateWord/GateLeaf/LeafSucc/Queried` mirror the
sibling draft for `lean-4b16b008c0cc` (`stop_selective`), copied for
self-containment; the bridge theorem prevents semantic drift.
Arithmetic core (`B/n/U`, leaf congruences) is landed separately as
`SelectiveCoverInitialRun.lean`.
-/

namespace CollatzConjecture.SelectiveQlist

open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)
open private stepForm follow finish small
  from Collatz.Community.Ledger.TriplingTowerForkRoute
open private small_sound finish_sound test_mod
  from Collatz.Community.Ledger.TriplingTowerForkRoute

/-! ## Mirrored definitions from the `lean-4b16b008c0cc` draft -/

/-- The form whose comparison an op 4 / op 5 gate queries, at current form `f`.
Mirror of the draft definition of the same name. -/
def gateForm (op : ℕ) (f : Form) : Form :=
  if op = 4 then f else ((f.1 + 1) / 9, f.2 / 9)

/-- `c` is a gate value encountered following word `w` from leaf form `(a, s)`
at parameter `k`, under budget `(Ab, Sb)`.  Mirror of the draft definition. -/
def GateWord (bl : List (ℕ × ℕ)) (Ab Sb a s k : ℕ) (w : List ℕ) (c : ℕ) : Prop :=
  ∃ pre op post f, w = pre ++ op :: post ∧ (op = 4 ∨ op = 5) ∧
    follow (TriplingChargedClassRank.pay bl Ab Sb) (a, s) pre = some f ∧
    TriplingChargedClassRank.pay bl Ab Sb (gateForm op f) = true ∧
    (gateForm op f).1 % 9 = 1 ∧ (gateForm op f).2 % 9 = 0 ∧
    c = value (gateForm op f) k

/-- Gate values in a cover leaf at `(a, s, k)` under factor `F`: exact
two/three branch, both fork branches under the original budget `(F*a, F*s)`.
Mirror of the draft definition. -/
def GateLeaf (bl : List (ℕ × ℕ)) (F : ℕ) : NCover → ℕ → ℕ → ℕ → ℕ → Prop
  | .word w, a, s, k, c => GateWord bl (F * a) (F * s) a s k w c
  | .fork pre l r, a, s, k, c =>
      GateWord bl (F * a) (F * s) a s k pre c ∨
      ∃ x, follow (TriplingChargedClassRank.pay bl (F * a) (F * s)) (a, s) pre = some x ∧
        (GateWord bl (F * a) (F * s) ((x.1 - 1) / 2) (x.2 / 2) k l c ∨
         GateWord bl (F * a) (F * s) (2 * x.1 + 1) (2 * x.2) k r c)
  | .two l r, a, s, k, c =>
      if k % 2 = 0 then GateLeaf bl F l a (2 * s) (k / 2) c
      else GateLeaf bl F r (a + s) (2 * s) (k / 2) c
  | .three l m r, a, s, k, c =>
      if k % 3 = 0 then GateLeaf bl F l a (3 * s) (k / 3) c
      else if k % 3 = 1 then GateLeaf bl F m (a + s) (3 * s) (k / 3) c
      else GateLeaf bl F r (a + 2 * s) (3 * s) (k / 3) c

/-- Possible descent successors of a cover leaf: finish-form values, exact
two/three branch, both fork branches.  Mirror of the draft definition. -/
def LeafSucc (bl : List (ℕ × ℕ)) (F : ℕ) : NCover → ℕ → ℕ → ℕ → ℕ → Prop
  | .word w, a, s, k, y =>
      ∃ f, follow (TriplingChargedClassRank.pay bl (F * a) (F * s)) (a, s) w = some f ∧
        y = value f k
  | .fork pre l r, a, s, k, y =>
      ∃ x, follow (TriplingChargedClassRank.pay bl (F * a) (F * s)) (a, s) pre = some x ∧
        ((∃ f, follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
            ((x.1 - 1) / 2, x.2 / 2) l = some f ∧ y = value f k) ∨
         (∃ f, follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
            (2 * x.1 + 1, 2 * x.2) r = some f ∧ y = value f k))
  | .two l r, a, s, k, y =>
      if k % 2 = 0 then LeafSucc bl F l a (2 * s) (k / 2) y
      else LeafSucc bl F r (a + s) (2 * s) (k / 2) y
  | .three l m r, a, s, k, y =>
      if k % 3 = 0 then LeafSucc bl F l a (3 * s) (k / 3) y
      else if k % 3 = 1 then LeafSucc bl F m (a + s) (3 * s) (k / 3) y
      else LeafSucc bl F r (a + 2 * s) (3 * s) (k / 3) y

/-- `c` is queried while descending `z` through cover `t`: a gate value at the
leaf for `z`, or queried from a possible successor.
Mirror of the draft definition. -/
inductive Queried (bl : List (ℕ × ℕ)) (t : NCover) : ℕ → ℕ → Prop
  | here {z c : ℕ} (hz : 2 ≤ z) (h : GateLeaf bl 38 t 2 1 (z - 2) c) :
      Queried bl t z c
  | step {z y c : ℕ} (hz : 2 ≤ z) (hy : 0 < y) (hlt : y < z)
      (succ : LeafSucc bl 38 t 2 1 (z - 2) y) (h : Queried bl t y c) :
      Queried bl t z c

/-- Bounds for a word gate.  Copied from the draft proof. -/
theorem GateWord.bounds {bl : List (ℕ × ℕ)} {Ab Sb a s k : ℕ} {w : List ℕ} {c : ℕ}
    (h : GateWord bl Ab Sb a s k w c) :
    c < Ab + Sb * k ∧ c % 9 = 1 ∧ Free bl c := by
  obtain ⟨pre, op, post, f, -, -, -, hpay, h1, h2, rfl⟩ := h
  obtain ⟨hpermit, hsmall⟩ := Bool.and_eq_true_iff.mp hpay
  have strict : 1 * value (gateForm op f) k < Ab + Sb * k := small_sound hsmall k
  rw [one_mul] at strict
  refine ⟨strict, ?_, permit_free hpermit k⟩
  exact test_mod _ _ k 9 1 h1 h2

/-- Bounds for a leaf gate.  Copied from the draft proof. -/
theorem GateLeaf.bounds {bl : List (ℕ × ℕ)} {F : ℕ} (t : NCover) (a s k c : ℕ)
    (h : GateLeaf bl F t a s k c) :
    c < F * (a + s * k) ∧ c % 9 = 1 ∧ Free bl c := by
  induction t generalizing a s k with
  | word w =>
    obtain ⟨h1, h2, h3⟩ := GateWord.bounds h
    refine ⟨?_, h2, h3⟩
    have e : F * (a + s * k) = F * a + F * s * k := by ring
    rw [e]; exact h1
  | fork pre l r =>
    rcases h with h | ⟨x, -, h | h⟩ <;>
      (obtain ⟨h1, h2, h3⟩ := GateWord.bounds h;
       refine ⟨?_, h2, h3⟩;
       have e : F * (a + s * k) = F * a + F * s * k := by ring;
       rw [e]; exact h1)
  | two l r hl hr =>
    by_cases hk : k % 2 = 0
    · simp only [GateLeaf, if_pos hk] at h
      obtain ⟨h1, h2, h3⟩ := hl _ _ _ h
      refine ⟨?_, h2, h3⟩
      have e : a + 2 * s * (k / 2) = a + s * k := by
        have hk2 : k = 2 * (k / 2) := by omega
        conv_rhs => rw [hk2]
        ring
      rwa [e] at h1
    · simp only [GateLeaf, if_neg hk] at h
      obtain ⟨h1, h2, h3⟩ := hr _ _ _ h
      refine ⟨?_, h2, h3⟩
      have e : a + s + 2 * s * (k / 2) = a + s * k := by
        have hk2 : k = 2 * (k / 2) + 1 := by omega
        conv_rhs => rw [hk2]
        ring
      rwa [e] at h1
  | three l m r hl hm hr =>
    by_cases hk : k % 3 = 0
    · simp only [GateLeaf, if_pos hk] at h
      obtain ⟨h1, h2, h3⟩ := hl _ _ _ h
      refine ⟨?_, h2, h3⟩
      have e : a + 3 * s * (k / 3) = a + s * k := by
        have hk3 : k = 3 * (k / 3) := by omega
        conv_rhs => rw [hk3]
        ring
      rwa [e] at h1
    · by_cases hk1 : k % 3 = 1
      · simp only [GateLeaf, if_neg hk, if_pos hk1] at h
        obtain ⟨h1, h2, h3⟩ := hm _ _ _ h
        refine ⟨?_, h2, h3⟩
        have e : a + s + 3 * s * (k / 3) = a + s * k := by
          have hk3 : k = 3 * (k / 3) + 1 := by omega
          conv_rhs => rw [hk3]
          ring
        rwa [e] at h1
      · simp only [GateLeaf, if_neg hk, if_neg hk1] at h
        obtain ⟨h1, h2, h3⟩ := hr _ _ _ h
        refine ⟨?_, h2, h3⟩
        have e : a + 2 * s + 3 * s * (k / 3) = a + s * k := by
          have hk3 : k = 3 * (k / 3) + 2 := by omega
          conv_rhs => rw [hk3]
          ring
        rwa [e] at h1

/-- Bounds for a queried gate.  Copied from the draft proof. -/
theorem Queried.bounds {bl : List (ℕ × ℕ)} {t : NCover} {x c : ℕ}
    (h : Queried bl t x c) : c < 38 * x ∧ c % 9 = 1 ∧ Free bl c := by
  induction h with
  | here hz h =>
    obtain ⟨h1, h2, h3⟩ := GateLeaf.bounds t 2 1 _ _ h
    exact ⟨by omega, h2, h3⟩
  | step hz hy hlt succ h ih =>
    exact ⟨by omega, ih.2.1, ih.2.2⟩

/-! ## List versions: gates and successors of a leaf -/

/-- Gate values collected along a word, in order, starting from form `x` at
parameter `k` under budget `(Ab, Sb)`.  Each candidate gate is filtered by
exactly the `GateWord` side conditions (`pay` and the mod conditions), so
membership in this list is equivalent to the `GateWord`-style existential
(`mem_wordGates_iff`) with no `gSafe` hypothesis. -/
def wordGates (bl : List (ℕ × ℕ)) (Ab Sb k : ℕ) (x : Form) : List ℕ → List ℕ
  | [] => []
  | op :: rest =>
      (if (op = 4 ∨ op = 5) ∧
            TriplingChargedClassRank.pay bl Ab Sb (gateForm op x) = true ∧
            (gateForm op x).1 % 9 = 1 ∧ (gateForm op x).2 % 9 = 0
       then [value (gateForm op x) k] else [])
      ++ match stepForm (TriplingChargedClassRank.pay bl Ab Sb) x op with
         | some y => wordGates bl Ab Sb k y rest
         | none => []
termination_by w => w.length
decreasing_by simp

/-- List version of `GateLeaf` (both fork branches).  Structural recursion
on the cover; the `(a, s, k)` navigation mirrors `GateLeaf` exactly. -/
def leafGates (bl : List (ℕ × ℕ)) (F : ℕ) : NCover → ℕ → ℕ → ℕ → List ℕ
  | .word w, a, s, k => wordGates bl (F * a) (F * s) k (a, s) w
  | .fork pre l r, a, s, k =>
      wordGates bl (F * a) (F * s) k (a, s) pre ++
      match follow (TriplingChargedClassRank.pay bl (F * a) (F * s)) (a, s) pre with
      | some x => wordGates bl (F * a) (F * s) k ((x.1 - 1) / 2, x.2 / 2) l
                  ++ wordGates bl (F * a) (F * s) k (2 * x.1 + 1, 2 * x.2) r
      | none => []
  | .two l r, a, s, k =>
      if k % 2 = 0 then leafGates bl F l a (2 * s) (k / 2)
      else leafGates bl F r (a + s) (2 * s) (k / 2)
  | .three l m r, a, s, k =>
      if k % 3 = 0 then leafGates bl F l a (3 * s) (k / 3)
      else if k % 3 = 1 then leafGates bl F m (a + s) (3 * s) (k / 3)
      else leafGates bl F r (a + 2 * s) (3 * s) (k / 3)

/-- List version of `LeafSucc` (both fork branches; length at most 2, and
at most 1 off forks). -/
def leafSuccs (bl : List (ℕ × ℕ)) (F : ℕ) : NCover → ℕ → ℕ → ℕ → List ℕ
  | .word w, a, s, k =>
      match follow (TriplingChargedClassRank.pay bl (F * a) (F * s)) (a, s) w with
      | some f => [value f k]
      | none => []
  | .fork pre l r, a, s, k =>
      match follow (TriplingChargedClassRank.pay bl (F * a) (F * s)) (a, s) pre with
      | some x =>
          (match follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
              ((x.1 - 1) / 2, x.2 / 2) l with
           | some f => [value f k]
           | none => [])
          ++ (match follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
              (2 * x.1 + 1, 2 * x.2) r with
              | some f => [value f k]
              | none => [])
      | none => []
  | .two l r, a, s, k =>
      if k % 2 = 0 then leafSuccs bl F l a (2 * s) (k / 2)
      else leafSuccs bl F r (a + s) (2 * s) (k / 2)
  | .three l m r, a, s, k =>
      if k % 3 = 0 then leafSuccs bl F l a (3 * s) (k / 3)
      else if k % 3 = 1 then leafSuccs bl F m (a + s) (3 * s) (k / 3)
      else leafSuccs bl F r (a + 2 * s) (3 * s) (k / 3)

/-- `strip n = (M, t)` intended to satisfy `n = 2 ^ M * t` with `t` odd
(for `n > 0`): strip off the factors of 2.  No specification lemma is proved
or needed in this file: every result below holds for an arbitrary fork
selector, because chosen gates/successors are always among the both-branch
ones.  The specification (and hence label preservation for the chosen
branch, via a criterion form of `tower_fork`) is future work. -/
def strip : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
      if (n + 1) % 2 = 1 then (0, n + 1)
      else
        let p := strip ((n + 1) / 2)
        (p.1 + 1, p.2)
termination_by n => n
decreasing_by omega

/-- The `tower_fork` branch criterion: for odd `x`, writing
`x + 1 = 2 ^ M * t` with `t` odd, take the left fork continuation
(value `(x - 1) / 2`) iff `3 ^ (M - 1) * t % 4 = 3`, else the right
continuation (value `2 * x + 1`).  Only used at fork forms whose value
is odd, where `M ≥ 1`. -/
def goLeft (x : ℕ) : Bool :=
  let p := strip (x + 1)
  decide ((3 ^ (p.1 - 1) * p.2) % 4 = 3)

/-- Chosen-branch gate list: prefix gates plus the chosen continuation's
gates at a fork (cover.py's `gates`; the other branch is `gates_other`).
On word leaves this agrees definitionally with `leafGates`. -/
def leafGatesChosen (bl : List (ℕ × ℕ)) (F : ℕ) : NCover → ℕ → ℕ → ℕ → List ℕ
  | .word w, a, s, k => wordGates bl (F * a) (F * s) k (a, s) w
  | .fork pre l r, a, s, k =>
      wordGates bl (F * a) (F * s) k (a, s) pre ++
      match follow (TriplingChargedClassRank.pay bl (F * a) (F * s)) (a, s) pre with
      | some x =>
          if goLeft (value x k)
          then wordGates bl (F * a) (F * s) k ((x.1 - 1) / 2, x.2 / 2) l
          else wordGates bl (F * a) (F * s) k (2 * x.1 + 1, 2 * x.2) r
      | none => []
  | .two l r, a, s, k =>
      if k % 2 = 0 then leafGatesChosen bl F l a (2 * s) (k / 2)
      else leafGatesChosen bl F r (a + s) (2 * s) (k / 2)
  | .three l m r, a, s, k =>
      if k % 3 = 0 then leafGatesChosen bl F l a (3 * s) (k / 3)
      else if k % 3 = 1 then leafGatesChosen bl F m (a + s) (3 * s) (k / 3)
      else leafGatesChosen bl F r (a + 2 * s) (3 * s) (k / 3)

/-- Chosen-branch successor list (length at most 1; `[]` if the leaf word
fails to follow).  On word leaves this agrees definitionally with
`leafSuccs`. -/
def leafSuccChosen (bl : List (ℕ × ℕ)) (F : ℕ) : NCover → ℕ → ℕ → ℕ → List ℕ
  | .word w, a, s, k =>
      match follow (TriplingChargedClassRank.pay bl (F * a) (F * s)) (a, s) w with
      | some f => [value f k]
      | none => []
  | .fork pre l r, a, s, k =>
      match follow (TriplingChargedClassRank.pay bl (F * a) (F * s)) (a, s) pre with
      | some x =>
          if goLeft (value x k)
          then match follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
              ((x.1 - 1) / 2, x.2 / 2) l with
               | some f => [value f k]
               | none => []
          else match follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
              (2 * x.1 + 1, 2 * x.2) r with
               | some f => [value f k]
               | none => []
      | none => []
  | .two l r, a, s, k =>
      if k % 2 = 0 then leafSuccChosen bl F l a (2 * s) (k / 2)
      else leafSuccChosen bl F r (a + s) (2 * s) (k / 2)
  | .three l m r, a, s, k =>
      if k % 3 = 0 then leafSuccChosen bl F l a (3 * s) (k / 3)
      else if k % 3 = 1 then leafSuccChosen bl F m (a + s) (3 * s) (k / 3)
      else leafSuccChosen bl F r (a + 2 * s) (3 * s) (k / 3)

/-- On a word leaf, chosen and both-branch gates/successors agree.  This is
the local fact behind chosen/both agreement on word-leaf prefixes; at the
root of a general cover the reached leaf is not the root, so the one-step
lemmas below instead take explicit chosen hypotheses. -/
theorem chosen_eq_both_of_word {bl : List (ℕ × ℕ)} {F : ℕ} (w : List ℕ)
    (a s k : ℕ) :
    leafGatesChosen bl F (.word w) a s k = leafGates bl F (.word w) a s k ∧
    leafSuccChosen bl F (.word w) a s k = leafSuccs bl F (.word w) a s k :=
  ⟨rfl, rfl⟩

/-! ## Descent gate lists, fuel-indexed -/

/-- Both-branch descent gate list, fuel-indexed.  The root call is at
`(a, s, k) = (2, 1, z)` in the `z + 2` pattern, i.e. `k = (z + 2) - 2`,
matching `Queried` and `gSafe bl 38 38 t 2 1`.  Fuel is structural; junk
successors (failed `follow`, or a cover that is not `gSafe`) just burn fuel. -/
def QbothFuel (bl : List (ℕ × ℕ)) (t : NCover) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _ + 1, 0 => []
  | _ + 1, 1 => []
  | fuel + 1, z + 2 =>
      leafGates bl 38 t 2 1 z
      ++ (leafSuccs bl 38 t 2 1 z).flatMap (QbothFuel bl t fuel)

/-- Chosen-branch descent gate list (`Qlist` of the structure report),
fuel-indexed. -/
def QlistFuel (bl : List (ℕ × ℕ)) (t : NCover) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _ + 1, 0 => []
  | _ + 1, 1 => []
  | fuel + 1, z + 2 =>
      leafGatesChosen bl 38 t 2 1 z
      ++ (leafSuccChosen bl 38 t 2 1 z).flatMap (QlistFuel bl t fuel)

/-- Both-branch descent gate list from `z`, with fuel `z`. -/
def Qboth (bl : List (ℕ × ℕ)) (t : NCover) (z : ℕ) : List ℕ :=
  QbothFuel bl t z z

/-- Chosen-branch descent gate list from `z`, with fuel `z`.
`Qlist bl t 1 = []`, matching `Qlist(1) = []` in the structure report. -/
def Qlist (bl : List (ℕ × ℕ)) (t : NCover) (z : ℕ) : List ℕ :=
  QlistFuel bl t z z

/-- `flatMap` congruence from pointwise equality on members.
(Spelled out to avoid depending on the exact Mathlib lemma name.) -/
private theorem flatMap_congr_of_mem {α β : Type*} {l : List α}
    {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

/-! ## Membership characterizations -/

/-- Membership in `wordGates` is exactly the `GateWord`-style existential,
with the starting form generalized from `(a, s)` to `x`. -/
theorem mem_wordGates_iff {bl : List (ℕ × ℕ)} {Ab Sb k c : ℕ} {x : Form}
    {w : List ℕ} :
    c ∈ wordGates bl Ab Sb k x w ↔
      ∃ pre op post f, w = pre ++ op :: post ∧ (op = 4 ∨ op = 5) ∧
        follow (TriplingChargedClassRank.pay bl Ab Sb) x pre = some f ∧
        TriplingChargedClassRank.pay bl Ab Sb (gateForm op f) = true ∧
        (gateForm op f).1 % 9 = 1 ∧ (gateForm op f).2 % 9 = 0 ∧
        c = value (gateForm op f) k := by
  induction w generalizing x with
  | nil =>
    constructor
    · intro h
      simp only [wordGates, List.not_mem_nil] at h
    · rintro ⟨pre, op, post, f, hw, -⟩
      cases pre with
      | nil => simp at hw
      | cons a pre => simp at hw
  | cons op rest ih =>
    -- RISK: `simp only [wordGates]` must unfold one equation step at
    -- `op :: rest` without unfolding the recursive call on `rest`.
    simp only [wordGates, List.mem_append]
    constructor
    · intro h
      rcases h with h | h
      · by_cases hcond : (op = 4 ∨ op = 5) ∧
            TriplingChargedClassRank.pay bl Ab Sb (gateForm op x) = true ∧
            (gateForm op x).1 % 9 = 1 ∧ (gateForm op x).2 % 9 = 0
        · rw [if_pos hcond] at h
          simp only [List.mem_singleton] at h
          obtain ⟨hop, hpay, h1, h2⟩ := hcond
          -- RISK: `follow fee x [] = some x` is used as `rfl` here.
          exact ⟨[], op, rest, x, rfl, hop, rfl, hpay, h1, h2, h⟩
        · rw [if_neg hcond] at h
          simp at h
      · cases hstep : stepForm (TriplingChargedClassRank.pay bl Ab Sb) x op with
        | none =>
          simp only [hstep] at h
          simp at h
        | some y =>
          -- RISK: `simp only [hstep]` must reduce the `match` on
          -- `stepForm … x op` in `h` to the `some y` branch.
          simp only [hstep] at h
          obtain ⟨pre, op', post, f, hw, hop, hfol, hpay, h1, h2, hc⟩ := ih.mp h
          refine ⟨op :: pre, op', post, f, ?_, hop, ?_, hpay, h1, h2, hc⟩
          · simp [hw]
          · show follow (TriplingChargedClassRank.pay bl Ab Sb) x (op :: pre)
                = some f
            simp only [follow, hstep, Option.bind_some]
            exact hfol
    · rintro ⟨pre, op', post, f, hw, hop, hfol, hpay, h1, h2, hc⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have hf : f = x := by
          -- RISK: needs `follow fee x []` to reduce to `some x`.
          have hfx : (some x : Option Form) = some f := hfol
          exact (Option.some.inj hfx).symm
        subst hf
        left
        rw [if_pos ⟨hop, hpay, h1, h2⟩]
        simp [hc]
      | cons a pre =>
        simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨rfl, hw⟩ := hw
        cases hstep : stepForm (TriplingChargedClassRank.pay bl Ab Sb) x op with
        | none =>
          simp only [follow, hstep, Option.bind_none] at hfol
          simp at hfol
        | some y =>
          right
          -- RISK: `simp only [hstep]` must reduce the goal's `match`.
          simp only [hstep]
          apply ih.mpr
          refine ⟨pre, op', post, f, hw, hop, ?_, hpay, h1, h2, hc⟩
          have hfol' := hfol
          simp only [follow, hstep, Option.bind_some] at hfol'
          exact hfol'

/-- Membership in `leafGates` is exactly `GateLeaf`. -/
theorem mem_leafGates_iff {bl : List (ℕ × ℕ)} {F : ℕ} (t : NCover)
    (a s k c : ℕ) :
    c ∈ leafGates bl F t a s k ↔ GateLeaf bl F t a s k c := by
  induction t generalizing a s k with
  | word w =>
    simp only [leafGates, GateLeaf, GateWord]
    exact mem_wordGates_iff
  | fork pre l r =>
    constructor
    · intro h
      simp only [leafGates, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl (mem_wordGates_iff.mp h)
      · cases hfol : follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
            (a, s) pre with
        | none =>
          simp only [hfol] at h
          simp at h
        | some x =>
          simp only [hfol, List.mem_append] at h
          rcases h with h | h
          · exact Or.inr ⟨x, hfol, Or.inl (mem_wordGates_iff.mp h)⟩
          · exact Or.inr ⟨x, hfol, Or.inr (mem_wordGates_iff.mp h)⟩
    · intro h
      simp only [leafGates, List.mem_append]
      rcases h with h | ⟨x, hfol, h | h⟩
      · exact Or.inl (mem_wordGates_iff.mpr h)
      · right
        simp only [hfol, List.mem_append]
        exact Or.inl (mem_wordGates_iff.mpr h)
      · right
        simp only [hfol, List.mem_append]
        exact Or.inr (mem_wordGates_iff.mpr h)
  | two l r hl hr =>
    by_cases hk : k % 2 = 0
    · simp only [leafGates, GateLeaf, if_pos hk]
      exact hl _ _ _
    · simp only [leafGates, GateLeaf, if_neg hk]
      exact hr _ _ _
  | three l m r hl hm hr =>
    by_cases hk : k % 3 = 0
    · simp only [leafGates, GateLeaf, if_pos hk]
      exact hl _ _ _
    · by_cases hk1 : k % 3 = 1
      · simp only [leafGates, GateLeaf, if_neg hk, if_pos hk1]
        exact hm _ _ _
      · simp only [leafGates, GateLeaf, if_neg hk, if_neg hk1]
        exact hr _ _ _

/-- Membership in `leafSuccs` is exactly `LeafSucc`. -/
theorem mem_leafSuccs_iff {bl : List (ℕ × ℕ)} {F : ℕ} (t : NCover)
    (a s k y : ℕ) :
    y ∈ leafSuccs bl F t a s k ↔ LeafSucc bl F t a s k y := by
  induction t generalizing a s k with
  | word w =>
    simp only [leafSuccs, LeafSucc]
    cases hfol : follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
        (a, s) w with
    | none =>
      simp only [hfol]
      constructor
      · intro h
        simp at h
      · rintro ⟨f, hf, -⟩
        simp at hf
    | some f =>
      simp only [hfol]
      constructor
      · intro h
        simp only [List.mem_singleton] at h
        exact ⟨f, rfl, h⟩
      · rintro ⟨f', hf', hy⟩
        have hff : f = f' := Option.some.inj hf'
        subst hff
        simp [hy]
  | fork pre l r =>
    constructor
    · intro h
      simp only [leafSuccs] at h
      cases hfol : follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
          (a, s) pre with
      | none =>
        simp only [hfol] at h
        simp at h
      | some x =>
        simp only [hfol, List.mem_append] at h
        rcases h with h | h
        · cases hlfol : follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
              ((x.1 - 1) / 2, x.2 / 2) l with
          | none =>
            simp only [hlfol] at h
            simp at h
          | some f =>
            simp only [hlfol, List.mem_singleton] at h
            exact ⟨x, hfol, Or.inl ⟨f, hlfol, h⟩⟩
        · cases hrfol : follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
              (2 * x.1 + 1, 2 * x.2) r with
          | none =>
            simp only [hrfol] at h
            simp at h
          | some f =>
            simp only [hrfol, List.mem_singleton] at h
            exact ⟨x, hfol, Or.inr ⟨f, hrfol, h⟩⟩
    · intro h
      simp only [leafSuccs]
      rcases h with ⟨x, hfol, h | h⟩
      · obtain ⟨f, hlfol, hy⟩ := h
        simp only [hfol, List.mem_append]
        left
        simp only [hlfol]
        simp [hy]
      · obtain ⟨f, hrfol, hy⟩ := h
        simp only [hfol, List.mem_append]
        right
        simp only [hrfol]
        simp [hy]
  | two l r hl hr =>
    by_cases hk : k % 2 = 0
    · simp only [leafSuccs, LeafSucc, if_pos hk]
      exact hl _ _ _
    · simp only [leafSuccs, LeafSucc, if_neg hk]
      exact hr _ _ _
  | three l m r hl hm hr =>
    by_cases hk : k % 3 = 0
    · simp only [leafSuccs, LeafSucc, if_pos hk]
      exact hl _ _ _
    · by_cases hk1 : k % 3 = 1
      · simp only [leafSuccs, LeafSucc, if_neg hk, if_pos hk1]
        exact hm _ _ _
      · simp only [leafSuccs, LeafSucc, if_neg hk, if_neg hk1]
        exact hr _ _ _

/-- Chosen gates are among the both-branch gates, for any selector. -/
theorem leafGatesChosen_subset {bl : List (ℕ × ℕ)} {F : ℕ} (t : NCover)
    (a s k : ℕ) :
    leafGatesChosen bl F t a s k ⊆ leafGates bl F t a s k := by
  induction t generalizing a s k with
  | word w =>
    intro c h
    simp only [leafGatesChosen] at h
    simp only [leafGates]
    exact h
  | fork pre l r =>
    intro c h
    simp only [leafGatesChosen, List.mem_append] at h
    simp only [leafGates, List.mem_append]
    rcases h with h | h
    · exact Or.inl h
    · right
      cases hfol : follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
          (a, s) pre with
      | none =>
        simp only [hfol] at h
        simp at h
      | some x =>
        simp only [hfol, List.mem_append]
        simp only [hfol] at h
        by_cases hg : goLeft (value x k) = true
        · rw [if_pos hg] at h
          exact Or.inl h
        · rw [if_neg hg] at h
          exact Or.inr h
  | two l r hl hr =>
    intro c h
    by_cases hk : k % 2 = 0
    · simp only [leafGatesChosen, if_pos hk] at h
      simp only [leafGates, if_pos hk]
      exact hl _ _ _ h
    · simp only [leafGatesChosen, if_neg hk] at h
      simp only [leafGates, if_neg hk]
      exact hr _ _ _ h
  | three l m r hl hm hr =>
    intro c h
    by_cases hk : k % 3 = 0
    · simp only [leafGatesChosen, if_pos hk] at h
      simp only [leafGates, if_pos hk]
      exact hl _ _ _ h
    · by_cases hk1 : k % 3 = 1
      · simp only [leafGatesChosen, if_neg hk, if_pos hk1] at h
        simp only [leafGates, if_neg hk, if_pos hk1]
        exact hm _ _ _ h
      · simp only [leafGatesChosen, if_neg hk, if_neg hk1] at h
        simp only [leafGates, if_neg hk, if_neg hk1]
        exact hr _ _ _ h

/-- Chosen successors are among the both-branch successors, for any
selector. -/
theorem leafSuccChosen_subset {bl : List (ℕ × ℕ)} {F : ℕ} (t : NCover)
    (a s k : ℕ) :
    leafSuccChosen bl F t a s k ⊆ leafSuccs bl F t a s k := by
  induction t generalizing a s k with
  | word w =>
    intro y h
    simp only [leafSuccChosen] at h
    simp only [leafSuccs]
    exact h
  | fork pre l r =>
    intro y h
    simp only [leafSuccChosen] at h
    simp only [leafSuccs]
    cases hfol : follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
        (a, s) pre with
    | none =>
      simp only [hfol] at h
      simp at h
    | some x =>
      simp only [hfol, List.mem_append]
      simp only [hfol] at h
      by_cases hg : goLeft (value x k) = true
      · rw [if_pos hg] at h
        exact Or.inl h
      · rw [if_neg hg] at h
        exact Or.inr h
  | two l r hl hr =>
    intro y h
    by_cases hk : k % 2 = 0
    · simp only [leafSuccChosen, if_pos hk] at h
      simp only [leafSuccs, if_pos hk]
      exact hl _ _ _ h
    · simp only [leafSuccChosen, if_neg hk] at h
      simp only [leafSuccs, if_neg hk]
      exact hr _ _ _ h
  | three l m r hl hm hr =>
    intro y h
    by_cases hk : k % 3 = 0
    · simp only [leafSuccChosen, if_pos hk] at h
      simp only [leafSuccs, if_pos hk]
      exact hl _ _ _ h
    · by_cases hk1 : k % 3 = 1
      · simp only [leafSuccChosen, if_neg hk, if_pos hk1] at h
        simp only [leafSuccs, if_neg hk, if_pos hk1]
        exact hm _ _ _ h
      · simp only [leafSuccChosen, if_neg hk, if_neg hk1] at h
        simp only [leafSuccs, if_neg hk, if_neg hk1]
        exact hr _ _ _ h

/-! ## Successor bounds from `gSafe` -/

/-- Every both-branch successor of a `gSafe`-checked cover is positive and
below the current value, in the generalized form
`F * y < F * (a + s * k)`.  This is the analytic input the draft does not
have (`gSafe_sound_sel` there gives existence of one successor, not bounds
for all); the fork case destructures `gFork` as in the draft's
`gFork_sound_sel` (lines 283–296), but needs no label argument. -/
theorem leafSuccs_bounds {bl : List (ℕ × ℕ)} {F : ℕ} (t : NCover)
    (a s k y : ℕ) (h : gSafe bl F F t a s = true)
    (hy : y ∈ leafSuccs bl F t a s k) :
    0 < y ∧ F * y < F * (a + s * k) := by
  induction t generalizing a s k with
  | word w =>
    simp only [gSafe] at h
    -- `h : gPlain bl a s F F w = true`, definitionally a `finish` fact,
    -- as in the draft's `gPlain_sound_sel`.
    obtain ⟨g, hg, pos, fee⟩ := finish_sound h k
    simp only [leafSuccs, hg, List.mem_singleton] at hy
    rw [hy]
    refine ⟨pos, ?_⟩
    have e : F * (a + s * k) = F * a + F * s * k := by ring
    rw [e]
    exact fee
  | fork pre l r =>
    simp only [gSafe] at h
    unfold gFork at h
    cases hx : follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
        (a, s) pre with
    | none =>
      simp [hx] at h
    | some x =>
      simp only [hx, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨-, -⟩, fa⟩, fb⟩ := h
      obtain ⟨ga, hga, posa, feea⟩ := finish_sound fa k
      obtain ⟨gb, hgb, posb, feeb⟩ := finish_sound fb k
      simp only [leafSuccs, hx, hga, hgb, List.mem_append,
        List.mem_singleton] at hy
      have e : F * (a + s * k) = F * a + F * s * k := by ring
      rcases hy with rfl | rfl
      · exact ⟨posa, by rw [e]; exact feea⟩
      · exact ⟨posb, by rw [e]; exact feeb⟩
  | two l r hl hr =>
    simp only [gSafe, Bool.and_eq_true] at h
    by_cases hk : k % 2 = 0
    · simp only [leafSuccs, if_pos hk] at hy
      obtain ⟨hpos, hlt⟩ := hl _ _ _ h.1 hy
      refine ⟨hpos, ?_⟩
      have e : a + 2 * s * (k / 2) = a + s * k := by
        have hk2 : k = 2 * (k / 2) := by omega
        conv_rhs => rw [hk2]
        ring
      rwa [e] at hlt
    · simp only [leafSuccs, if_neg hk] at hy
      obtain ⟨hpos, hlt⟩ := hr _ _ _ h.2 hy
      refine ⟨hpos, ?_⟩
      have e : a + s + 2 * s * (k / 2) = a + s * k := by
        have hk2 : k = 2 * (k / 2) + 1 := by omega
        conv_rhs => rw [hk2]
        ring
      rwa [e] at hlt
  | three l m r hl hm hr =>
    simp only [gSafe, Bool.and_eq_true] at h
    by_cases hk : k % 3 = 0
    · simp only [leafSuccs, if_pos hk] at hy
      obtain ⟨hpos, hlt⟩ := hl _ _ _ h.1.1 hy
      refine ⟨hpos, ?_⟩
      have e : a + 3 * s * (k / 3) = a + s * k := by
        have hk3 : k = 3 * (k / 3) := by omega
        conv_rhs => rw [hk3]
        ring
      rwa [e] at hlt
    · by_cases hk1 : k % 3 = 1
      · simp only [leafSuccs, if_neg hk, if_pos hk1] at hy
        obtain ⟨hpos, hlt⟩ := hm _ _ _ h.1.2 hy
        refine ⟨hpos, ?_⟩
        have e : a + s + 3 * s * (k / 3) = a + s * k := by
          have hk3 : k = 3 * (k / 3) + 1 := by omega
          conv_rhs => rw [hk3]
          ring
        rwa [e] at hlt
      · simp only [leafSuccs, if_neg hk, if_neg hk1] at hy
        obtain ⟨hpos, hlt⟩ := hr _ _ _ h.2 hy
        refine ⟨hpos, ?_⟩
        have e : a + 2 * s + 3 * s * (k / 3) = a + s * k := by
          have hk3 : k = 3 * (k / 3) + 2 := by omega
          conv_rhs => rw [hk3]
          ring
        rwa [e] at hlt

/-- Root corollary of `leafSuccs_bounds` at `F = 38`, `(a, s) = (2, 1)`:
every both-branch successor of `z ≥ 2` satisfies `0 < y < z`. -/
theorem leafSuccs_bounds_root {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {z y : ℕ} (hz : 2 ≤ z)
    (hy : y ∈ leafSuccs bl 38 t 2 1 (z - 2)) :
    0 < y ∧ y < z := by
  obtain ⟨hpos, hlt⟩ := leafSuccs_bounds t 2 1 (z - 2) y ht hy
  exact ⟨hpos, by omega⟩

/-- Chosen successors satisfy the same generalized bounds, via
`leafSuccChosen_subset`. -/
theorem leafSuccChosen_bounds {bl : List (ℕ × ℕ)} {F : ℕ} (t : NCover)
    (a s k y : ℕ) (h : gSafe bl F F t a s = true)
    (hy : y ∈ leafSuccChosen bl F t a s k) :
    0 < y ∧ F * y < F * (a + s * k) :=
  leafSuccs_bounds t a s k y h (leafSuccChosen_subset t a s k hy)

/-- Root corollary for chosen successors: `0 < y < z`. -/
theorem leafSuccChosen_bounds_root {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {z y : ℕ} (hz : 2 ≤ z)
    (hy : y ∈ leafSuccChosen bl 38 t 2 1 (z - 2)) :
    0 < y ∧ y < z :=
  leafSuccs_bounds_root ht hz (leafSuccChosen_subset t 2 1 (z - 2) hy)

/-! ## Fuel irrelevance and unfolding -/

theorem QbothFuel_eq_nil_of_le_one {bl : List (ℕ × ℕ)} {t : NCover}
    (fuel z : ℕ) (hz : z ≤ 1) :
    QbothFuel bl t fuel z = [] := by
  have hz0 : 0 ≤ z := Nat.zero_le z
  -- RISK: the four pattern cases (`fuel = 0 / _ + 1`, `z = 0 / 1`) must
  -- each reduce by `rfl`; check the equation compiler's pattern order.
  interval_cases z <;> cases fuel <;> rfl

theorem QlistFuel_eq_nil_of_le_one {bl : List (ℕ × ℕ)} {t : NCover}
    (fuel z : ℕ) (hz : z ≤ 1) :
    QlistFuel bl t fuel z = [] := by
  have hz0 : 0 ≤ z := Nat.zero_le z
  -- RISK: same pattern-reduction check as `QbothFuel_eq_nil_of_le_one`.
  interval_cases z <;> cases fuel <;> rfl

theorem Qboth_of_le_one {bl : List (ℕ × ℕ)} {t : NCover} {z : ℕ}
    (hz : z ≤ 1) :
    Qboth bl t z = [] :=
  QbothFuel_eq_nil_of_le_one z z hz

theorem Qlist_of_le_one {bl : List (ℕ × ℕ)} {t : NCover} {z : ℕ}
    (hz : z ≤ 1) :
    Qlist bl t z = [] :=
  QlistFuel_eq_nil_of_le_one z z hz

/-- Fuel irrelevance for `QbothFuel`: any fuel at least `z` gives the same
list, because successors of a `gSafe` cover decrease.  Proved by induction
on an explicit bound `N ≥ z` (avoiding strong-induction case naming). -/
theorem QbothFuel_eq_of_le {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {fuel₁ fuel₂ z : ℕ}
    (h₁ : z ≤ fuel₁) (h₂ : z ≤ fuel₂) :
    QbothFuel bl t fuel₁ z = QbothFuel bl t fuel₂ z := by
  have aux : ∀ N z fuel₁ fuel₂ : ℕ, z ≤ N → z ≤ fuel₁ → z ≤ fuel₂ →
      QbothFuel bl t fuel₁ z = QbothFuel bl t fuel₂ z := by
    intro N
    induction N with
    | zero =>
      intro z fuel₁ fuel₂ hz _ _
      have hz1 : z ≤ 1 := by omega
      rw [QbothFuel_eq_nil_of_le_one fuel₁ z hz1,
        QbothFuel_eq_nil_of_le_one fuel₂ z hz1]
    | succ N ih =>
      intro z fuel₁ fuel₂ hzN h₁ h₂
      by_cases hz : z ≤ 1
      · rw [QbothFuel_eq_nil_of_le_one fuel₁ z hz,
          QbothFuel_eq_nil_of_le_one fuel₂ z hz]
      · obtain ⟨z', rfl⟩ : ∃ z', z = z' + 2 := ⟨z - 2, by omega⟩
        cases fuel₁ with
        | zero => exact absurd h₁ (by omega)
        | succ fuel₁ =>
          cases fuel₂ with
          | zero => exact absurd h₂ (by omega)
          | succ fuel₂ =>
            -- RISK: `simp only [QbothFuel]` must unfold both sides at
            -- `(fuel + 1, z' + 2)` to the same gate list.
            simp only [QbothFuel]
            congr 1
            apply flatMap_congr_of_mem
            intro y hy
            have hyb := leafSuccs_bounds_root ht (z := z' + 2) (y := y)
              (by omega) hy
            exact ih y fuel₁ fuel₂ (by omega) (by omega) (by omega)
  exact aux z z fuel₁ fuel₂ le_rfl h₁ h₂

/-- Fuel irrelevance for `QlistFuel`, same proof with chosen bounds. -/
theorem QlistFuel_eq_of_le {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {fuel₁ fuel₂ z : ℕ}
    (h₁ : z ≤ fuel₁) (h₂ : z ≤ fuel₂) :
    QlistFuel bl t fuel₁ z = QlistFuel bl t fuel₂ z := by
  have aux : ∀ N z fuel₁ fuel₂ : ℕ, z ≤ N → z ≤ fuel₁ → z ≤ fuel₂ →
      QlistFuel bl t fuel₁ z = QlistFuel bl t fuel₂ z := by
    intro N
    induction N with
    | zero =>
      intro z fuel₁ fuel₂ hz _ _
      have hz1 : z ≤ 1 := by omega
      rw [QlistFuel_eq_nil_of_le_one fuel₁ z hz1,
        QlistFuel_eq_nil_of_le_one fuel₂ z hz1]
    | succ N ih =>
      intro z fuel₁ fuel₂ hzN h₁ h₂
      by_cases hz : z ≤ 1
      · rw [QlistFuel_eq_nil_of_le_one fuel₁ z hz,
          QlistFuel_eq_nil_of_le_one fuel₂ z hz]
      · obtain ⟨z', rfl⟩ : ∃ z', z = z' + 2 := ⟨z - 2, by omega⟩
        cases fuel₁ with
        | zero => exact absurd h₁ (by omega)
        | succ fuel₁ =>
          cases fuel₂ with
          | zero => exact absurd h₂ (by omega)
          | succ fuel₂ =>
            -- RISK: same one-step unfolding as in `QbothFuel_eq_of_le`.
            simp only [QlistFuel]
            congr 1
            apply flatMap_congr_of_mem
            intro y hy
            have hyb := leafSuccChosen_bounds_root ht (z := z' + 2) (y := y)
              (by omega) hy
            exact ih y fuel₁ fuel₂ (by omega) (by omega) (by omega)
  exact aux z z fuel₁ fuel₂ le_rfl h₁ h₂

/-- One-step unfolding of `Qboth` at `z ≥ 2`: gates at `z`, then the
both-branch descent from each successor.  This is the only interface the
initial-run identity proof should use. -/
theorem Qboth_unfold {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {z : ℕ} (hz : 2 ≤ z) :
    Qboth bl t z = leafGates bl 38 t 2 1 (z - 2)
      ++ (leafSuccs bl 38 t 2 1 (z - 2)).flatMap (Qboth bl t) := by
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 2 := ⟨z - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hstep : Qboth bl t (z' + 2) = leafGates bl 38 t 2 1 z'
      ++ (leafSuccs bl 38 t 2 1 z').flatMap (QbothFuel bl t (z' + 1)) := by
    -- RISK: one-step unfolding of `Qboth`/`QbothFuel` at `(z' + 2, z' + 2)`;
    -- if `simp only` does not close it, try `rfl`.
    simp only [Qboth, QbothFuel]
  rw [hstep]
  congr 1
  apply flatMap_congr_of_mem
  intro y hy
  have hyb := leafSuccs_bounds_root ht (z := z' + 2) (y := y) (by omega) hy
  show QbothFuel bl t (z' + 1) y = Qboth bl t y
  unfold Qboth
  exact QbothFuel_eq_of_le ht (by omega) le_rfl

/-- One-step unfolding of `Qlist` at `z ≥ 2`: chosen gates at `z`, then the
chosen descent from the chosen successor. -/
theorem Qlist_unfold {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {z : ℕ} (hz : 2 ≤ z) :
    Qlist bl t z = leafGatesChosen bl 38 t 2 1 (z - 2)
      ++ (leafSuccChosen bl 38 t 2 1 (z - 2)).flatMap (Qlist bl t) := by
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 2 := ⟨z - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hstep : Qlist bl t (z' + 2) = leafGatesChosen bl 38 t 2 1 z'
      ++ (leafSuccChosen bl 38 t 2 1 z').flatMap (QlistFuel bl t (z' + 1)) := by
    -- RISK: same one-step unfolding as in `Qboth_unfold`.
    simp only [Qlist, QlistFuel]
  rw [hstep]
  congr 1
  apply flatMap_congr_of_mem
  intro y hy
  have hyb := leafSuccChosen_bounds_root ht (z := z' + 2) (y := y)
    (by omega) hy
  show QlistFuel bl t (z' + 1) y = Qlist bl t y
  unfold Qlist
  exact QlistFuel_eq_of_le ht (by omega) le_rfl

/-! ## The bridge to `Queried` -/

/-- `Queried bl t z c ↔ c ∈ Qboth bl t z` for a `gSafe`-checked cover.
The hypothesis `ht` is genuinely needed: without it `Qboth` burns fuel on
junk successors, while `Queried.step` requires `y < z` by fiat; with `ht`,
successors decrease and fuel `z` suffices. -/
theorem queried_iff_mem_Qboth {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {z c : ℕ} :
    Queried bl t z c ↔ c ∈ Qboth bl t z := by
  constructor
  · intro h
    induction h with
    | here hz hgate =>
      rw [Qboth_unfold ht hz]
      exact List.mem_append_left _ ((mem_leafGates_iff t 2 1 _ _).mpr hgate)
    | step hz hy hlt succ h ih =>
      rw [Qboth_unfold ht hz]
      apply List.mem_append_right
      rw [List.mem_flatMap]
      exact ⟨_, (mem_leafSuccs_iff t 2 1 _ _).mpr succ, ih⟩
  · intro h
    have aux : ∀ N z c : ℕ, z ≤ N → c ∈ Qboth bl t z → Queried bl t z c := by
      intro N
      induction N with
      | zero =>
        intro z c hz h
        have hz1 : z ≤ 1 := by omega
        rw [Qboth_of_le_one hz1] at h
        simp at h
      | succ N ih =>
        intro z c hzN h
        by_cases hz1 : z ≤ 1
        · rw [Qboth_of_le_one hz1] at h
          simp at h
        · have hz : 2 ≤ z := by omega
          rw [Qboth_unfold ht hz, List.mem_append] at h
          rcases h with h | h
          · exact Queried.here hz ((mem_leafGates_iff t 2 1 _ _).mp h)
          · rw [List.mem_flatMap] at h
            obtain ⟨y, hy, hc⟩ := h
            have hyb := leafSuccs_bounds_root ht hz hy
            exact Queried.step hz hyb.1 hyb.2
              ((mem_leafSuccs_iff t 2 1 _ _).mp hy) (ih y c (by omega) hc)
    exact aux z z c le_rfl h

/-- Chosen-branch gates are queried: `c ∈ Qlist bl t z → Queried bl t z c`.
The converse is false in general (the unchosen fork branch's gates and
successor chain are in `Queried` but not in `Qlist`). -/
theorem mem_Qlist_imp_queried {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {z c : ℕ}
    (h : c ∈ Qlist bl t z) :
    Queried bl t z c := by
  have aux : ∀ N z c : ℕ, z ≤ N → c ∈ Qlist bl t z → Queried bl t z c := by
    intro N
    induction N with
    | zero =>
      intro z c hz h
      have hz1 : z ≤ 1 := by omega
      rw [Qlist_of_le_one hz1] at h
      simp at h
    | succ N ih =>
      intro z c hzN h
      by_cases hz1 : z ≤ 1
      · rw [Qlist_of_le_one hz1] at h
        simp at h
      · have hz : 2 ≤ z := by omega
        rw [Qlist_unfold ht hz, List.mem_append] at h
        rcases h with h | h
        · exact Queried.here hz
            ((mem_leafGates_iff t 2 1 _ _).mp
              (leafGatesChosen_subset t 2 1 (z - 2) h))
        · rw [List.mem_flatMap] at h
          obtain ⟨y, hy, hc⟩ := h
          have hyb := leafSuccChosen_bounds_root ht hz hy
          exact Queried.step hz hyb.1 hyb.2
            ((mem_leafSuccs_iff t 2 1 _ _).mp
              (leafSuccChosen_subset t 2 1 (z - 2) hy))
            (ih y c (by omega) hc)
  exact aux z z c le_rfl h

/-- Gate bound for `Qboth`, via the bridge and `Queried.bounds`. -/
theorem mem_Qboth_lt {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {z c : ℕ}
    (h : c ∈ Qboth bl t z) :
    c < 38 * z :=
  (Queried.bounds ((queried_iff_mem_Qboth ht).mpr h)).1

/-- Gate bound for `Qlist`, via `mem_Qlist_imp_queried` and
`Queried.bounds`. -/
theorem mem_Qlist_lt {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {z c : ℕ}
    (h : c ∈ Qlist bl t z) :
    c < 38 * z :=
  (Queried.bounds (mem_Qlist_imp_queried ht h)).1

/-- Full queried-gate bounds for `Qboth` members: `c < 38 * z`,
`c % 9 = 1`, and `Free bl c`. -/
theorem mem_Qboth_bounds {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {z c : ℕ}
    (h : c ∈ Qboth bl t z) :
    c < 38 * z ∧ c % 9 = 1 ∧ Free bl c :=
  Queried.bounds ((queried_iff_mem_Qboth ht).mpr h)

/-- The bridge instantiated at the checked 38-cover with the joint marks. -/
theorem queried_cover_iff_mem_Qboth {z c : ℕ} :
    Queried TriplingJoint224225Seven.marks
        TriplingJoint224225SevenInterval.cover z c ↔
      c ∈ Qboth TriplingJoint224225Seven.marks
        TriplingJoint224225SevenInterval.cover z :=
  queried_iff_mem_Qboth TriplingJoint224225SevenInterval.checked

/-- Gate bound at the checked cover. -/
theorem mem_Qboth_cover_lt {z c : ℕ}
    (h : c ∈ Qboth TriplingJoint224225Seven.marks
      TriplingJoint224225SevenInterval.cover z) :
    c < 38 * z :=
  mem_Qboth_lt TriplingJoint224225SevenInterval.checked h

/-! ## One-step lemmas

These are the interface for the initial-run identity: a gate-free step to a
unique successor leaves both lists unchanged, and a step querying exactly
`[B]` with successor `B` prepends `B`.

Note on hypotheses: `leafSuccs … = [y]` and `leafGates … = []` alone do
*not* imply the chosen variants agree — a fork leaf can have both-branch
successors `[y]` if one continuation fails to follow, and the chosen
continuation could be the failing one (or carry gates the both-branch list
somehow lacks — impossible for gates, since chosen ⊆ both, but the chosen
successor can genuinely differ).  The combined lemmas therefore take the
chosen hypotheses explicitly; in the identity proof all four hypotheses are
discharged from the same word-leaf extraction, where chosen and both agree
by `chosen_eq_both_of_word` at the reached leaf. -/

/-- Gate-free unique-successor step for `Qboth`. -/
theorem Qboth_eq_of_gateFree_step {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {z y : ℕ} (hz : 2 ≤ z)
    (hg : leafGates bl 38 t 2 1 (z - 2) = [])
    (hs : leafSuccs bl 38 t 2 1 (z - 2) = [y]) :
    Qboth bl t z = Qboth bl t y := by
  rw [Qboth_unfold ht hz, hg, hs]
  simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

/-- Gate-free unique-successor step for `Qlist` (chosen hypotheses). -/
theorem Qlist_eq_of_gateFree_step {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {z y : ℕ} (hz : 2 ≤ z)
    (hg : leafGatesChosen bl 38 t 2 1 (z - 2) = [])
    (hs : leafSuccChosen bl 38 t 2 1 (z - 2) = [y]) :
    Qlist bl t z = Qlist bl t y := by
  rw [Qlist_unfold ht hz, hg, hs]
  simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

/-- Gate-free unique-successor step for both lists at once, with explicit
chosen hypotheses (see the note above). -/
theorem Q_eq_of_gateFree_step {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {z y : ℕ} (hz : 2 ≤ z)
    (hg : leafGates bl 38 t 2 1 (z - 2) = [])
    (hs : leafSuccs bl 38 t 2 1 (z - 2) = [y])
    (hgC : leafGatesChosen bl 38 t 2 1 (z - 2) = [])
    (hsC : leafSuccChosen bl 38 t 2 1 (z - 2) = [y]) :
    Qboth bl t z = Qboth bl t y ∧ Qlist bl t z = Qlist bl t y :=
  ⟨Qboth_eq_of_gateFree_step ht hz hg hs,
   Qlist_eq_of_gateFree_step ht hz hgC hsC⟩

/-- Gated step for `Qboth`: gates exactly `[B]`, successor exactly `B`. -/
theorem Qboth_eq_cons_of_leaf {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {z B : ℕ} (hz : 2 ≤ z)
    (hg : leafGates bl 38 t 2 1 (z - 2) = [B])
    (hs : leafSuccs bl 38 t 2 1 (z - 2) = [B]) :
    Qboth bl t z = [B] ++ Qboth bl t B := by
  rw [Qboth_unfold ht hz, hg, hs]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- Gated step for `Qlist` (chosen hypotheses). -/
theorem Qlist_eq_cons_of_leaf {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {z B : ℕ} (hz : 2 ≤ z)
    (hg : leafGatesChosen bl 38 t 2 1 (z - 2) = [B])
    (hs : leafSuccChosen bl 38 t 2 1 (z - 2) = [B]) :
    Qlist bl t z = [B] ++ Qlist bl t B := by
  rw [Qlist_unfold ht hz, hg, hs]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- Gated step for both lists at once, with explicit chosen hypotheses. -/
theorem Q_eq_cons_of_leaf {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true) {z B : ℕ} (hz : 2 ≤ z)
    (hg : leafGates bl 38 t 2 1 (z - 2) = [B])
    (hs : leafSuccs bl 38 t 2 1 (z - 2) = [B])
    (hgC : leafGatesChosen bl 38 t 2 1 (z - 2) = [B])
    (hsC : leafSuccChosen bl 38 t 2 1 (z - 2) = [B]) :
    Qboth bl t z = [B] ++ Qboth bl t B ∧
    Qlist bl t z = [B] ++ Qlist bl t B :=
  ⟨Qboth_eq_cons_of_leaf ht hz hg hs, Qlist_eq_cons_of_leaf ht hz hgC hsC⟩

end CollatzConjecture.SelectiveQlist

namespace CollatzConjecture.SelectiveQlist

open TriplingLowClockTree (NCover)

/-- Structural equality test for cover trees (no `DecidableEq` instance
is landed for `NCover`); enables `decide +kernel` leaf extraction. -/
def eqNCover : NCover → NCover → Bool
  | .word w, .word w' => w == w'
  | .fork p l r, .fork p' l' r' => p == p' && l == l' && r == r'
  | .two l r, .two l' r' => eqNCover l l' && eqNCover r r'
  | .three l m r, .three l' m' r' =>
      eqNCover l l' && eqNCover m m' && eqNCover r r'
  | _, _ => false

theorem eqNCover_iff {a b : NCover} : eqNCover a b = true ↔ a = b := by
  induction a generalizing b with
  | word w =>
    cases b with
    | word w' => simp [eqNCover]
    | fork p l r => simp [eqNCover]
    | two l r => simp [eqNCover]
    | three l m r => simp [eqNCover]
  | fork p l r =>
    cases b with
    | word w' => simp [eqNCover]
    | fork p' l' r' => simp [eqNCover, and_assoc]
    | two l' r' => simp [eqNCover]
    | three l' m' r' => simp [eqNCover]
  | two l r hl hr =>
    cases b with
    | word w' => simp [eqNCover]
    | fork p l' r' => simp [eqNCover]
    | two l' r' => simp [eqNCover, hl, hr]
    | three l' m' r' => simp [eqNCover]
  | three l m r hl hm hr =>
    cases b with
    | word w' => simp [eqNCover]
    | fork p l' r' => simp [eqNCover]
    | two l' r' => simp [eqNCover]
    | three l' m' r' => simp [eqNCover, hl, hm, hr, and_assoc]

instance : DecidableEq NCover := fun a b =>
  if h : eqNCover a b = true then isTrue (eqNCover_iff.mp h)
  else isFalse (fun hab => h (eqNCover_iff.mpr hab))

end CollatzConjecture.SelectiveQlist

#print axioms CollatzConjecture.SelectiveQlist.queried_iff_mem_Qboth
