import Collatz.Community.Ledger.RayFortyForest
import Collatz.Community.Ledger.Row314CertifiedBudgetRank

/-! # A release-independent API for affordable affine forest comparisons

Part lean-7a48f035eb71 (context n-9b289ae6e0). For any buyer ray `B z = b0 + s0 z`
(`0 < b0`) and any wallet `W : ℕ → ℕ`, three finite certificates imply the comparison
`∀ P, orbit-invariant P → Below W P (B z) → (P (B z) ↔ P (9 B z - 1))` for EVERY `z`:

1. normalization (`Linked.root`): an arm of the buyer (`B` or `9B-1`) matches a normalized affine
   vertex `a + s z` by `Original54HeightOneBook.pair` (equal shortcut iterates, equal slopes);
2. finite affordable affine graph connectivity (`Linked.hop`): an affine helper `a + s z` with
   `0 < a + s z`, `a + s z ≡ 1 (mod 9)` and `W (a + s z) < W (B z)` for all `z` (`Affordable`)
   whose two arms meet the current vertex and a new vertex (`joins`);
3. complete dyadic intersection (`Row314BinaryJoin.check 0 1 t`): on every leaf of a complete
   parity tree, the vertex reached from the `B`-arm and the vertex reached from the `9B-1`-arm
   meet (`pair`).

`comparison_of_linked` is the generic theorem, and `supports_of_linked` restates it as the
ledger's `Row314CertifiedBudgetRank.Supports W (B z) (W (B z))`, i.e. original `Paid`.
`Below` is the plain one-buyer hypothesis; the affordable helpers are discharged from it inside
the proof (`need_of_affordable`), so a multi-helper purchase is never confused with the
one-helper Source predicate. The wallet is arbitrary, so the API does not depend on any release
of the Row314 tariff: the H1 boundary forest of n-9b289ae6e0 instantiates it with
`b0 = 68078103705866386`, `s0 = 69331597085638656` and the original Batch wallet, once its
numeric pages land.

Comparison with `RayFortyForest`: `RayFortyLabelGraph.{Reach, Need, joins}` are exactly this
API at the single ray `⟨38935565222309650, 346266997912240128⟩` (`rayForty_reach_iff`,
`rayForty_need_iff`, `rayForty_joins_iff`, all `Iff.rfl`), and there the root pair depth is fixed
to 44. Its `build0`/`build1` books supply `Ready` directly with per-helper `Need` hypotheses,
while here `Need` is derived from wallet affordability and the buyer's own `Below`.
-/

namespace CollatzConjecture.AffineForestComparison
open Row314BinaryJoin (Port Good Tree Ready check Result sound matchLabels)
open Original54HeightOneBook (pair)
open ThreeLowPairRank (Q)

/-- A buyer ray `B z = b0 + s0 z`. -/
structure Ray where
  b0 : ℕ
  s0 : ℕ

def Ray.B (R : Ray) (z : ℕ) : ℕ := R.b0 + R.s0 * z

def arm (u : Bool) (x : ℕ) : ℕ := if u then 9*x-1 else x
def times (u : Bool) (s : ℕ) : ℕ := if u then 9*s else s

def Invariant (P : ℕ → Prop) : Prop := ∀ n, P n ↔ P (shortcutStep n)

/-- Every eligible comparison strictly cheaper than `x` in the wallet `W` holds for `P`. -/
def Below (W : ℕ → ℕ) (P : ℕ → Prop) (x : ℕ) : Prop :=
  ∀ c, 0 < c → c % 9 = 1 → W c < W x → Q P c

def X (R : Ray) (P : ℕ → Prop) (side : Bool) (z : ℕ) : Prop := P (arm side (R.B z))

def Need (P H : ℕ → Prop) (a s : ℕ) : Prop := ∀ z, H z → (P (a+s*z) ↔ P (9*(a+s*z)-1))

def Reach (R : Ray) (P H : ℕ → Prop) (side : Bool) (e : Port) : Prop :=
  ∀ z, H z → (X R P side z ↔ P (e.a+e.s*z))

/-- The buyer's own hypothesis, as a predicate on the ray parameter. -/
def H (W : ℕ → ℕ) (R : Ray) (P : ℕ → Prop) (z : ℕ) : Prop := Below W P (R.B z)

theorem expand (u : Bool) {a : ℕ} (pos : 0 < a) (s z : ℕ) :
    arm u (a+s*z) = arm u a + times u s * z := by
  cases u
  · rfl
  simp only [arm, times, ite_true]
  rw [Nat.mul_add, ← Nat.mul_assoc]; omega

theorem port {R : Ray} {P H : ℕ → Prop} {side : Bool} {a s : ℕ}
    (h : Reach R P H side ⟨0,1,a,s⟩) : Good P H (X R P side) ⟨0,1,a,s⟩ := by
  intro m
  simpa only [Nat.one_mul, Nat.zero_add] using h m

/-- Normalization: an arm of the buyer equals a normalized affine vertex label. -/
theorem root {R : Ray} {P H : ℕ → Prop} (inv : Invariant P) (pos : 0 < R.b0)
    (side : Bool) (i : ℕ) (e : Port) (ok : pair i 0 (arm side R.b0) e.a (times side R.s0) e.s) :
    Reach R P H side e := by
  intro z _
  have h := matchLabels inv ok z
  rw [← expand side pos] at h
  exact h

def joins (a s : ℕ) (u : Bool) (j : ℕ) (e f : Port) : Prop :=
  0 < a ∧ pair j 0 (arm u a) e.a (times u s) e.s ∧
    pair j 0 (arm (!u) a) f.a (times (!u) s) f.s

instance (a s : ℕ) (u : Bool) (j : ℕ) (e f : Port) : Decidable (joins a s u j e f) := by
  unfold joins; infer_instance

/-- One helper hop across a paid affine helper. -/
theorem hop {R : Ray} {P H : ℕ → Prop} (inv : Invariant P)
    {side : Bool} {e : Port} {a s : ℕ} (u : Bool) (j : ℕ) (f : Port)
    (prior : Reach R P H side e) (paid : Need P H a s) (ok : joins a s u j e f) :
    Reach R P H side f := by
  intro z hz
  obtain ⟨pos, le, ri⟩ := ok
  have l := matchLabels inv le z
  have r := matchLabels inv ri z
  rw [← expand u pos] at l
  rw [← expand (!u) pos] at r
  have bridge : P (arm u (a+s*z)) ↔ P (arm (!u) (a+s*z)) := by
    cases u
    · exact paid z hz
    · exact (paid z hz).symm
  exact (prior z hz).trans (l.symm.trans (bridge.trans r))

/-- An affine helper affordable below the buyer at every ray parameter. -/
def Affordable (W : ℕ → ℕ) (R : Ray) (a s : ℕ) : Prop :=
  ∀ z, 0 < a+s*z ∧ (a+s*z) % 9 = 1 ∧ W (a+s*z) < W (R.B z)

theorem need_of_affordable {W : ℕ → ℕ} {R : Ray} {P : ℕ → Prop} {a s : ℕ}
    (aff : Affordable W R a s) : Need P (H W R P) a s := by
  intro z below
  obtain ⟨pos, unit, cheap⟩ := aff z
  exact below _ pos unit cheap

/-- Finite affordable affine graph connectivity from one buyer arm. -/
inductive Linked (W : ℕ → ℕ) (R : Ray) (side : Bool) : Port → Prop
  | root (i : ℕ) (e : Port) :
      pair i 0 (arm side R.b0) e.a (times side R.s0) e.s → Linked W R side e
  | hop {e : Port} {a s : ℕ} (u : Bool) (j : ℕ) (f : Port) :
      Linked W R side e → Affordable W R a s → joins a s u j e f → Linked W R side f

theorem Linked.reach {W : ℕ → ℕ} {R : Ray} {side : Bool} {e : Port} (pos : 0 < R.b0)
    (link : Linked W R side e) {P : ℕ → Prop} (inv : Invariant P) :
    Reach R P (H W R P) side e := by
  induction link with
  | root i e ok => exact AffineForestComparison.root inv pos side i e ok
  | hop u j f _ aff ok ih => exact AffineForestComparison.hop inv u j f ih (need_of_affordable aff) ok

/-- Every leaf of the dyadic tree joins a normalized port linked from the `B`-arm with one
    linked from the `9B-1`-arm. -/
def LeafLinked (W : ℕ → ℕ) (R : Ray) : Tree → Prop
  | .leaf _ l r => l.r = 0 ∧ l.p = 1 ∧ Linked W R false l ∧ r.r = 0 ∧ r.p = 1 ∧ Linked W R true r
  | .fork a b => LeafLinked W R a ∧ LeafLinked W R b

theorem ready_of_linked {W : ℕ → ℕ} {R : Ray} (pos : 0 < R.b0) {P : ℕ → Prop}
    (inv : Invariant P) : ∀ t : Tree, LeafLinked W R t →
      Ready P (H W R P) (X R P false) (X R P true) t
  | .leaf _ l r, ⟨lr, lp, ll, rr, rp, rl⟩ => by
    obtain ⟨r0, p0, a0, s0⟩ := l
    obtain ⟨r1, p1, a1, s1⟩ := r
    simp only at lr lp rr rp
    subst lr lp rr rp
    exact ⟨port (ll.reach pos inv), port (rl.reach pos inv)⟩
  | .fork a b, ⟨la, lb⟩ => ⟨ready_of_linked pos inv a la, ready_of_linked pos inv b lb⟩

/-- The generic comparison: normalization, affordable affine connectivity and a complete
    dyadic intersection buy `B z` for every `z`. -/
theorem comparison_of_linked {W : ℕ → ℕ} {R : Ray} (pos : 0 < R.b0) (t : Tree)
    (ok : check 0 1 t = true) (links : LeafLinked W R t) :
    ∀ z P, Invariant P → Below W P (R.B z) → (P (R.B z) ↔ P (9 * R.B z - 1)) := by
  intro z P inv below
  have res := sound inv 0 1 t ok (ready_of_linked pos inv t links)
  have h := res z (by simpa [H] using below)
  simpa [X, arm] using h

/-- The same conclusion as the ledger's original `Paid`: `Supports W (B z) (W (B z))`. -/
theorem supports_of_linked {W : ℕ → ℕ} {R : Ray} (pos : 0 < R.b0) (t : Tree)
    (ok : check 0 1 t = true) (links : LeafLinked W R t) (z : ℕ) :
    Row314CertifiedBudgetRank.Supports W (R.B z) (W (R.B z)) :=
  fun P inv below => comparison_of_linked pos t ok links z P inv below

/-! ## Comparison with `RayFortyForest` -/

/-- The ray-40 forest ray. -/
def rayForty : Ray := ⟨38935565222309650, 346266997912240128⟩

theorem rayForty_reach_iff (P H' : ℕ → Prop) (side : Bool) (e : Port) :
    RayFortyLabelGraph.Reach P H' side e ↔ Reach rayForty P H' side e := Iff.rfl

theorem rayForty_need_iff (P H' : ℕ → Prop) (a s : ℕ) :
    RayFortyLabelGraph.Need P H' a s ↔ Need P H' a s := Iff.rfl

theorem rayForty_joins_iff (a s : ℕ) (u : Bool) (j : ℕ) (e f : Port) :
    RayFortyLabelGraph.joins a s u j e f ↔ joins a s u j e f := Iff.rfl

#print axioms comparison_of_linked
#print axioms supports_of_linked
#print axioms rayForty_reach_iff
end CollatzConjecture.AffineForestComparison
