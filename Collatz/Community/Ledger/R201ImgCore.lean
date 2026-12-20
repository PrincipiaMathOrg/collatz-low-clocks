-- R=201 mod512 forest assembly (part lean-2147063d1c54; payload
-- n-a8c386b81f, pool n-9cc7af5aae translated f201=f457-(s/2,0),
-- kelvinleung component method; H2/R73/R969/R329 pattern).
-- Verification/formalization only, not a new mechanism. No callback
-- is discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via pay_if_original,
-- and deusalter lean-55665fb21bb7 / kelvinleung lean-5e87057a20e0
-- are not duplicated.
-- Efficiency: endpoint-label (imgBits) checker. Helper endpoints
-- runFull128 f / runFull128 (up f) are stored once in a balanced
-- tree; per leaf hop only d<=26 img refinement steps are evaluated
-- in kernel decide, instead of two runFull128 evaluations over
-- sub f r p (avg ~85 fsteps each). Profile: 25-leaf segment
-- img 2-3s vs leafCheckFast 12s contended.
import Collatz.Community.Ledger.R201HelperIndex

namespace R201Forest

/-- Endpoint-label refinement step: label `f` (odd slope) at child
    cylinder bit `bit`. -/
def img (f : Form) (bit : Nat) : Form :=
  if (f.1 + bit * f.2) % 2 = 1 then ((3*(f.1 + bit * f.2)+1)/2, 3*f.2)
  else ((f.1 + bit * f.2)/2, f.2)

theorem img_slope_odd {f : Form} {bit : Nat} (h : f.2 % 2 = 1) :
    (img f bit).2 % 2 = 1 := by
  unfold img
  split
  · show (3 * f.2) % 2 = 1; omega
  · exact h

theorem eval_img {f : Form} {bit w : Nat} (_h : f.2 % 2 = 1) :
    eval (img f bit) w = T (eval f (bit + 2 * w)) := by
  have e1 : f.1 + f.2 * (bit + 2 * w) = (f.1 + bit * f.2) + 2 * (f.2 * w) := by
    rw [Nat.mul_add, Nat.mul_comm f.2 bit, ← Nat.mul_assoc, Nat.mul_comm f.2 2, Nat.mul_assoc]
    omega
  by_cases hy : (f.1 + bit * f.2) % 2 = 1
  · have hpar : (f.1 + f.2 * (bit + 2 * w)) % 2 ≠ 0 := by rw [e1]; omega
    simp only [img, eval, T, hy, hpar, ite_true, ite_false]
    rw [e1]
    have e2 : 3 * f.2 * w = 3 * (f.2 * w) := by rw [Nat.mul_assoc]
    omega
  · have hpar : (f.1 + f.2 * (bit + 2 * w)) % 2 = 0 := by rw [e1]; omega
    simp only [img, eval, T, hy, hpar, ite_true, ite_false]
    rw [e1]
    omega

/-- Refine an endpoint label along dyadic bits (LSB first). -/
def imgBits : Nat -> Nat -> Form -> Form
  | 0, _, f => f
  | d + 1, r, f => imgBits d (r / 2) (img f (r % 2))

theorem eval_imgBits : ∀ (d r : Nat) {f : Form} (w : Nat),
    r < 2 ^ d -> f.2 % 2 = 1 ->
    eval (imgBits d r f) w = iter d (eval f (r + 2 ^ d * w))
  | 0, r, f, w, hr, _ => by
      have : r = 0 := by simpa using hr
      subst this; simp [imgBits, iter]
  | d + 1, r, f, w, hr, h => by
      have hr' : r / 2 < 2 ^ d := by
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
        omega
      have ih := eval_imgBits d (r / 2) (f := img f (r % 2)) w hr' (img_slope_odd h)
      show eval (imgBits d (r / 2) (img f (r % 2))) w = _
      rw [ih, eval_img h]
      have e : r % 2 + 2 * (r / 2 + 2 ^ d * w) = r + 2 ^ (d + 1) * w := by
        have hdm := Nat.div_add_mod r 2
        have hpow : 2 ^ (d + 1) * w = 2 * (2 ^ d * w) := by
          rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
        omega
      rw [e]
      rfl

theorem iter_succ_right : ∀ (n x : Nat), iter (n + 1) x = T (iter n x)
  | 0, x => rfl
  | n + 1, x => by
      show iter (n + 1) (T x) = T (iter n (T x))
      exact iter_succ_right n (T x)

theorem iter_add : ∀ (m n x : Nat), iter (m + n) x = iter m (iter n x)
  | 0, n, x => by simp [iter]
  | m + 1, n, x => by
      have h : m + 1 + n = (m + n) + 1 := by omega
      rw [h, iter_succ_right, iter_succ_right, iter_add m n x]

/-- Buyer endpoint labels, decide-checked against runFull below. -/
def baseB : Form × Form :=
  ((111580992047,282429536481), (1004228928422,2541865828329))

theorem baseB_eq : baseB = (runFull 128 Bform, runFull 128 (up Bform)) := by
  decide +kernel

theorem baseB_slope_odd :
    baseB.1.2 % 2 = 1 ∧ baseB.2.2 % 2 = 1 := by decide +kernel

/-- Balanced tree over stored helper endpoint pairs. -/
inductive ETree
  | leaf (n : Nat) (s : List (Form × Form))
  | node (n : Nat) (l r : ETree)

def ETree.size : ETree -> Nat
  | .leaf n _ => n
  | .node n _ _ => n

def ETree.flatten : ETree -> List (Form × Form)
  | .leaf _ s => s
  | .node _ l r => l.flatten ++ r.flatten

def ETree.get : ETree -> Nat -> Form × Form
  | .leaf _ s, i => s.getD i ((0, 0), (0, 0))
  | .node _ l r, i => if i < l.size then l.get i else r.get (i - l.size)

def ETree.wf : ETree -> Bool
  | .leaf n s => n == s.length
  | .node n l r => (n == l.size + r.size) && l.wf && r.wf

inductive ETree.WF : ETree -> Prop
  | leaf {n : Nat} {s : List (Form × Form)} (h : n = s.length) :
      ETree.WF (.leaf n s)
  | node {n : Nat} {l r : ETree} (h : n = l.size + r.size)
      (hl : ETree.WF l) (hr : ETree.WF r) : ETree.WF (.node n l r)

theorem ETree.wf_of_wfBool : ∀ {t : ETree}, t.wf = true -> ETree.WF t
  | .leaf n s, h => ETree.WF.leaf (by simpa [ETree.wf] using h)
  | .node n l r, h => by
      simp only [ETree.wf, Bool.and_eq_true, beq_iff_eq] at h
      exact ETree.WF.node h.1.1 (ETree.wf_of_wfBool h.1.2)
        (ETree.wf_of_wfBool h.2)

theorem ETree.size_eq_flatten_length {t : ETree} (h : ETree.WF t) :
    t.size = t.flatten.length := by
  induction h with
  | leaf h => exact h
  | node h _ _ ihl ihr =>
      simp only [ETree.size, ETree.flatten, List.length_append]
      omega

theorem ETree.get_eq_getD_flatten {t : ETree} (h : ETree.WF t) :
    ∀ i, i < t.size -> t.get i = t.flatten.getD i ((0, 0), (0, 0)) := by
  induction h with
  | leaf h =>
      intro i _
      rfl
  | @node n l r hn hl hr ihl ihr =>
      intro i hi
      have hlenl : l.size = l.flatten.length :=
        ETree.size_eq_flatten_length hl
      have hlenr : r.size = r.flatten.length :=
        ETree.size_eq_flatten_length hr
      simp only [ETree.size] at hi
      unfold ETree.get ETree.flatten
      by_cases hlt : i < l.size
      · rw [if_pos hlt, getD_append_left _ _ _ _ (by omega)]
        exact ihl i hlt
      · rw [if_neg hlt]
        rw [getD_append_right _ _ _ _ (by omega)]
        have hsub : i - l.flatten.length = i - l.size := by omega
        rw [hsub]
        exact ihr (i - l.size) (by omega)

#print axioms eval_imgBits
end R201Forest
