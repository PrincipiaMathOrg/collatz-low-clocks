import Collatz.Community.Ledger.NativeProfileFlow

/-! Partial binary certificates for `NativeProfileFlow.Supported`.
A `PTree` is a `NativeUpperPathAPI.Tree` that may leave `gap` leaves. `pverify` checks every
paid leaf exactly as `NativeUpperPathAPI.verify` does, and `supported_of_covered` gives
`Supported` at every `z` that lies in a paid leaf (`Covered`). -/
namespace CollatzConjecture.NativeUpperPartial
open CollatzConjecture.NativeUpperPathAPI (Form check Wallet value upper)

inductive PTree where
  | done (path : List ℕ)
  | gap
  | fork (left right : PTree)

def pverify (pool : Array Form) (f g : Form) : ℕ → ℕ → PTree → Bool
  | r, h, .done path => check pool r h g f path
  | _, _, .gap => true
  | r, h, .fork l u => pverify pool f g r (h+1) l && pverify pool f g (r+2^h) (h+1) u

/-- `z` lies in a paid leaf of `t`, the root of `t` being the residue `r` modulo `2^h`. -/
def Covered : PTree → ℕ → ℕ → ℕ → Prop
  | .done _, r, h, z => ∃ k, z = r + 2^h*k
  | .gap, _, _, _ => False
  | .fork l u, r, h, z => Covered l r (h+1) z ∨ Covered u (r+2^h) (h+1) z

theorem pverify_fork {pool : Array Form} {f g : Form} {l u : PTree} {r h : ℕ}
    (hl : pverify pool f g r (h+1) l = true) (hu : pverify pool f g (r+2^h) (h+1) u = true) :
    pverify pool f g r h (.fork l u) = true := by
  change (pverify pool f g r (h+1) l && pverify pool f g (r+2^h) (h+1) u) = true
  rw [hl, hu]
  rfl

theorem psound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {pool : Array Form}
    {f g : Form} {z : ℕ} (budget : Wallet pool P z) (t : PTree) :
    ∀ {r h : ℕ}, pverify pool f g r h t = true → Covered t r h z →
      (P (value f z) ↔ P (value g z)) := by
  induction t with
  | done path =>
    intro r h ok hc
    obtain ⟨k, hk⟩ := hc
    subst hk
    exact NativeUpperPathAPI.chain inv ok k budget
  | gap =>
    intro r h _ hc
    exact hc.elim
  | fork l u il iu =>
    intro r h ok hc
    have ok' : (pverify pool f g r (h+1) l && pverify pool f g (r+2^h) (h+1) u) = true := ok
    obtain ⟨ol, ou⟩ := Bool.and_eq_true_iff.mp ok'
    rcases hc with hc | hc
    · exact il ol hc
    · exact iu ou hc

theorem supported_of_covered {fs : List Form} {b : Form} (pos : 0 < b.a)
    (eligible : ∀ {f}, f ∈ fs → NativeProfileFlow.Ready b.a b.s f.a f.s)
    {t : PTree} (ok : pverify fs.toArray b (upper b) 0 0 t = true)
    {z : ℕ} (hz : Covered t 0 0 z) : NativeProfileFlow.Supported (value b z) := by
  intro P inv fund
  have wallet : Wallet fs.toArray P z := by
    intro i
    have small : i.val < fs.length := by simpa using i.isLt
    have member : fs[i.val] ∈ fs := List.getElem_mem small
    have ready := eligible member
    have ap : 0 < fs[i.val].a := by
      have one := (ready 0).2.1
      simp only [Nat.mul_zero, Nat.add_zero] at one
      omega
    have paid : NativeUpperPathAPI.Q P (value fs[i.val] z) := fund _ (ready z)
    change 0 < fs.toArray[i.val].a ∧ NativeUpperPathAPI.Q P (value fs.toArray[i.val] z)
    simpa only [List.getElem_toArray] using And.intro ap paid
  have ans := psound inv wallet t ok hz
  simpa only [NativeUpperPathAPI.Q, NativeUpperPathAPI.upper_value pos] using ans

#print axioms supported_of_covered
end CollatzConjecture.NativeUpperPartial
