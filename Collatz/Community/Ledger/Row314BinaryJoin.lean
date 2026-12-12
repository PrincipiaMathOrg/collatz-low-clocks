import Collatz.Community.Ledger.Original54HeightOneBook

/-! A certificate for equality of two shortcut-invariant labels under a
pointwise hypothesis. The two arms need only agree on a common refinement.
Every leaf is checked by equality of affine iterates, including the slope. -/
namespace CollatzConjecture.Row314BinaryJoin
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

structure Port where
  r : ℕ
  p : ℕ
  a : ℕ
  s : ℕ

def Good (P H X : ℕ → Prop) (e : Port) : Prop :=
  ∀ m, H (e.r+e.p*m) → (X (e.r+e.p*m) ↔ P (e.a+e.s*m))

def Fits (e : Port) (r p : ℕ) : Prop :=
  r=e.r+e.p*((r-e.r)/e.p) ∧ p=e.p*(p/e.p)

instance (e : Port) (r p : ℕ) : Decidable (Fits e r p) := by unfold Fits;infer_instance

def base (e : Port) (r : ℕ) := e.a+e.s*((r-e.r)/e.p)
def step (e : Port) (p : ℕ) := e.s*(p/e.p)

theorem restrict {P H X : ℕ → Prop} {e : Port} (ok : Good P H X e) {r p : ℕ}
    (hit : Fits e r p) (k : ℕ) (h : H (r+p*k)) :
    X (r+p*k) ↔ P (base e r+step e p*k) := by
  let m := (r-e.r)/e.p+p/e.p*k
  have he : r+p*k=e.r+e.p*m := by
    dsimp [m]
    rw [Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc,←hit.1,←hit.2]
  have ha : base e r+step e p*k=e.a+e.s*m := by
    unfold base step; dsimp [m]; ring
  rw [he,ha]
  exact ok m (he ▸ h)

theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (i x : ℕ) :
    P x ↔ P (shortcutStep^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

theorem matchLabels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {i j a b s t : ℕ} (hit : pair i j a b s t) (m : ℕ) :
    P (a+s*m) ↔ P (b+t*m) := by
  have u:=labels inv i (a+s*m)
  rw [lift hit m] at u
  exact u.trans (labels inv j _).symm

inductive Tree where
  | leaf (i : ℕ) (l r : Port)
  | fork (even odd : Tree)

def Ready (P H X Y : ℕ → Prop) : Tree → Prop
  | .leaf _ a b => Good P H X a ∧ Good P H Y b
  | .fork l r => Ready P H X Y l ∧ Ready P H X Y r

def check (r p : ℕ) : Tree → Bool
  | .leaf i a b => decide (Fits a r p ∧ Fits b r p ∧
      pair i i (base a r) (base b r) (step a p) (step b p))
  | .fork l u => check r (2*p) l && check (r+p) (2*p) u

def Result (H X Y : ℕ → Prop) (r p : ℕ) :=
  ∀ k, H (r+p*k) → (X (r+p*k) ↔ Y (r+p*k))

theorem fork {H X Y : ℕ → Prop} {r p : ℕ} (l : Result H X Y r (2*p))
    (u : Result H X Y (r+p) (2*p)) : Result H X Y r p := by
  intro k
  by_cases h : k%2=0
  · rw [show r+p*k=r+2*p*(k/2) by
          calc
            _ = r+p*(2*(k/2)) := congrArg (fun t => r+p*t) (by omega)
            _ = _ := by ring]
    exact l _
  rw [show r+p*k=r+p+2*p*(k/2) by
        calc
          _ = r+p*(1+2*(k/2)) := congrArg (fun t => r+p*t) (by omega)
          _ = _ := by ring]
  exact u _

theorem sound {P H X Y : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (r p : ℕ) (t : Tree) (ok : check r p t = true) (ready : Ready P H X Y t) :
    Result H X Y r p := by
  induction t generalizing r p with
  | leaf i a b =>
    simp only [check,decide_eq_true_eq] at ok
    change Good P H X a ∧ Good P H Y b at ready
    intro k h
    exact (restrict ready.1 ok.1 k h).trans
      ((matchLabels inv ok.2.2 k).trans (restrict ready.2 ok.2.1 k h).symm)
  | fork l u ih jh =>
    simp only [check,Bool.and_eq_true] at ok
    change Ready P H X Y l ∧ Ready P H X Y u at ready
    exact fork (ih _ _ ok.1 ready.1) (jh _ _ ok.2 ready.2)

#print axioms restrict
#print axioms matchLabels
#print axioms fork
#print axioms sound
end CollatzConjecture.Row314BinaryJoin
