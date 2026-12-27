import Collatz.Community.Ledger.Row314OrientedBook

namespace CollatzConjecture.Row314JoinedBook
open ThreeLowPairRank (Q)
open TwoHelperBook (B D E row)
open Row314OrientedBook (Eligible)
open Row314TariffBottom (parent)
open private labels from Collatz.Community.Ledger.TwoHelperPath
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

/-- The disagreement of the two ends of a comparison is the parity of the other two disagreements. -/
theorem agreement {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b d e : ℕ} {a c : Bool} (path : TwoHelperPath.Path b d e a c) :
    Q P b ↔ (Q P d ↔ Q P e) := by
  obtain ⟨left,mid,right⟩ := path
  have x := labels inv left
  have y := labels inv mid
  have z := labels inv right
  cases a <;> cases c <;> simp [TwoHelperPath.limb,ThreeLowPairRank.Q] at x y z ⊢ <;> tauto

structure Chart where
  book : Fin 46
  perm : Fin 6
  offset : ℕ
  stride : ℕ

def charts : Fin 18 → Chart × Chart := ![
    (⟨0,2,79,81⟩,⟨21,2,2050082,2097152⟩),
    (⟨3,0,119183,524288⟩,⟨15,3,1491,6561⟩),
    (⟨5,0,46941,524288⟩,⟨15,2,142744,1594323⟩),
    (⟨7,0,26241,65536⟩,⟨14,4,10,27⟩),
    (⟨7,0,2092757,4194304⟩,⟨15,4,13,27⟩),
    (⟨7,0,485801,524288⟩,⟨19,4,25,27⟩),
    (⟨7,0,163784,524288⟩,⟨31,4,8,27⟩),
    (⟨11,4,0,1⟩,⟨12,4,0,8⟩),
    (⟨14,4,377,19683⟩,⟨42,0,1257,65536⟩),
    (⟨15,2,1557,2187⟩,⟨25,0,373371,524288⟩),
    (⟨15,2,2182,19683⟩,⟨33,0,58133,524288⟩),
    (⟨15,4,12440,19683⟩,⟨42,0,2650973,4194304⟩),
    (⟨15,2,6278,6561⟩,⟨44,1,501711,524288⟩),
    (⟨19,4,2079,19683⟩,⟨42,0,55377,524288⟩),
    (⟨22,4,955,4096⟩,⟨23,4,0,1⟩),
    (⟨25,2,47894,65536⟩,⟨26,2,0,1⟩),
    (⟨27,4,0,1⟩,⟨28,4,4,8⟩),
    (⟨31,4,442,19683⟩,⟨42,0,11784,524288⟩)]

def order : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]

def pick (j : Fin 3) (b d e : ℕ) := ![b,d,e] j

def base (a : Chart) (j : Fin 3) :=
  let r := row a.book
  let k := order a.perm j
  pick k r.b r.d r.e + pick k r.bs r.ds r.es * a.offset

def step (a : Chart) (j : Fin 3) :=
  let r := row a.book
  pick (order a.perm j) r.bs r.ds r.es * a.stride

def value (a : Chart) (j : Fin 3) (t : ℕ) := base a j + step a j*t

private theorem evaluate (a : Chart) (j : Fin 3) (t : ℕ) :
    value a j t = pick (order a.perm j) (B a.book (a.offset+a.stride*t))
      (D a.book (a.offset+a.stride*t)) (E a.book (a.offset+a.stride*t)) := by
  unfold value base step
  generalize order a.perm j = k
  fin_cases k <;> simp [pick,B,D,E] <;> ring

theorem eligible (a : Chart) (j : Fin 3) (t : ℕ) : Eligible (value a j t) := by
  obtain ⟨b,d,e,_⟩ := Row314OrientedBook.domain a.book (a.offset+a.stride*t)
  rw [evaluate]
  generalize order a.perm j = k
  fin_cases k <;> first | exact b | exact d | exact e

private theorem permuted {P : ℕ → Prop} {b d e : ℕ} (p : Fin 6)
    (eq : Q P b ↔ (Q P d ↔ Q P e)) :
    Q P (pick (order p 0) b d e) ↔ (Q P (pick (order p 1) b d e) ↔ Q P (pick (order p 2) b d e)) := by
  fin_cases p <;> simp [order,pick] <;> tauto

private theorem rearrange {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (a : Chart) (t : ℕ) : Q P (value a 0 t) ↔ (Q P (value a 1 t) ↔ Q P (value a 2 t)) := by
  have eq := agreement inv (TwoHelperBook.contacts a.book (a.offset+a.stride*t))
  simp only [evaluate]
  exact permuted a.perm eq

private theorem shared : ∀ i : Fin 18, let (a,b) := charts i
    base a 1=base b 1 ∧ step a 1=step b 1 ∧ base a 2=base b 2 ∧ step a 2=step b 2 ∧
    ((base a 0 < base b 0 ∧ step a 0 ≤ step b 0) ∨ (base b 0 < base a 0 ∧ step b 0 ≤ step a 0)) := by decide +kernel

def left (i : Fin 18) := value (charts i).1 0
def right (i : Fin 18) := value (charts i).2 0

/-- The two shared comparisons cancel even when neither can be purchased. -/
theorem transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (i : Fin 18) (t : ℕ) :
    Q P (left i t) ↔ Q P (right i t) := by
  obtain ⟨p,q,r,s,_⟩ := shared i
  have same1 : value (charts i).1 1 t=value (charts i).2 1 t :=
    congrArg₂ Nat.add p (congrArg (· * t) q)
  have same2 : value (charts i).1 2 t=value (charts i).2 2 t :=
    congrArg₂ Nat.add r (congrArg (· * t) s)
  have eq := rearrange inv (charts i).1 t
  rw [same1,same2] at eq
  exact eq.trans (rearrange inv (charts i).2 t).symm

theorem distinct (i : Fin 18) (t : ℕ) : left i t ≠ right i t := by
  obtain ⟨_,_,_,_,h⟩ := shared i
  rcases h with h | h
  · exact ((TwoHelperPath.affine_lt_iff ..).2 h t).ne
  exact ((TwoHelperPath.affine_lt_iff ..).2 h t).ne'

theorem strict (U : ℕ → Prop) (L : ℕ) (i : Fin 18) (t : ℕ) :
    Row314MiddleRaise.weight U L (left i t) ≠ Row314MiddleRaise.weight U L (right i t) := by
  intro eq
  exact distinct i t (Row314OrientedBook.weight_injective U L (eligible ..) (eligible ..) eq)

def Cut (W : ℕ → ℕ) (h : ℕ) : Prop := ∃ i : Fin 18, ∃ t,
  (parent h=left i t ∧ W (right i t)<W (left i t)) ∨
  (parent h=right i t ∧ W (left i t)<W (right i t))

private theorem source {n : ℕ} (h : Eligible n) : 0<n ∧ n%9=1 := by
  rcases h with h | ⟨h,_⟩ <;> omega

theorem cut_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} {h : ℕ}
    (hit : Cut W h) : Row314TariffBottom.Goal W P h := by
  obtain ⟨i,t,h⟩ := hit
  change TriplingAgreementBelowWith W P (parent _) → Q P (parent _)
  rcases h with ⟨eq,budget⟩ | ⟨eq,budget⟩ <;> rw [eq] <;> intro below
  · have s := source (eligible (charts i).2 0 t)
    exact (transfer inv i t).2 (below _ s.1 s.2 budget)
  have s := source (eligible (charts i).1 0 t)
  exact (transfer inv i t).1 (below _ s.1 s.2 budget)

#print axioms transfer
#print axioms strict
#print axioms cut_pay
end CollatzConjecture.Row314JoinedBook
