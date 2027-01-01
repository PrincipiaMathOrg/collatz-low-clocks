import Collatz.Community.Ledger.Row314InvariantMixedPath
import Collatz.Community.Ledger.Row314CoupledMinimaClient

namespace CollatzConjecture.Row314PairedLabelCuts
open Row314CriticalOriginal (old)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open Row314OriginalPriceWindow (FirstOpposite)
open Row314InvariantMixedPath (ThreeCandidate SparseCandidate)

abbrev Inv (P : ℕ → Prop) := ∀ n, P n ↔ P (shortcutStep n)
abbrev Below := TriplingAgreementBelowWith

/-- A comparison is paid at one of the two actual minima. -/
private inductive PathCore (advance : ℕ → ℕ) (pays : ℕ → Prop) (m : ℕ) : ℕ → ℕ → Prop
  | refl (a) : PathCore advance pays m a a
  | step (a) : PathCore advance pays m a (advance a)
  | prior (a) : 0 < a → a < m → PathCore advance pays m 1 a
  | cheaper (a) : 0 < a → a % 9 = 1 → pays a → PathCore advance pays m a (9*a-1)
  | symm {a b} : PathCore advance pays m a b → PathCore advance pays m b a
  | trans {a b c} : PathCore advance pays m a b → PathCore advance pays m b c → PathCore advance pays m a c

private abbrev pays (x s a : ℕ) : Prop := old a < old x ∨ V a < V s

abbrev Path (m x s : ℕ) : ℕ → ℕ → Prop := PathCore shortcutStep (pays x s) m

namespace Path
variable {m x s : ℕ}

theorem refl (a : ℕ) : Path m x s a a := PathCore.refl a

theorem step (a : ℕ) : Path m x s a (shortcutStep a) := PathCore.step a

theorem prior (a : ℕ) (positive : 0 < a) (small : a < m) : Path m x s 1 a :=
  PathCore.prior a positive small

theorem cheaper (a : ℕ) (positive : 0 < a) (unit : a % 9 = 1)
    (price : old a < old x ∨ V a < V s) : Path m x s a (9*a-1) :=
  PathCore.cheaper a positive unit price

theorem symm {a b : ℕ} (path : Path m x s a b) : Path m x s b a := PathCore.symm path

theorem trans {a b c : ℕ} (left : Path m x s a b) (right : Path m x s b c) : Path m x s a c :=
  PathCore.trans left right

abbrev below {m x s : ℕ} := @PathCore.below shortcutStep (pays x s) m
@[elab_as_elim] abbrev brecOn {m x s : ℕ} := @PathCore.brecOn shortcutStep (pays x s) m
@[elab_as_elim] abbrev casesOn {m x s : ℕ} := @PathCore.casesOn shortcutStep (pays x s) m
@[elab_as_elim] abbrev «rec» {m x s : ℕ} := @PathCore.rec shortcutStep (pays x s) m
@[elab_as_elim] abbrev recOn {m x s : ℕ} := @PathCore.recOn shortcutStep (pays x s) m
@[elab_as_elim] abbrev below.casesOn {m x s : ℕ} := @PathCore.below.casesOn shortcutStep (pays x s) m
abbrev below.cheaper {m x s : ℕ} := @PathCore.below.cheaper shortcutStep (pays x s) m
abbrev below.prior {m x s : ℕ} := @PathCore.below.prior shortcutStep (pays x s) m
@[elab_as_elim] abbrev below.rec {m x s : ℕ} := @PathCore.below.rec shortcutStep (pays x s) m
abbrev below.refl {m x s : ℕ} := @PathCore.below.refl shortcutStep (pays x s) m
abbrev below.step {m x s : ℕ} := @PathCore.below.step shortcutStep (pays x s) m
abbrev below.symm {m x s : ℕ} := @PathCore.below.symm shortcutStep (pays x s) m
abbrev below.trans {m x s : ℕ} := @PathCore.below.trans shortcutStep (pays x s) m
end Path

theorem along {P : ℕ → Prop} {m x s a b : ℕ} (inv : Inv P) (first : FirstOpposite P m)
    (three : Below old P x) (sparse : Below V P s) (p : Path m x s a b) : P a ↔ P b := by
  induction p with
  | refl => exact Iff.rfl
  | step n => exact inv n
  | prior n pn small => exact (first.2.2 n pn small).symm
  | cheaper n pn ad price =>
    cases price with
    | inl h => exact three n pn ad h
    | inr h => exact sparse n pn ad h
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact l.trans r

def port (side : Bool) (b : ℕ) := if side then b else 9*b-1
def plus (x s d : ℕ) (u v w : Bool) := [1,port u x,port v s,port w d]
def minus (m x s d : ℕ) (u v w : Bool) := [m,port (!u) x,port (!v) s,port (!w) d]

/-- One physical path joins opposite labels under this orientation. -/
def Crosses (m x s d : ℕ) (u v w : Bool) :=
  ∃ a ∈ plus x s d u v w, ∃ b ∈ minus m x s d u v w, Path m x s a b

def Disagrees (m x s d : ℕ) :=
  ∃ P : ℕ → Prop, Inv P ∧ FirstOpposite P m ∧ Below old P x ∧ Below V P s ∧
    ¬Q P x ∧ ¬Q P s ∧ ¬Q P d

private theorem orient {P : ℕ → Prop} {a : ℕ} (bad : ¬Q P a) :
    ∃ u : Bool, (P (port u a) ↔ P 1) ∧ ¬(P (port (!u) a) ↔ P 1) := by
  classical
  unfold Q at bad
  by_cases eqn : P a ↔ P 1
  · exact ⟨true,eqn,fun hit => bad (eqn.trans hit.symm)⟩
  · refine ⟨false,?_,eqn⟩
    change P (9*a-1) ↔ P 1
    tauto

private theorem excludes {P : ℕ → Prop} {a : ℕ} (u : Bool)
    (lo : P (port u a)) (hi : ¬P (port (!u) a)) : ¬Q P a := by
  cases u with
  | true => exact fun same => hi (same.mp lo)
  | false => exact fun same => hi (same.mpr lo)

/-- Exact at an individual tuple, including all eight orientations. -/
theorem cut_iff {m x s d : ℕ} (pos : 0 < m) :
    Disagrees m x s d ↔ ∃ u v w, ¬Crosses m x s d u v w := by
  constructor
  · rintro ⟨P,inv,first,three,sparse,dx,ds,dd⟩
    obtain ⟨u,ux,nx⟩ := orient dx
    obtain ⟨v,vs,ns⟩ := orient ds
    obtain ⟨w,wd,nd⟩ := orient dd
    refine ⟨u,v,w,?_⟩
    rintro ⟨a,pa,b,pb,path⟩
    have yes : P a ↔ P 1 := by
      simp only [plus,List.mem_cons,List.not_mem_nil,or_false] at pa
      rcases pa with h|h|h|h <;> subst a
      · exact Iff.rfl
      · exact ux
      · exact vs
      · exact wd
    have no : ¬(P b ↔ P 1) := by
      simp only [minus,List.mem_cons,List.not_mem_nil,or_false] at pb
      rcases pb with h|h|h|h <;> subst b
      · exact first.2.1
      · exact nx
      · exact ns
      · exact nd
    exact no ((along inv first three sparse path).symm.trans yes)
  · rintro ⟨u,v,w,miss⟩
    let P := fun b => ∃ a ∈ plus x s d u v w, Path m x s a b
    have move {a b : ℕ} (p : Path m x s a b) : P a ↔ P b := by
      constructor
      · rintro ⟨c,h,q⟩; exact ⟨c,h,q.trans p⟩
      · rintro ⟨c,h,q⟩; exact ⟨c,h,q.trans p.symm⟩
    have yes (a) (mem : a ∈ plus x s d u v w) : P a := ⟨a,mem,.refl a⟩
    have no (b) (mem : b ∈ minus m x s d u v w) : ¬P b := by
      rintro ⟨a,pa,p⟩
      exact miss ⟨a,pa,b,mem,p⟩
    refine ⟨P,fun a => move (.step a),⟨pos,?_,fun a pa lt => (move (.prior a pa lt)).symm⟩,
      fun a pa ad price => move (.cheaper a pa ad (Or.inl price)),
      fun a pa ad price => move (.cheaper a pa ad (Or.inr price)),?_,?_,?_⟩
    · exact fun eqn => no m (by simp [minus]) (eqn.mpr (yes 1 (by simp [plus])))
    · exact excludes u (yes _ (by simp [plus])) (no _ (by simp [minus]))
    · exact excludes v (yes _ (by simp [plus])) (no _ (by simp [minus]))
    · exact excludes w (yes _ (by simp [plus])) (no _ (by simp [minus]))

theorem orbit (m x s n h : ℕ) : Path m x s n (shortcutStep^[h] n) := by
  induction h generalizing n with
  | zero => exact .refl n
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    exact (.step n : Path m x s n (shortcutStep n)).trans (ih (shortcutStep n))

/-- A strictly smaller positive ordinary ancestor excludes all eight choices, regardless
of the two original buyer prices. No ordinary horizon at the source is assumed. -/
theorem smaller_contact {m x s d y i j : ℕ} (py : 0 < y) (lt : y < m)
    (hit : shortcutStep^[i] m = shortcutStep^[j] y) (u v w : Bool) :
    Crosses m x s d u v w := by
  refine ⟨1,by simp [plus],m,by simp [minus],?_⟩
  exact ((Path.prior y py lt).trans (orbit m x s y j)).trans (hit ▸ (orbit m x s m i).symm)

#print axioms cut_iff
#print axioms smaller_contact
end CollatzConjecture.Row314PairedLabelCuts
