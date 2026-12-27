import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Nodup
namespace CollatzConjecture.BatchDistinctHelpers
variable (T W : ℕ → ℕ) (b : ℕ)
def limit := (W b+7)/9
abbrev Idx := {i : Fin (limit W b) // W (1+9*i.val)<W b}
abbrev V := Sum ℕ (Idx W b)
def caller (i : Idx W b) := 1+9*i.val.val
def link : V W b → V W b → Prop
  | .inl x,.inl y => x≠y ∧ (T x=y ∨ T y=x)
  | .inl x,.inr i | .inr i,.inl x => x=caller W b i ∨ x=9*caller W b i-1
  | .inr _,.inr _ => False
def graph : SimpleGraph (V W b) where
  Adj := link T W b
  symm := by
    constructor
    intro a c h
    cases a <;> cases c
    · exact ⟨h.1.symm,h.2.symm⟩
    · exact h
    · exact h
    · exact h
  loopless := ⟨by intro v;cases v with
                   | inl n=>exact fun h=>h.1 rfl
                   | inr i=>exact id⟩

def tag : V W b → Option (Idx W b)
  | .inl _=>none
  | .inr i=>some i
def helpers {v w} (p : (graph T W b).Walk v w) := p.support.filterMap (tag W b)

theorem bounded {v w} (walk : (graph T W b).Reachable v w) :
    ∃ p : (graph T W b).Walk v w, p.IsPath ∧ (helpers T W b p).Nodup ∧
      (helpers T W b p).length≤Fintype.card (Idx W b) ∧ Fintype.card (Idx W b)≤limit W b := by
  classical
  obtain ⟨p,hp⟩:=walk.exists_isPath
  have nd : (helpers T W b p).Nodup := by
    apply List.Nodup.filterMap _ hp.support_nodup
    intro x y j hx hy
    cases x <;> cases y <;> simp [tag] at hx hy ⊢ <;> subst_vars <;> rfl
  exact ⟨p,hp,nd,by simpa [Nat.card_eq_fintype_card] using nd.length_le_natCard,
    by simpa using Fintype.card_le_of_injective (Subtype.val : Idx W b → Fin (limit W b)) Subtype.val_injective⟩

def Uniform (x y : ℕ) := ∀ P : ℕ→Prop, (∀ n,P n↔P (T n)) →
  (∀ c,0<c → c%9=1 → W c<W b → (P c↔P (9*c-1))) → (P x↔P y)

theorem uniform_iff (floor : ∀ c,0<c → c%9=1 → c≤W c) (x y : ℕ) :
    Uniform T W b x y ↔ (graph T W b).Reachable (.inl x) (.inl y) := by
  classical
  constructor
  · intro u
    let G:=graph T W b
    let P:=fun n=>G.Reachable (.inl x) (.inl n)
    have law {a c : ℕ} (r : G.Reachable (.inl a) (.inl c)) : P a↔P c :=
      ⟨fun z=>z.trans r, fun z=>z.trans r.symm⟩
    apply (u P ?_ ?_).mp (.refl _)
    · intro n;apply law
      by_cases e:n=T n
      · rw [←e]
      · apply SimpleGraph.Adj.reachable
        exact ⟨e,Or.inl rfl⟩
    · intro c pos unit small
      have raw:=lt_of_le_of_lt (floor c pos unit) small
      have lim : c/9<limit W b := by unfold limit;omega
      have form : 1+9*(c/9)=c := by omega
      let i : Idx W b := ⟨⟨c/9,lim⟩,by change W (1+9*(c/9))<W b; rwa [form]⟩
      have eq : caller W b i=c := form
      apply law
      have left : G.Adj (.inl c) (.inr i) := Or.inl eq.symm
      have right : G.Adj (.inr i) (.inl (9*c-1)) := Or.inr (by rw [eq])
      exact left.reachable.trans right.reachable
  · intro reach P inv pay
    let Q : V W b → Prop := Sum.elim P (fun i=>P (caller W b i))
    have edge {v w} (a : (graph T W b).Adj v w) : Q v↔Q w := by
      have atHelper (i : Idx W b) := pay (caller W b i) (by unfold caller;omega)
        (by unfold caller;omega) i.property
      cases v with
      | inl m=>
        cases w with
        | inl n=>
          rcases a.2 with e|e
          · exact e ▸ inv m
          · exact e ▸ (inv n).symm
        | inr i=>rcases a with e|e <;> subst m;exact Iff.rfl;exact (atHelper i).symm
      | inr i=>
        cases w with
        | inl n=>rcases a with e|e <;> subst n;exact Iff.rfl;exact atHelper i
        | inr j=>exact False.elim a
    have follow {v w} (p : (graph T W b).Walk v w) : Q v↔Q w := by
      induction p with
      | nil=>rfl
      | cons h _ ih=>exact (edge h).trans ih
    exact reach.elim follow
#print axioms bounded
#print axioms uniform_iff
end CollatzConjecture.BatchDistinctHelpers
