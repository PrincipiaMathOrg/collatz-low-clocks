import Collatz.Community.Ledger.WalletAllIntegerPrice
namespace CollatzConjecture.WalletOffsetPeaks
open WalletInverseDebt (ones debt)

def offset (w : List Bool) : ℤ := (debt w:ℤ)-(3:ℤ)^ones w

theorem word_unique {w v : List Bool} (len : w.length=v.length)
    (o : ones w=ones v) (d : debt w=debt v) : w=v :=by
  induction w generalizing v with
  | nil=>cases v <;> simp_all
  | cons h w ih=>
    cases v with
    | nil=>simp at len
    | cons a v=>
      have ow : Odd (3^ones w):=Odd.pow (by decide : Odd 3)
      have ov : Odd (3^ones v):=Odd.pow (by decide : Odd 3)
      obtain ⟨i,ii⟩:=ow
      obtain ⟨j,jj⟩:=ov
      cases h <;> cases a <;> simp only [ones,debt,ite_true,ite_false,Bool.false_eq_true,Nat.add_zero,List.length_cons,List.cons.injEq] at o d len ⊢
      · exact ⟨trivial,ih (by omega) o (by omega)⟩
      · omega
      · omega
      · have kk:ones w=ones v:=by omega
        rw [kk] at d
        exact ⟨trivial,ih (by omega) kk (by omega)⟩

theorem offset_unique {w v : List Bool} (len : w.length=v.length)
    (o : ones w=ones v) (d : offset w=offset v) : w=v :=by
  apply word_unique len o
  unfold offset at d
  rw [o] at d
  omega

def Peak {α σ : Type*} (S : Finset α) (sig : α → σ) (grade : α → ℕ) (x : α) : Prop :=
  x∈S ∧ ∀ y∈S,sig y=sig x  →  grade y ≤ grade x

theorem level_le_peaks {α σ : Type*} (S : Finset α) (sig : α → σ) (grade : α → ℕ)
    [DecidableEq α] [DecidableEq σ] (unique : ∀ x∈S,∀ y∈S,sig x=sig y → grade x=grade y → x=y)
    (a : ℕ) (P : Finset α) (hp : ∀ x,Peak S sig grade x  →  x∈P) :
    (S.filter (fun x=>grade x=a)).card  ≤  P.card :=by
  classical
  have pick (x : α) (hx : x∈S) : ∃ z,Peak S sig grade z ∧ sig z=sig x:=by
    let F:=S.filter (fun y=>sig y=sig x)
    obtain ⟨z,hit,upper⟩:=Finset.exists_max_image F grade ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    obtain ⟨zs,ze⟩:=Finset.mem_filter.mp hit
    exact ⟨z,⟨zs,fun y ys yy=>upper _ (Finset.mem_filter.mpr ⟨ys,yy.trans ze⟩)⟩,ze⟩
  let f (x : α) := if h:x∈S then Classical.choose (pick x h) else x
  have spec (x : α) (h : x∈S) : Peak S sig grade (f x) ∧ sig (f x)=sig x:=by
    rw [show f x=Classical.choose (pick x h) by simp [f,h]]
    exact Classical.choose_spec (pick x h)
  apply Finset.card_le_card_of_injOn f
  · intro x h
    exact hp _ (spec x (Finset.mem_filter.mp h).1).1
  · intro x hx y hy eq
    obtain ⟨xs,xx⟩:=Finset.mem_filter.mp hx
    obtain ⟨ys,yy⟩:=Finset.mem_filter.mp hy
    exact unique x xs y ys ((spec x xs).2.symm.trans ((congrArg sig eq).trans (spec y ys).2)) (xx.trans yy.symm)

theorem word_peaks (S : Finset (List Bool)) (r a : ℕ) (len : ∀ w∈S,w.length=r)
    (P : Finset (List Bool)) (hp : ∀ w,Peak S offset ones w  →  w∈P) :
    (S.filter (fun w=>ones w=a)).card ≤ P.card :=
  level_le_peaks S offset ones (fun x hx y hy sig gr=>offset_unique ((len x hx).trans (len y hy).symm) gr sig) a P hp

#print axioms word_peaks
end CollatzConjecture.WalletOffsetPeaks
