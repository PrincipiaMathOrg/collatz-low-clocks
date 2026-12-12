import Collatz.Community.Ledger.OriginalCenteredPairAndTowerReturn

/-! # Exact first independent meetings along a 128-step earlier-index chain

All meeting clocks on the chain come from a single seed. Two different
predecessors of the same nonperiodic state certify the componentwise
first meeting of two ordinary paths.
-/
namespace CollatzConjecture.OriginalCenteredReturnWitness

open Function OriginalCenteredPairAndTowerReturn
open OriginalOddForwardTransfer (Unmerged)
open private apart cycle from Collatz.Community.Ledger.OriginalOddForwardTransfer
open private combine from Collatz.Community.Ledger.OriginalCenteredPairAndTowerReturn
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 1200000

def FirstAt (x y r s : ℕ) : Prop :=
  (T^[r] x = T^[s] y) ∧ (∀ i j : ℕ, T^[i] x = T^[j] y → (r ≤ i ∧ s ≤ j))

private theorem unique_time {z w p q : ℕ} (aper : ∀ k>0, T^[k] w≠w)
    (a : T^[p] z=w) (b : T^[q] z=w) : p=q := by
  have exclude {l h : ℕ} (less : l<h) (lo : T^[l] z=w) (hi : T^[h] z=w) : False := by
    apply aper (h-l) (by omega)
    rw [←lo,←iterate_add_apply,Nat.sub_add_cancel less.le,hi,lo]
  rcases lt_trichotomy p q with less|same|more
  · exact (exclude less a b).elim
  · exact same
  · exact (exclude more b a).elim

/-- The two entries have immediate predecessors at clocks r,s. -/
theorem of_predecessors {x y w r s : ℕ} (aper : ∀ k>0, T^[k] w≠w)
    (left : T^[r+1] x=w) (right : T^[s+1] y=w) (split : T^[r] x≠T^[s] y) :
    FirstAt x y (r+1) (s+1) := by
  have no_early {X Y R S i j : ℕ} (A : T^[R+1] X=w) (B : T^[S+1] Y=w)
      (sep : T^[R] X≠T^[S] Y) (eqn : T^[i] X=T^[j] Y) : R+1 ≤ i := by
    by_contra! early
    have back : (R-i)+i=R := Nat.sub_add_cancel (by omega)
    have arrive : T^[(R-i)+1] (T^[j] Y)=w := by
      rw [←eqn,←iterate_add_apply,show R-i+1+i=R+1 by omega,A]
    have other : T^[(R-i)+1+j] Y=w := by rw [iterate_add_apply T (R-i+1) j,arrive]
    have times:=unique_time aper other B
    apply sep
    calc
      T^[R] X = T^[R-i] (T^[i] X) := by rw [←iterate_add_apply,back]
      _ = T^[R-i+j] Y := by rw [eqn,←iterate_add_apply]
      _ = T^[S] Y := by rw [show R-i+j=S by omega]
  exact ⟨left.trans right.symm,fun i j h =>
    ⟨no_early left right split h,no_early right left (Ne.symm split) h.symm⟩⟩

private abbrev down (x : ℕ) : Prop := x=1 ∨ x=2 ∨ x=4 ∨ x=5 ∨ x=8 ∨ x=10

private theorem twenty (k : ℕ) (pos : 0<k) : T^[k] 20≠20 := by
  have closed {x : ℕ} (low : down x) : down (T x) := by
    rcases low with h|h|h|h|h|h <;> rw [h] <;> decide
  have stays (j : ℕ) : down (T^[j] 10) := by
    induction j with
    | zero => decide
    | succ _ ih => rw [iterate_succ_apply'];exact closed ih
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le pos
  rw [Nat.add_comm 1 j,iterate_succ_apply,show T 20=10 by decide]
  intro eqn
  have h:=stays j
  rw [eqn] at h
  exact (by decide : ¬down 20) h

def seed := label (9^128) 153
def index (h : ℕ) := label (8^h*9^(128-h)) 153

theorem chain {h : ℕ} (inside : h≤128) : Return seed (index h) (3*h) := by
  have first : label (9^h) (9^(128-h)*153)=seed := by
    unfold seed;rw [←combine,←pow_add,show h+(128-h)=128 by omega]
  have second : label (8^h) (9^(128-h)*153)=index h := by rw [←combine];rfl
  have hit:=power h (w:=9^(128-h)*153) (by positivity)
  rwa [first,second] at hit

theorem advance {B C lag r : ℕ} (h : Return B C lag) (a : Arm) (ge : 73≤r) :
    T^[r] (tip a B)=T^[r+lag] (tip a C) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le ge
  rw [show 73+k=k+73 by omega,show k+73+lag=k+(73+lag) by omega,
    iterate_add_apply T k 73,iterate_add_apply T k (73+lag),h a]

private def run : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x => run k (if x%2=0 then x/2 else (3*x+1)/2)

private theorem run_eq (k x : ℕ) : run k x=T^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [run,ih,iterate_succ_apply];simp only [shortcutStep,Nat.even_iff]

private theorem seed_values :
    T^[2600] (tip .original seed)=13 ∧ T^[2611] (tip .originalUpper seed)=40 ∧
    T^[2613] (tip .lower seed)=40 ∧ T^[2606] (tip .upper seed)=13 ∧
    T^[2621] (tip .adjacent seed)=1 ∧ T^[2622] (tip .sixteen seed)=2 := by
  simp only [←run_eq]
  decide +kernel

private theorem exact_pair {x y r s : ℕ} (lo : T^[r] x=13) (hi : T^[s] y=40) :
    FirstAt x y (r+1) (s+1) :=
  of_predecessors twenty (by rw [iterate_succ_apply',lo];decide)
    (by rw [iterate_succ_apply',hi];decide) (by rw [lo,hi];decide)

private theorem FirstAt.flip {x y r s : ℕ} (h : FirstAt x y r s) : FirstAt y x s r :=
  ⟨h.1.symm,fun i j eqn => ⟨(h.2 j i eqn.symm).2,(h.2 j i eqn.symm).1⟩⟩

/-- Both coordinates of each displayed clock pair are minimum over all
independent meetings, with the same child return already visible at 73. -/
theorem firsts {h : ℕ} (inside : h≤128) :
    FirstAt (index h) (9*index h-1) (2601+3*h) (2612+3*h) ∧
    FirstAt (4*index h-1) (64*index h-1) (2614+3*h) (2607+3*h) := by
  obtain ⟨one,nine,four,sixty,_,_⟩:=seed_values
  have here:=chain inside
  have lo:= (advance here .original (by decide : 73≤2600)).symm.trans one
  have hi:= (advance here .originalUpper (by decide : 73≤2611)).symm.trans nine
  have left:= (advance here .lower (by decide : 73≤2613)).symm.trans four
  have right:= (advance here .upper (by decide : 73≤2606)).symm.trans sixty
  have orig:=exact_pair lo hi
  have directed:=(exact_pair right left).flip
  simp only [tip,weight,offset,Nat.one_mul,Nat.sub_zero] at orig directed
  rw [show 2601+3*h=2600+3*h+1 by omega,show 2612+3*h=2611+3*h+1 by omega,
    show 2614+3*h=2613+3*h+1 by omega,show 2607+3*h=2606+3*h+1 by omega]
  exact ⟨orig,directed⟩

private theorem seed_unmerged : Unmerged seed := by
  obtain ⟨_,_,four,sixty,_,_⟩:=seed_values
  have left : T^[2620] (tip .lower seed)=1 := by
    rw [show (2620:ℕ)=7+2613 by decide,iterate_add_apply T 7 2613,four];decide
  have right : T^[2624] (tip .upper seed)=2 := by
    rw [show (2624:ℕ)=18+2606 by decide,iterate_add_apply T 18 2606,sixty];decide
  exact apart (k:=2618) left right

theorem unmerged {h : ℕ} (inside : h≤128) : Unmerged (index h) :=
  (chain inside).unmerged.mp seed_unmerged

/-- At the adjacent rule indexed by twice the same integer, the two
ordinary starts never meet with upper clock one ahead. -/
theorem adjacent_unmerged {h : ℕ} (inside : h≤128) (t : ℕ) :
    T^[t] (8*index h-1) ≠ T^[t+1] (16*index h-1) := by
  obtain ⟨_,_,_,_,low,high⟩:=seed_values
  have left:=(advance (chain inside) .adjacent (by decide : 73≤2621)).symm.trans low
  have right:=(advance (chain inside) .sixteen (by decide : 73≤2622)).symm.trans high
  intro touch
  let k:=2621+3*h
  have h₁ : T^[k] (8*index h-1)=1 := left
  have h₂ : T^[k+1] (16*index h-1)=2 := by
    rw [show k+1=2622+3*h by dsimp only [k];omega];exact right
  have carried:=congrArg (T^[k]) touch
  rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm k t,show k+(t+1)=t+(k+1) by omega,
    iterate_add_apply T t k,iterate_add_apply T t (k+1),h₁,h₂] at carried
  exact cycle t carried

#print axioms firsts
#print axioms unmerged
#print axioms adjacent_unmerged
end CollatzConjecture.OriginalCenteredReturnWitness
