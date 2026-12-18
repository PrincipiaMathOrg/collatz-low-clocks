import Collatz.Ledger.PowerBoundaryQuartet

/-!
# Directed paths with a certified list of exceptions

Empty leaves are accepted exactly on listed residue classes. A
failure outside the list therefore has a target with a positive
address at the actual price. Every such source appears on the
integer list recovered from that address.
-/
namespace CollatzConjecture.PowerBoundaryPaths
open PowerPairTransfer
open PowerPairDirected (Run pass)
open PowerPairMultiplicity (readers slots)
open PowerPairTrace (Uses)
open PowerBoundaryQuartet (Separated Isolated)
open ThreeHeightSixGateCertificates (Form value)
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000

variable {L : List ℕ} {M x y r n d : ℕ} {P : ℕ → Prop}
  {S : Plan} {t : Tree} {f : Form}

def sorted (M : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, c::cs => decide (a≤c ∧ c+4≤M) && sorted M (c+4) cs

def Skip (M : ℕ) (L : List ℕ) (i : ℕ) := i%M ∈ L

theorem range (ok : sorted M r L=true) (p : x∈L) :
    r≤x ∧ x+4≤M := by
  induction L generalizing r with
  | nil => simp at p
  | cons h t ih =>
    rw [sorted,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    rcases List.mem_cons.mp p with rfl|m
    · exact ok.1
    have q:=ih ok.2 m
    omega

theorem apart (ok : sorted M r L=true) (a : x∈L) (b : y∈L) (sm : x<y) :
    x+4 ≤ y := by
  induction L generalizing r with
  | nil => simp at a
  | cons h t ih =>
    rw [sorted,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    rcases List.mem_cons.mp a with e|p
    · rcases List.mem_cons.mp b with k|q
      · omega
      have m:=range ok.2 q
      omega
    rcases List.mem_cons.mp b with k|q
    · have m:=range ok.2 p
      omega
    exact ih ok.2 p q

theorem isolated (ok : sorted M 0 L=true) : Isolated (Skip M L) := by
  apply PowerBoundaryQuartet.separated
  intro i j a b sm
  have ri:=range ok a
  have rj:=range ok b
  have ix:=Nat.mod_add_div i M
  have jx:=Nat.mod_add_div j M
  by_cases t : i/M=j/M
  · rw [t] at ix
    exact (by have e:=apart ok a b (by omega); omega)
  have z : M*(i/M+1) ≤ M*(j/M) :=
    Nat.mul_le_mul_left M (Nat.lt_of_le_of_ne (Nat.div_le_div_right sm.le) t)
  rw [Nat.mul_add,Nat.mul_one] at z
  omega

def valid (M : ℕ) (L : List ℕ) (S : Plan) (f : Form) : Tree → Bool
  | .leaf _ [] => decide (f.slope=M ∧ f.constant%M ∈ L)
  | .leaf k (u::cs) => pass S f k (u::cs)
  | .node a b c => valid M L S (child f 0) a &&
      valid M L S (child f 1) b && valid M L S (child f 2) c

theorem branch {x y z : Tree} (a : valid M L S (child f 0) x=true)
    (b : valid M L S (child f 1) y=true) (c : valid M L S (child f 2) z=true) :
    valid M L S f (.node x y z)=true := by simp [valid,a,b,c]

theorem failure (left : 0<S.source.left.slope) (right : 0<S.target.right.slope)
    (inv : Inv P) (p : 0<f.slope) (ok : valid M L S f t=true) (n : ℕ)
    (keep : ¬Skip M L (value f n)) (bad : ¬Run S.source P (value f n)) :
    ∃ d, value f n ∈ readers f d t ∧ 0<d ∧ d<value S.bound (value f n) ∧
      ¬Run S.target P d := by
  induction t generalizing n f with
  | leaf k cs =>
    cases cs with
    | nil =>
      rw [valid,decide_eq_true_eq] at ok
      exact (keep (by unfold Skip value;rw [ok.1,Nat.add_mul_mod_self_left];exact ok.2)).elim
    | cons a cs =>
      have w : PowerPairDirected.verify S f (.leaf k (a::cs))=true := ok
      obtain ⟨d,u,c,e,g⟩:=PowerPairDirected.failure inv w n bad
      exact ⟨d,PowerPairMultiplicity.used left right p w u,c,e,g⟩
  | node a b c la lb lc =>
    simp only [valid,Bool.and_eq_true_iff] at ok
    have pos (r : ℕ) : 0 < (child f r).slope := Nat.mul_pos (by decide : 0<3) p
    have move (r : ℕ) (e : n=r+3*(n/3)) : value f n=value (child f r) (n/3) := by
      rw [decompose,←e]
    rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with e|e|e
    · rw [move 0 (by omega)] at keep bad ⊢
      obtain ⟨d,u,h⟩:=la (pos 0) ok.1.1 (n/3) keep bad
      exact ⟨d,by simp only [readers,List.mem_append];exact .inl (.inl u),h⟩
    · rw [move 1 (by omega)] at keep bad ⊢
      obtain ⟨d,u,h⟩:=lb (pos 1) ok.1.2 (n/3) keep bad
      exact ⟨d,by simp only [readers,List.mem_append];exact .inl (.inr u),h⟩
    rw [move 2 (by omega)] at keep bad ⊢
    obtain ⟨d,u,h⟩:=lc (pos 2) ok.2 (n/3) keep bad
    exact ⟨d,by simp only [readers,List.mem_append];exact .inr u,h⟩

def lost (A : Pair) (P : ℕ → Prop) (n : ℕ) := ¬Run A P n

theorem root (left : 0<S.source.left.slope) (right : 0<S.target.right.slope)
    (inv : Inv P) (ok : valid M L S ⟨0,1⟩ t=true)
    (keep : ¬Skip M L n) (bad : lost S.source P n) :
    ∃ d, n ∈ readers ⟨0,1⟩ d t ∧ 0<d ∧ d<value S.bound n ∧ lost S.target P d := by
  have w:=failure left right inv (f:=⟨0,1⟩) (by decide) ok n
  rw [show value ⟨0,1⟩ n=n by unfold value;simp] at w
  exact w keep bad

theorem frequency (left : 0<S.source.left.slope) (right : 0<S.target.right.slope)
    (inv : Inv P) (ok : valid M L S ⟨0,1⟩ t=true) (u v : Finset ℕ)
    (miss : ∀ n∈u, ¬Skip M L n ∧ lost S.source P n)
    (all : ∀ n∈u, ∀ d, 0<d → d<value S.bound n → lost S.target P d → d∈v) :
    u.card ≤ v.card*slots t := by
  let l := v.toList.flatMap (fun d => readers ⟨0,1⟩ d t)
  have incl : u ⊆ l.toFinset := by
    intro i h
    obtain ⟨d,m,p,b,f⟩:=root left right inv ok (miss i h).1 (miss i h).2
    have e:=all i h d p b f
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨d,Finset.mem_toList.mpr e,m⟩)
  have e : l.length=v.card*slots t := by
    unfold l
    rw [PowerPairMultiplicity.size,Finset.length_toList]
  have small : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  exact (Finset.card_le_card incl).trans (small.trans_eq e)

#print axioms range
#print axioms apart
#print axioms isolated
#print axioms branch
#print axioms failure
#print axioms root
#print axioms frequency
end CollatzConjecture.PowerBoundaryPaths
