import Collatz.Community.Ledger.B09Visit

/-! A lexicographic descent for oriented pair comparisons.
D = A*x + (A-1)/2 - y is half the centered difference of B09Visit.
Only the full signed branch crossing to slope 1/3 is excluded in the
named envelope. The lemma does not assert closure of this envelope. -/
namespace CollatzConjecture.B09PairRank
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem center (y : ℕ) :
    2*(2*shortcutStep y+1)=(1+2*(y%2))*(2*y+1)+1 := by
  rcases show y%2=0 ∨ y%2=1 by omega with p|p
  · rw [shortcutStep_of_mod_two_eq_zero p,p];omega
  · rw [shortcutStep_of_mod_two_eq_one p,p];omega

theorem gap {x y A B D : ℕ} (pd : 0<D) (pb : 0<B)
    (slope : B*(1+2*(x%2))=A*(1+2*(y%2)))
    (old : 2*y+1+2*D=A*(2*x+1)) :
    ∃ E, 0<E ∧ 2*(shortcutStep y)+1+2*E=B*(2*(shortcutStep x)+1) ∧
      4*E+1=2*((1+2*(y%2))*D)+B := by
  have u := center x
  have v := center y
  let f := 1+2*(y%2)
  have core : 2*(B*(2*shortcutStep x+1))+1 =
      2*(2*shortcutStep y+1)+2*(f*D)+B := by
    calc
      _ = B*((1+2*(x%2))*(2*x+1)+1)+1 := by rw [←u];ring
      _ = B*(1+2*(x%2))*(2*x+1)+B+1 := by ring
      _ = f*(2*y+1+2*D)+B+1 := by rw [slope,old];unfold f;ring
      _ = _ := by unfold f;rw [v];ring
  have odd : B%2=1 := by
    have a := congrArg (fun n : ℕ => n%2) old
    have b := congrArg (fun n : ℕ => n%2) slope
    change (2*y+1+2*D)%2=(A*(2*x+1))%2 at a
    change (B*(1+2*(x%2)))%2=(A*(1+2*(y%2)))%2 at b
    rw [Nat.mul_mod A,show (2*x+1)%2=1 by omega,mul_one] at a
    rw [Nat.mul_mod B,Nat.mul_mod A,show (1+2*(x%2))%2=1 by omega,
      show (1+2*(y%2))%2=1 by omega,mul_one,mul_one] at b
    omega
  have b : (B*(2*shortcutStep x+1))%2=1 := by
    rw [Nat.mul_mod,odd,show (2*shortcutStep x+1)%2=1 by omega]
  have p : 0<f*D := by unfold f; positivity
  change ∃ E, 0<E ∧ 2*(shortcutStep y)+1+2*E=B*(2*(shortcutStep x)+1) ∧ 4*E+1=2*(f*D)+B
  exact ⟨(B*(2*shortcutStep x+1)-(2*shortcutStep y+1))/2,by omega,by omega,by omega⟩

def rank (y D : ℕ) : ℕ × ℕ := (y / D,D.factorization 2)

abbrev Below := Prod.Lex (α:=ℕ) (β:=ℕ) (· < ·) (· < ·)

theorem wellFounded : WellFounded Below := by
  exact (inferInstance : WellFoundedRelation (ℕ × ℕ)).wf

private theorem valuation {E D f : ℕ} (pe : 0<E) (pd : 0<D)
    (hf : f=1 ∨ f=3) (eq : 2*E=f*D) :
    E.factorization 2 < D.factorization 2 := by
  have h := congrArg (fun n : ℕ => n.factorization 2) eq
  change (2*E).factorization 2=(f*D).factorization 2 at h
  rw [Nat.factorization_mul (by decide) (by omega),
      Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ f by omega)] at h
  omega

theorem lex {D y E B : ℕ} (pd : 0<D) (pe : 0<E) (pb : 0<B)
    (diff : 4*E+1=2*((1+2*(y%2))*D)+B)
    (room : B=1 ∨ 2*((1+2*(y%2))*D)≤(y/D)*(B-1)) :
    Below (rank (shortcutStep y) E) (rank y D) := by
  let f := 1+2*(y%2)
  let m := y/D
  have hf : f=1 ∨ f=3 := by unfold f;omega
  have eq : 2*shortcutStep y=f*y+y%2 := by
    have h := center y
    change 2*(2*shortcutStep y+1)=f*(2*y+1)+1 at h
    rw [show f*(2*y+1)=2*(f*y)+f by ring] at h
    omega
  have le : 2*shortcutStep y<f*(m*D)+f*D := by
    have h : y < (m+1)*D := (Nat.div_lt_iff_lt_mul pd).mp (Nat.lt_succ_self _)
    have a := Nat.mul_le_mul_left f (show y+1≤(m+1)*D from h)
    rw [Nat.mul_add f y,mul_one, Nat.add_mul m 1,one_mul,Nat.mul_add f (m*D)] at a
    omega
  change 4*E+1=2*(f*D)+B at diff
  have delta : 2*(2*E)=2*(f*D)+(B-1) := by omega
  have main : 2*(2*(m*E))=2*(f*(m*D))+m*(B-1) := by
    rw [show 2*(2*(m*E))=m*(2*(2*E)) by ring,delta];ring
  unfold rank
  rcases room with hb|hb
  · subst B
    have e : 2*E=f*D := by omega
    have a : shortcutStep y/E < m+1 := by
      apply (Nat.div_lt_iff_lt_mul pe).mpr
      rw [Nat.add_mul m 1,one_mul]
      simp only [Nat.sub_self,mul_zero] at main
      omega
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with h|h
    · exact Prod.Lex.left _ _ h
    rw [h]
    exact Prod.Lex.right _ (valuation pe pd hf e)
  · apply Prod.Lex.left
    apply (Nat.div_lt_iff_lt_mul pe).mpr
    change 2*(f*D) ≤ m*(B-1) at hb
    change shortcutStep y < m*E
    omega

#print axioms lex

/-- Every named comparison on the two-halving sheet is in this set once
equal-slope pairs are oriented with the larger entry first. -/
def Envelope (A D : ℕ) : Prop :=
  0<A ∧ 0<D ∧ (D≤8 ∨ (9≤A ∧ D≤14))

theorem room {A B D x y : ℕ} (env : Envelope A D) (pb : 0<B)
    (slope : B*(1+2*(x%2))=A*(1+2*(y%2)))
    (old : 2*y+1+2*D=A*(2*x+1)) (big : 196≤y) :
    B=1 ∨ 2*((1+2*(y%2))*D)≤(y/D)*(B-1) := by
  obtain ⟨_,pd,bd⟩ := env
  obtain ⟨E,_,_,eq⟩ := gap pd pb slope old
  by_cases o : B=1
  · exact Or.inl o
  right
  have b : 2≤B-1 := by omega
  rcases bd with d|⟨l,d⟩
  · have q : 24≤y/D := (Nat.le_div_iff_mul_le pd).mpr (by omega)
    apply le_trans _ (Nat.mul_le_mul q b)
    have := Nat.mul_le_mul (show 1+2*(y%2)≤3 by omega) d
    omega
  have q : 14≤y/D := (Nat.le_div_iff_mul_le pd).mpr (by omega)
  rcases show y%2=0 ∨ y%2=1 by omega with r|r
  · rw [r]
    exact le_trans (by omega) (Nat.mul_le_mul q b)
  · have k : 8≤B-1 := by
      rw [r] at slope
      have u := Nat.mul_le_mul_left B (show 1+2*(x%2)≤3 by omega)
      omega
    rw [r]
    exact le_trans (by omega) (Nat.mul_le_mul q k)

theorem step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {H A D x y B : ℕ} (paid : Paid P H) (price : 2048*210≤H)
    (px : 0<x) (py : 0<y) (env : Envelope A D)
    (old : 2*y+1+2*D=A*(2*x+1))
    (pb : 0<B) (slope : B*(1+2*(x%2))=A*(1+2*(y%2))) :
    (P x ↔ P y) ∨ ∃ E, 0<E ∧ 2*(shortcutStep y)+1+2*E=B*(2*(shortcutStep x)+1) ∧
      Below (rank (shortcutStep y) E) (rank y D) ∧
      ((P x ↔ P y) ↔ (P (shortcutStep x) ↔ P (shortcutStep y))) := by
  by_cases big : 196≤y
  · obtain ⟨E,pe,coord,diff⟩ := gap env.2.1 pb slope old
    exact Or.inr ⟨E,pe,coord,lex env.2.1 pe pb diff (room env pb slope old big),
      iff_congr (inv x) (inv y)⟩
  have hx := Nat.le_mul_of_pos_left (2*x+1) env.1
  unfold Envelope at env
  exact Or.inl ((interval inv paid px (by omega)).trans (interval inv paid py (by omega)).symm)

#print axioms step

/-! An adjacent crossing can expand arbitrarily many times.
This rules out unconditional descent through all such blocks by a rank
eventually nondecreasing within every part of any finite partition. -/
open B09TwoReturns
theorem adjacent {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    A P (190+2048*t) ↔ A P (205+2187*t) := by
  have l := shortcutLabel_add_mul_of_eq (k:=11) (u:=1) (r:=190) (y:=206) (c:=7)
     (β:=2048) (γ:=2187) inv (by decide +kernel) (by decide +kernel) rfl rfl t
  have r := shortcutLabel_add_mul_of_eq (k:=11) (u:=1) (r:=191) (y:=205) (c:=7)
     (β:=2048) (γ:=2187) inv (by decide +kernel) (by decide +kernel) rfl rfl t
  unfold A
  rw [show 190+2048*t+1=191+2048*t by omega,show 205+2187*t+1=206+2187*t by omega,l,r]
  exact iff_comm

def Block (x y : ℕ) : Prop := ∃ t, x=190+2048*t ∧ y=205+2187*t
private def pre (x : ℕ) := 30720*x+952510
private def post (x : ℕ) := 32805*x+1017160

private theorem cross (x : ℕ) : Block (pre x) (post x) :=
  ⟨15*x+465,by unfold pre;omega,by unfold post;omega⟩

private theorem commute (k x : ℕ) : post^[k] (pre x)=pre (post^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    unfold pre post
    ring

theorem many (n L : ℕ) :
    ∃ s : ℕ → ℕ, L ≤ s 0 ∧ (∀ i, i < n → s i%3=1 ∧ Block (s i) (s (i+1))) := by
  let s := fun i : ℕ => post^[i] (pre^[n-i] L)
  refine ⟨s,?_,?_⟩
  · change L ≤ pre^[n-0] L
    rw [Nat.sub_zero]
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change L ≤ 30720*(pre^[n] L)+952510
      omega
  intro i hi
  unfold s
  rw [show n-i=(n-(i+1))+1 by omega,Function.iterate_succ_apply' pre,
      commute,Function.iterate_succ_apply' post]
  exact ⟨by unfold pre;omega,cross _⟩

theorem finite_obstruction {α : Type*} [Preorder α] (r : ℕ → α)
    (M L : ℕ) (colour : ℕ → Fin M)
    (mono : ∀ x y, L≤x → x<y → colour x=colour y → r x≤r y)
    (drop : ∀ x y, L≤x → x%3=1 → Block x y → r y<r x) : False := by
  obtain ⟨s,base,move⟩ := many M L
  have inc (i : ℕ) (hi : i < M) : s i < s (i+1) := by
    obtain ⟨u,a,b⟩ := (move i hi).2
    omega
  have ge (i : ℕ) (hi : i ≤ M) : L ≤ s i := by
    induction i with
    | zero => exact base
    | succ i ih => exact le_trans (ih (by omega)) (inc i hi).le
  have less (i j : ℕ) (ij : i<j) (hj : j ≤ M) : s i < s j ∧ r (s j)<r (s i) := by
    induction j with
    | zero => omega
    | succ j ih =>
      obtain ⟨res,b⟩ := move j hj
      have d := drop _ _ (ge j (by omega)) res b
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ij) with lt|eq
      · obtain ⟨a,c⟩ := ih lt (by omega)
        exact ⟨a.trans (inc j hj), d.trans c⟩
      · subst i; exact ⟨inc j hj,d⟩
  let f : Fin (M+1) → Fin M := fun i => colour (s i.val)
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have contradict (i j : Fin (M+1)) (h : i<j) (e : f i=f j) : False := by
    obtain ⟨a,b⟩ := less i.val j.val h (Nat.le_of_lt_succ j.isLt)
    exact b.not_ge (mono _ _ (ge _ (Nat.le_of_lt_succ i.isLt)) a e)
  rcases lt_or_gt_of_ne ne with h|h
  · exact contradict _ _ h eq
  · exact contradict _ _ h eq.symm

theorem obstruction {α : Type*} [Preorder α] (r : ℕ → α)
    (M L : ℕ) (pm : 0 < M)
    (mono : ∀ x y, L≤x → x<y → x%M=y%M → r x≤r y)
    (drop : ∀ x y, L≤x → x%3=1 → Block x y → r y<r x) : False := by
  exact finite_obstruction r M L (fun x => ⟨x%M,Nat.mod_lt _ pm⟩)
    (fun x y a b eq => mono x y a b (congrArg Fin.val eq)) drop

#print axioms finite_obstruction
#print axioms adjacent
#print axioms obstruction

theorem block_order {a b : ℕ} (block : Block a b) :
    (139*a+4310).factorization 2 = (139*b+4310).factorization 2 + 11 := by
  obtain ⟨t,rfl,rfl⟩ := block
  rw [show 139*(190+2048*t)+4310=2^11*(139*t+15) by ring,
      show 139*(205+2187*t)+4310=2187*(139*t+15) by ring,
      Nat.factorization_mul (by decide) (by omega),
      Nat.factorization_mul (by decide) (by omega),
      Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 2187 by decide),
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two]
  omega

#print axioms block_order
end CollatzConjecture.B09PairRank
