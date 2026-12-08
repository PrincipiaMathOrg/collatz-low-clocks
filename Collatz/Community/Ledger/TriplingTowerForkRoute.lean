import Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute

/-!
# Affine routes with a tower-fork leaf

A plain affine word cannot leave a form x = A + S k with A odd, S even and
2^(v₂ S) ∣ A+1: the length M of the run x+1 = 2^M t is not fixed by k, and a
residue tree over k never terminates on the 2-adic limit point x = −1.

`tower_fork` removes the dependence on M. For every odd x, with x+1 = 2^M t and
t odd, the two orbits meet as follows:
* if 3^(M−1) t ≡ 3 (mod 4), then P x ↔ P ((x−1)/2);
* otherwise P x ↔ P (2x+1).
Both follow from T^M (2^M t − 1) = 3^M t − 1 and the two-step identity
T² (q−1) = (3q−1)/4 = T² (3q−1) for q ≡ 3 (mod 4). No comparison is used.

A fork leaf therefore carries three words: a prefix from the start form to x,
and one continuation from each of the affine forms (x−1)/2 and 2x+1. The
budget is that of the start form throughout, as in `checkIntervalRoute`.

The six affine operations and their label-preservation proof follow
`Collatz.Ledger.TriplingIntervalRoute` and
`Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute`.
-/

namespace CollatzConjecture.TriplingTowerForkRoute

open TriplingAffineRoute Function

private def stepForm (afford : Form → Bool) (x : Form) : ℕ → Option Form
  | 0 => some (2*x.1, 2*x.2)
  | 1 => if x.1%2=0 ∧ x.2%2=0 then some (x.1/2, x.2/2) else none
  | 2 => if x.1%2=1 ∧ x.2%2=0 then some ((3*x.1+1)/2, 3*x.2/2) else none
  | 3 => if x.1%3=2 ∧ x.2%3=0 then some ((2*x.1-1)/3, 2*x.2/3) else none
  | 4 => if x.1%9=1 ∧ x.2%9=0 ∧ afford x=true then some (9*x.1-1, 9*x.2) else none
  | 5 => let y : Form := ((x.1+1)/9,x.2/9)
         if x.1%81=8 ∧ x.2%81=0 ∧ afford y=true then some y else none
  | _+6 => none

private def follow (afford : Form → Bool) (x : Form) : List ℕ → Option Form
  | [] => some x
  | op :: rest => (stepForm afford x op).bind (fun y => follow afford y rest)

private theorem linear (k b t a s J L e f : ℕ) (h : J*b+e=L*a+f) (h' : J*t=L*s) :
    J*(b+t*k)+e=L*(a+s*k)+f := by
  nlinarith only [h,congrArg (fun v:ℕ => v*k) h']

private theorem test_mod (a s k m r : ℕ) (ha : a%m=r) (hs : s%m=0) :
    (a+s*k)%m=r := by
  rw [Nat.add_mod, Nat.mul_mod, hs, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, ha]

private theorem double_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    P (2*n) ↔ P n := by
  have e : Even (2*n) := by rw [Nat.even_iff];omega
  simpa [shortcutStep,e] using hp (2*n)

private theorem odd_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (hm : x%2=1) (eqn : 2*y=3*x+1) : P x ↔ P y := by
  have odd : ¬Even x := by rw [Nat.even_iff]; omega
  have step : shortcutStep x=y := by rw [shortcutStep,ite_eq_right odd];omega
  simpa [step] using hp x

private theorem move_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {afford : Form → Bool} {k : ℕ}
    (gate : ∀ c : Form, 0 < value c k → value c k%9=1 → afford c=true →
      (P (value c k) ↔ P (9*value c k-1)))
    (x : Form) (op : ℕ) (y : Form) (hm : stepForm afford x op=some y) :
    P (value x k) ↔ P (value y k) := by
  obtain ⟨a,s⟩ := x
  rcases op with _|_|_|_|_|_|op
  · simp [stepForm] at hm; subst y
    simpa [value,Nat.mul_add,Nat.mul_assoc] using (double_label hp (a+s*k)).symm
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have eqn := linear k (a/2) (s/2) a s 2 1 0 0 (by omega) (by omega)
      simp only [Nat.add_zero,Nat.one_mul] at eqn
      change P (a+s*k) ↔ P (a/2+s/2*k)
      nth_rw 1 [←eqn];exact double_label hp _
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      apply odd_label hp (test_mod _ _ _ 2 1 h.1 h.2)
      exact linear k ((3*a+1)/2) (3*s/2) a s 2 3 0 1 (by omega) (by omega)
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have eqn := linear k ((2*a-1)/3) (2*s/3) a s 3 2 1 0 (by omega) (by omega)
      simp only [Nat.add_zero] at eqn
      exact (odd_label hp (by omega) eqn.symm).symm
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have e := linear k (9*a-1) (9*s) a s 1 9 1 0 (by omega) (by omega)
      have mod := test_mod _ _ k _ _ h.1 h.2.1
      have pos : 0 < a+s*k := by omega
      have g := gate (a,s) pos mod h.2.2
      dsimp [value] at g ⊢
      apply g.trans; rw [show 9*(a+s*k)-1=(9*a-1)+9*s*k by omega]
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have e := linear k ((a+1)/9) (s/9) a s 9 1 0 1 (by omega) (by omega)
      have mod := test_mod ((a+1)/9) (s/9) k 9 1 (by omega) (by omega)
      have pos : 0 < (a+1)/9+s/9*k := by omega
      have g := gate ((a+1)/9,s/9) pos mod h.2.2
      dsimp [value] at g ⊢
      apply Iff.trans _ g.symm
      rw [show 9*((a+1)/9+s/9*k)-1=a+s*k by omega]
    · contradiction
  · simp [stepForm] at hm

private theorem walk_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {afford : Form → Bool} {k : ℕ}
    (gate : ∀ c : Form, 0 < value c k → value c k%9=1 → afford c=true →
      (P (value c k) ↔ P (9*value c k-1)))
    (word : List ℕ) (x y : Form) (hw : follow afford x word=some y) :
    P (value x k) ↔ P (value y k) := by
  induction word generalizing x with
  | nil => simpa [follow] using congrArg (fun t => P (value t k)) (Option.some.inj hw) |> Iff.of_eq
  | cons op rest ih =>
    simp only [follow] at hw
    cases e : stepForm afford x op with
    | none => simp [e] at hw
    | some z =>
      rw [e] at hw
      exact (move_label hp gate x op z e).trans (ih z hw)

/-! ## The tower fork -/

private theorem fork_core {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ) :
    P (4*m+2) ↔ P (12*m+8) := by
  have a := double_label hp (2*m+1)
  have b := odd_label hp (x:=2*m+1) (y:=3*m+2) (by omega) (by omega)
  have c := double_label hp (2*(3*m+2))
  have d := double_label hp (3*m+2)
  rw [show 4*m+2=2*(2*m+1) by ring, show 12*m+8=2*(2*(3*m+2)) by ring]
  exact a.trans (b.trans (d.symm.trans c.symm))

private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem two_adic (n : ℕ) (hn : 0<n) : ∃ M t, t%2=1 ∧ n=2^M*t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n%2=1
    · exact ⟨0,n,h,by simp⟩
    · obtain ⟨M,t,ht,e⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨M+1,t,ht,?_⟩
      calc n = 2*(n/2) := by omega
        _ = 2*(2^M*t) := by rw [e]
        _ = 2^(M+1)*t := by ring

/-- Every odd x shares its label with (x−1)/2 or with 2x+1. With x+1 = 2^M t and
t odd, the first case holds when 3^(M−1) t ≡ 3 (mod 4), the second otherwise. -/
theorem tower_fork {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x : ℕ} (hx : x%2=1) :
    (P x ↔ P ((x-1)/2)) ∨ (P x ↔ P (2*x+1)) := by
  obtain ⟨M,t,ht,e⟩ := two_adic (x+1) (by omega)
  obtain ⟨N,rfl⟩ : ∃ N, M=N+1 := by
    cases M with
    | zero => exfalso; rw [pow_zero, one_mul] at e; omega
    | succ N => exact ⟨N,rfl⟩
  have tpos : 0<t := by omega
  have eA : x+1=2*(2^N*t) := by rw [e]; ring
  have e4 : 2^(N+2)*t=4*(2^N*t) := by ring
  have q1 : 3^(N+1)*t=3*(3^N*t) := by ring
  have q2 : 3^(N+2)*t=9*(3^N*t) := by ring
  have hq : (3^N*t)%2=1 :=
    Nat.odd_iff.mp (((by decide : Odd 3).pow).mul (Nat.odd_iff.mpr ht))
  have l0 : P (2^N*t-1) ↔ P (3^N*t-1) := iter_label hp (adaptive_odd_shift N t tpos)
  have l1 : P (2^(N+1)*t-1) ↔ P (3^(N+1)*t-1) :=
    iter_label hp (adaptive_odd_shift (N+1) t tpos)
  have l2 : P (2^(N+2)*t-1) ↔ P (3^(N+2)*t-1) :=
    iter_label hp (adaptive_odd_shift (N+2) t tpos)
  rw [← e, q1] at l1
  rw [e4, q2] at l2
  clear e e4 q1 q2
  generalize 3^N*t=q at *
  generalize 2^N*t=A at *
  have y0 : A-1=(x-1)/2 := by omega
  have y1 : x+1-1=x := by omega
  have y2 : 4*A-1=2*x+1 := by omega
  rw [y0] at l0
  rw [y1] at l1
  rw [y2] at l2
  rcases (by omega : q%4=3 ∨ q%4=1) with h|h
  · left
    have c := fork_core hp (q/4)
    rw [show 4*(q/4)+2=q-1 by omega, show 12*(q/4)+8=3*q-1 by omega] at c
    exact l1.trans (c.symm.trans l0.symm)
  · right
    have c := fork_core hp (3*q/4)
    rw [show 4*(3*q/4)+2=3*q-1 by omega, show 12*(3*q/4)+8=9*q-1 by omega] at c
    exact l1.trans (c.trans l2.symm)

/-! ## Checked leaves and covers -/

private def small (Ab Sb fee : ℕ) (x : Form) : Bool := decide (fee*x.1 < Ab ∧ fee*x.2 ≤ Sb)

private def pay (Ab Sb : ℕ) (x : Form) : Bool := light x && small Ab Sb 1 x

private def finish (Ab Sb den : ℕ) : Option Form → Bool
  | none => false
  | some x => decide (0<x.1) && small Ab Sb den x

private theorem small_sound {Ab Sb fee : ℕ} {x : Form} (h : small Ab Sb fee x=true) (k : ℕ) :
    fee*value x k < Ab+Sb*k := by
  obtain ⟨base,slope⟩ := of_decide_eq_true h
  dsimp [value]; nlinarith only [base,Nat.mul_le_mul_right k slope]

private theorem follow_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B Ab Sb k : ℕ}
    (budget : Ab+Sb*k ≤ W B) (below : TriplingAgreementBelowWith W P B)
    {x y : Form} {w : List ℕ} (h : follow (pay Ab Sb) x w=some y) :
    P (value x k) ↔ P (value y k) := by
  apply walk_label hp _ w x y h
  intro c hc hm paid
  have paid' : (light c && small Ab Sb 1 c)=true := paid
  obtain ⟨light',size⟩ := Bool.and_eq_true_iff.mp paid'
  have strict : value c k < Ab+Sb*k := by simpa using small_sound size k
  exact below _ hc hm ((light_sound hw light' k).trans_lt (strict.trans_le budget))

private theorem finish_sound {Ab Sb den : ℕ} {o : Option Form}
    (h : finish Ab Sb den o=true) (k : ℕ) :
    ∃ x, o=some x ∧ 0<value x k ∧ den*value x k < Ab+Sb*k := by
  cases o with
  | none => simp [finish] at h
  | some x =>
    simp only [finish,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨x,rfl,by dsimp [value]; have := h.1; omega,small_sound h.2 k⟩

/-- A plain word: the semantics of `TriplingAffineRoute.checkIntervalRoute`. -/
def checkPlain (a s F den : ℕ) (w : List ℕ) : Bool :=
  finish (F*a) (F*s) den (follow (pay (F*a) (F*s)) (a,s) w)

/-- A fork leaf: a prefix to an odd form x with even stride, then one word from
(x−1)/2 and one from 2x+1, all under the budget of the start form. -/
def checkFork (a s F den : ℕ) (pre wa wb : List ℕ) : Bool :=
  match follow (pay (F*a) (F*s)) (a,s) pre with
  | none => false
  | some x => decide (x.1%2=1 ∧ x.2%2=0) &&
      finish (F*a) (F*s) den (follow (pay (F*a) (F*s)) ((x.1-1)/2,x.2/2) wa) &&
      finish (F*a) (F*s) den (follow (pay (F*a) (F*s)) (2*x.1+1,2*x.2) wb)

theorem plain_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B a s F den k : ℕ} {w : List ℕ}
    (h : checkPlain a s F den w=true) (budget : F*(a+s*k) ≤ W B)
    (below : TriplingAgreementBelowWith W P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  obtain ⟨x,hx,pos,fee⟩ := finish_sound h k
  exact ⟨value x k,pos,fee,follow_label hp hw budget below hx⟩

theorem fork_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B a s F den k : ℕ}
    {pre wa wb : List ℕ}
    (h : checkFork a s F den pre wa wb=true) (budget : F*(a+s*k) ≤ W B)
    (below : TriplingAgreementBelowWith W P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  unfold checkFork at h
  cases hx : follow (pay (F*a) (F*s)) (a,s) pre with
  | none => simp [hx] at h
  | some x =>
    simp only [hx,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨odd,even⟩,fa⟩,fb⟩ := h
    have first : P (a+s*k) ↔ P (value x k) := follow_label hp hw budget below hx
    have vodd : value x k%2=1 := test_mod x.1 x.2 k 2 1 odd even
    obtain ⟨ya,hya,posa,feea⟩ := finish_sound fa k
    obtain ⟨yb,hyb,posb,feeb⟩ := finish_sound fb k
    have la := follow_label hp hw budget below hya
    have lb := follow_label hp hw budget below hyb
    have va : value ((x.1-1)/2,x.2/2) k=(value x k-1)/2 := by
      change (x.1-1)/2+x.2/2*k=(x.1+x.2*k-1)/2
      have hs : x.2*k=2*(x.2/2*k) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)]
      rw [hs]; omega
    have vb : value (2*x.1+1,2*x.2) k=2*value x k+1 := by
      change 2*x.1+1+2*x.2*k=2*(x.1+x.2*k)+1
      ring
    rw [va] at la
    rw [vb] at lb
    rcases tower_fork hp vodd with t|t
    · exact ⟨value ya k,posa,feea,first.trans (t.trans la)⟩
    · exact ⟨value yb k,posb,feeb,first.trans (t.trans lb)⟩

/-- Route letters: D double, H halve, O odd step, I inverse odd step, G gate up, R gate down. -/
def digits (s : String) : List ℕ := s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

/-- Residue trees over the parameter k whose leaves are plain words or forks. -/
inductive Cover where
  | word (w : String)
  | fork (pre wa wb : String)
  | two (l r : Cover)
  | three (l m r : Cover)

def accepts (F den : ℕ) : Cover → ℕ → ℕ → Bool
  | .word w, a, s => checkPlain a s F den (digits w)
  | .fork p wa wb, a, s => checkFork a s F den (digits p) (digits wa) (digits wb)
  | .two l r, a, s => accepts F den l a (2*s) && accepts F den r (a+s) (2*s)
  | .three l m r, a, s => accepts F den l a (3*s) &&
      accepts F den m (a+s) (3*s) && accepts F den r (a+2*s) (3*s)

/-- An accepted cover leads every member a+s·k of the progression to a positive
value y with den·y below F·(a+s·k), under the original-parent budget. -/
theorem cover_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B F den : ℕ}
    (below : TriplingAgreementBelowWith W P B)
    (t : Cover) (a s k : ℕ) (h : accepts F den t a s=true) (budget : F*(a+s*k) ≤ W B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  induction t generalizing a s k with
  | word w =>
    simp only [accepts] at h
    exact plain_sound hp hw h budget below
  | fork p wa wb =>
    simp only [accepts] at h
    exact fork_sound hp hw h budget below
  | two l r hl hr =>
    simp only [accepts,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
    rcases e with e|e
    · have eq : a+s*k=a+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1 budget
    · have eq : a+s*k=a+s+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget
  | three l m r hl hm hr =>
    simp only [accepts,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    rcases e with e|e|e
    · have eq : a+s*k=a+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1.1 budget
    · have eq : a+s*k=a+s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hm _ _ _ h.1.2 budget
    · have eq : a+s*k=a+2*s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget

#print axioms tower_fork
#print axioms cover_sound

end CollatzConjecture.TriplingTowerForkRoute
