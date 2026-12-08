import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingUpperHalvingReturn

/-! The six affine operations and their label-preservation proof follow the public
module `Collatz.Ledger.TriplingIntervalRoute`. The ordinary clock-seventeen donor
calculation is from Anton Shakov's `Collatz.Ledger.TriplingClockSeventeenInterval`.
The funding hypothesis here is the budget at the original parent.
-/

namespace CollatzConjecture.TriplingOriginalBudgetIntervalRoute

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

def checkBudgetRoute (a s F den : ℕ) (w : List ℕ) : Bool :=
  let small (fee : ℕ) (x : Form) := decide (fee*x.1 < F*a ∧ fee*x.2 ≤ F*s)
  match follow (fun x => light x && small 1 x) (a,s) w with
  | none => false
  | some x => decide (0<x.1) && small den x

theorem interval_route_sound_of_budget {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {B a s F den : ℕ} {w : List ℕ}
    (pass : checkBudgetRoute a s F den w=true) (k : ℕ)
    (budget : F*(a+s*k) ≤ W B) (below : TriplingAgreementBelowWith W P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  let small (fee : ℕ) (x : Form) := decide (fee*x.1 < F*a ∧ fee*x.2 ≤ F*s)
  have bound {fee : ℕ} {x : Form} (h : small fee x=true) : fee*value x k < F*(a+s*k) := by
    obtain ⟨base,slope⟩ := of_decide_eq_true h
    dsimp [value]; nlinarith only [base,Nat.mul_le_mul_right k slope]
  let pay (x : Form) := light x && small 1 x
  change (match follow pay (a,s) w with | none => false | some x => decide (0<x.1) && small den x)=true at pass
  cases path : follow pay (a,s) w with
  | none => simp [path] at pass
  | some x =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at pass
    refine ⟨value x k,by dsimp [value]; have := pass.1; omega,bound pass.2,?_⟩
    apply walk_label hp _ w (a,s) x path
    intro c hc hm paid
    obtain ⟨light',size⟩ := Bool.and_eq_true_iff.mp paid
    have strict : value c k < F*(a+s*k) := by simpa using bound size
    exact below _ hc hm ((light_sound hw light' k).trans_lt (strict.trans_le budget))

private theorem deepIntervalLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

set_option maxHeartbeats 2000000 in
/-- The shared clock-17 word replays an 18-step affine lift from the
signed endpoint reached by the ordinary odd run. -/
theorem donor_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {h u v : ℕ} (hu : 0 < u) (hv : Odd v)
    (hshape : 3 ^ (h + 7) * u = 1 + 2 ^ 17 * v) :
    P (2 ^ h * u - 1) ↔ P v := by
  let A := 3 ^ h * u
  let Y := A - 1
  let X := shortcutStep v
  have hA : 0 < A := Nat.mul_pos (by positivity) hu
  have hscale : 2187 * A = 1 + 131072 * v := by
    rw [show 2187 * A = 3 ^ (h + 7) * u by dsimp only [A]; rw [pow_add]; norm_num; ring]
    exact hshape
  have hv2 := Nat.odd_iff.mp hv
  have hX : 2 * X = 3 * v + 1 := by
    change 2 * shortcutStep v = 3 * v + 1
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
    clear * - hv2
    omega
  have hYX : 262144 * X = 6561 * Y + 137630 := by
    dsimp only [Y]
    clear * - hA hX hscale
    omega
  have hm : Nat.ModEq 262144 (6561 * Y) (6561 * 7970) := by
    change (6561 * Y) % 262144 = (6561 * 7970) % 262144
    clear * - hYX
    omega
  have hmod : Y % 262144 = 7970 :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 262144 6561) hm
  let j := Y / 262144
  have hy : Y = 7970 + 2 ^ 18 * j := by dsimp only [j]; clear * - hmod; omega
  have hx : X = 200 + 6561 * j := by clear * - hYX hy; omega
  have hstep : shortcutStep^[18] Y = X := by
    rw [hy, shortcutIterate_add_pow, show shortcutStep^[18] 7970 = 200 by decide,
      show shortcutSlope 18 7970 = 6561 by decide, hx]
  have hfirst : shortcutStep^[h] (2 ^ h * u - 1) = Y := adaptive_odd_shift h u hu
  exact (deepIntervalLabel hp hfirst).trans ((deepIntervalLabel hp hstep).trans (hp v).symm)

#print axioms interval_route_sound_of_budget
#print axioms donor_label

end CollatzConjecture.TriplingOriginalBudgetIntervalRoute
