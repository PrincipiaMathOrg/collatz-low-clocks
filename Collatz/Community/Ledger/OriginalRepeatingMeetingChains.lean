import Collatz.Community.Ledger.OriginalRepeatingMeetingResidual

/-! # Arbitrarily many genuine sparse returns on the direct-meeting cylinder

For each requested finite depth the terminal label may lie in any
prescribed admitted ternary residue. Every edge costs exactly 200 more
ternary digits and preserves the original full-horizon row-zero witness.
Every label has its own unconditional ordinary contact at clock 301.
-/
namespace CollatzConjecture.OriginalRepeatingMeetingChains

open Filter Function
open OriginalRepeatingMeetingChart (clock period odds seed intercept Phase Edge)
open OriginalRepeatingMeetingResidual (Physical Admitted)
open OriginalSinglePairReduction (upper)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalRowZeroPrimitiveChains (RowLive)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open WidePaidEnumeration (count)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 1600

theorem seed_le {P : ℕ} (phase : Phase P) : seed ≤ P := by
  have eq : P%2^clock=seed := Eq.trans (show P%2^clock=seed%2^clock from phase)
    (Nat.mod_eq_of_lt (by decide +kernel))
  exact eq ▸ Nat.mod_le P (2^clock)

private theorem budget {P : ℕ} (phase : Phase P) : intercept ≤ 2^period*P :=
  (by decide +kernel : intercept ≤ 2^period*seed).trans (Nat.mul_le_mul_left _ (seed_le phase))

theorem upper_price {P C : ℕ} (edge : Edge P C) (child : Phase C) : P ≤ 33*C := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(2:ℕ)^period)
  calc
    2^period*P = 3^odds*C+intercept := edge.symm
    _ ≤ (2^period*32)*C+2^period*C := Nat.add_le_add
      (Nat.mul_le_mul_right C (by decide +kernel : 3^odds≤2^period*32)) (budget child)
    _ = 2^period*(33*C) := by ring

/-- Lifting the affine balance backwards from a prescribed terminal
residue requires exactly the displayed modulus. Every parent in the
lifted residue supports the edge. -/
theorem lift_one (s a : ℕ) : ∃ b<3^(odds+s), b%9=1 ∧
    ∀ {P : ℕ}, Phase P → P ≡ b [MOD 3^(odds+s)] →
      ∃ C, Edge P C ∧ C ≡ a [MOD 3^s] := by
  let Q:=3^odds
  let A:=2^period
  have mp : 0<(3:ℕ)^(odds+s) := by positivity
  have cop : (3^(odds+s)).Coprime A := (by decide : Nat.Coprime 3 2).pow ..
  obtain ⟨b,small,sel⟩:=linear_class (b:=0) (t:=Q*a+intercept) mp cop
  have addr : A*b ≡ Q*a+intercept [MOD 3^(odds+s)] := by
    simpa only [Nat.zero_add] using (sel b).mpr (Nat.ModEq.refl _)
  have low:=addr.of_dvd (pow_dvd_pow 3 (by dsimp only [odds];omega : 2≤odds+s))
  have bp : b%9=1 := by
    change (A*b)%9=(Q*a+intercept)%9 at low
    rw [Nat.mul_mod,Nat.add_mod,Nat.mul_mod Q a,show A%9=1 by decide +kernel,
      show Q%9=0 by decide +kernel,show intercept%9=1 by decide +kernel] at low
    simpa using low
  refine ⟨b,small,bp,?_⟩
  intro P ph near
  have money : intercept ≤ A*P := budget ph
  let y:=A*P-intercept
  have form : y+intercept=A*P := Nat.sub_add_cancel money
  have target := (near.mul_left A).trans addr
  rw [←form,pow_add] at target
  have recover := Nat.ModEq.add_right_cancel' intercept target
  have narrow := recover.of_dvd (dvd_mul_right Q (3^s))
  have div : Q∣y := Nat.modEq_zero_iff_dvd.mp (narrow.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)))
  obtain ⟨C,cform⟩:=div
  rw [cform] at form recover
  exact ⟨C,form,Nat.ModEq.mul_left_cancel' (by positivity : Q≠0) recover⟩

/-- An admitted label retains its actual sparse rank and its ordinary
contact, by the row-zero witness in the definition of `Admitted`. -/
theorem label {P : ℕ} (node : Admitted P) :
    S P ∧ V P=P ∧ T^[clock] P=T^[clock] (upper P) := by
  have sparse:=OriginalRepeatingMeetingResidual.sparse node
  exact ⟨sparse,TriplingOneFamilySparseRequests.rank_at_sparse sparse,
    OriginalRepeatingMeetingChart.meeting node.1.1⟩

private theorem descend {P C : ℕ} (old : Physical P) (edge : Edge P C) : Physical C := by
  have ph:=edge.phase old.1
  have few:=edge.contracts
  have sm : rowSource C<rowSource P := by unfold rowSource;omega
  have csize:=Nat.size_le_size sm.le
  exact ⟨ph,OriginalRowZeroInheritedCallback.inherited sm old.2 (edge.source_return old.1)
    (edge.source_head old.1) (by omega)⟩

inductive Run : ℕ→ℕ→ℕ→Prop where
  | zero {Z} (label : Admitted Z) : Run 0 Z Z
  | succ {k P C Z} (label : Admitted P) (edge : Edge P C) (tail : Run k C Z) : Run (k+1) P Z

theorem Run.first {k P Z : ℕ} (w : Run k P Z) : Admitted P := by cases w <;> assumption
theorem Run.last {k P Z : ℕ} (w : Run k P Z) : Admitted Z := by induction w <;> assumption

theorem Run.price {k P Z : ℕ} (w : Run k P Z) : P ≤ 33^k*Z := by
  induction w with
  | zero => simp
  | @succ k P C Z root edge tail ih =>
    calc
      P ≤ 33*C := upper_price edge tail.first.1.1
      _ ≤ 33*(33^k*Z) := Nat.mul_le_mul_left _ ih
      _ = 33^(k+1)*Z := by rw [pow_succ];ring

theorem Run.lower {k P Z : ℕ} (w : Run k P Z) : T^[period*k] Z=P := by
  induction w with
  | zero => rfl
  | succ root edge tail ih => rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,ih,edge.lower]

/-- The loss of ternary precision at one step is exact, in either
direction, for any two realized parent-child balances. -/
theorem edge_precision {P C P' C' : ℕ} (one : Edge P C) (two : Edge P' C') (s : ℕ) :
    C ≡ C' [MOD 3^s] ↔ P ≡ P' [MOD 3^(odds+s)] := by
  have cp : Nat.Coprime (3^(odds+s)) (2^period) := (by decide : Nat.Coprime 3 2).pow ..
  constructor
  · intro near
    have full := (near.mul_left' (3^odds)).add_right intercept
    rw [←pow_add,show 3^odds*C+intercept=2^period*P from one,
        show 3^odds*C'+intercept=2^period*P' from two] at full
    exact Nat.ModEq.cancel_left_of_coprime cp full
  · intro near
    have full:=near.mul_left (2^period)
    rw [←show 3^odds*C+intercept=2^period*P from one,
        ←show 3^odds*C'+intercept=2^period*P' from two,pow_add] at full
    exact Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^odds≠0)
      (Nat.ModEq.add_right_cancel' intercept full)

/-- Comparing two realized chains makes the 200-digit cost per edge
necessary as well as sufficient. -/
theorem Run.precision {k P Z P' Z' : ℕ} (one : Run k P Z) (two : Run k P' Z') (s : ℕ) :
    Z ≡ Z' [MOD 3^s] ↔ P ≡ P' [MOD 3^(odds*k+s)] := by
  induction one generalizing P' Z' with
  | zero =>
    cases two
    simp
  | @succ k P C Z p edge tail ih =>
    cases two with
    | succ pp other rest =>
      have together:=(ih rest).trans (edge_precision edge other (odds*k+s))
      simpa only [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using together

/-- All the original labels have their own admission and survive at
their own full sparse horizon. The terminal ternary address is arbitrary. -/
theorem lift (k s a : ℕ) (digits : 2 ≤ s) (admit : a%9=1) :
    ∃ b, b%9=1 ∧ ∀ {P : ℕ}, Physical P → P ≡ b [MOD 3^(odds*k+s)] →
      ∃ Z, Run k P Z ∧ Z ≡ a [MOD 3^s] := by
  induction k with
  | zero =>
    refine ⟨a,admit,?_⟩
    intro P physical near
    have fine : P ≡ a [MOD 3^s] := by simpa using near
    have pa : P%9=1 := Eq.trans
      (show P%9=a%9 from fine.of_dvd (pow_dvd_pow 3 digits)) admit
    exact ⟨P,.zero ⟨physical,OriginalRepeatingMeetingResidual.profile physical.1 pa⟩,fine⟩
  | succ k ih =>
    obtain ⟨c,ca,applyChild⟩:=ih
    obtain ⟨b,_,ba,applyParent⟩:=lift_one (odds*k+s) c
    refine ⟨b,ba,?_⟩
    intro P phys near
    have fine : P ≡ b [MOD 3^(odds+(odds*k+s))] := by
      simpa only [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using near
    have pa : P%9=1 := Eq.trans
      (show P%9=b%9 from fine.of_dvd (pow_dvd_pow 3 (by omega : 2 ≤ odds+(odds*k+s)))) ba
    obtain ⟨C,edge,ct⟩:=applyParent phys.1 fine
    obtain ⟨Z,tail,zt⟩:=applyChild (descend phys edge) ct
    exact ⟨Z,.succ ⟨phys,OriginalRepeatingMeetingResidual.profile phys.1 pa⟩ edge tail,zt⟩

/-- Every scale, depth and admitted terminal ternary class can be
prescribed together, with all sparse labels arbitrarily large. -/
theorem cofinal (k s a L : ℕ) (digits : 2 ≤ s) (admit : a%9=1) :
    ∃ P Z, L<Z ∧ Run k P Z ∧ Z ≡ a [MOD 3^s] := by
  obtain ⟨b,_,carry⟩:=lift k s a digits admit
  obtain ⟨m,hm,blocks⟩:=Filter.Eventually.exists ((eventually_ge_atTop
    (33^k*L+odds*k+s+10)).and (OriginalRepeatingMeetingResidual.block b))
  obtain ⟨P,high,near,full⟩:=blocks
  have gt : 0<count m := (by positivity : 0<(2:ℕ)^(200*m)).trans_le
    (WidePaidEnumeration.count_lower (by omega : 4 ≤ m))
  have phys : Physical P := by simpa using (full 0 gt).2
  obtain ⟨Z,way,terminal⟩:=carry phys (near.of_dvd (pow_dvd_pow 3 (by omega : odds*k+s ≤ 10*m-1)))
  have clocks : 33^k*L ≤ 1000*m := by omega
  have bound : 33^k*L<P := clocks.trans_lt (Nat.lt_two_pow_self.trans_le high)
  have fin : L<Z := Nat.lt_of_mul_lt_mul_left (bound.trans_le way.price)
  exact ⟨P,Z,fin,way,terminal⟩

#print axioms Run.precision
#print axioms lift_one
#print axioms lift
#print axioms cofinal
end CollatzConjecture.OriginalRepeatingMeetingChains
