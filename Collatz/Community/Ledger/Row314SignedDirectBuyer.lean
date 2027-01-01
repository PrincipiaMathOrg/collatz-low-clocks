import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314ExactRunAddresses

namespace CollatzConjecture.Row314SignedDirectBuyer
open Row314ExactRunAddresses (SignedRow)
open Row314AffineWordReplay (run sound)

/-- A cofactor modulo 256 of an exact signed buyer progression. -/
structure Child where
  row : SignedRow
  residue : ℕ

abbrev Child.start (c : Child) := c.row.start + c.row.step*c.residue
abbrev Child.stride (c : Child) := 256*c.row.step
abbrev Child.input (c : Child) (n : ℕ) := c.row.start+c.row.step*(c.residue+256*n)
abbrev buyer (u : ℕ) := 82+576*u

structure Chart where
  start : ℕ
  clock : ℕ
  children : List Child

abbrev Chart.period (c : Chart) := 2^(c.clock-6)
def Chart.incident (c : Chart) (e : Child) : Bool :=
  decide (e.residue < 256 ∧ e.start%c.period = c.start ∧ e.stride%c.period = 0)

/-- Both affine arms have the same intercept and slope after the given clock. -/
def Chart.verify (c : Chart) : Bool :=
  let a := buyer c.start
  let s := 576*c.period
  (match run c.clock a s, run c.clock (9*a-1) (9*s) with
   | some x, some y => x == y
   | _, _ => false) && c.children.all c.incident

theorem ordinary {c : Chart} (ok : c.verify = true) (n : ℕ) :
    shortcutStep^[c.clock] (buyer (c.start+c.period*n)) =
    shortcutStep^[c.clock] (9*buyer (c.start+c.period*n)-1) := by
  have mh := (Bool.and_eq_true_iff.mp ok).1
  let a := buyer c.start
  let s := 576*c.period
  change (match run c.clock a s, run c.clock (9*a-1) (9*s) with
    | some x, some y => x == y
    | _, _ => false) = true at mh
  cases h1 : run c.clock a s with
  | none => simp [h1] at mh
  | some x =>
    cases h2 : run c.clock (9*a-1) (9*s) with
    | none => simp [h2] at mh
    | some y =>
      have xy : x=y := by simpa [h1,h2] using mh
      subst y
      have lo := sound c.clock a s x.1 x.2 h1 n
      have hi := sound c.clock (9*a-1) (9*s) x.1 x.2 h2 n
      have aa : buyer (c.start+c.period*n)=a+s*n := by dsimp [a,s,buyer]; ring
      have bb : 9*(a+s*n)-1 = (9*a-1)+(9*s)*n := by
        have pos : 0<a := by dsimp [a,buyer]; omega
        have shift (p q : ℕ) (hp : 0 < p) : p+q-1 = (p-1)+q := by omega
        calc
          9*(a+s*n)-1 = 9*a + 9*(s*n)-1 := by rw [Nat.mul_add]
          _ = (9*a-1)+9*(s*n) := shift _ _ (by positivity)
          _ = (9*a-1)+(9*s)*n := by rw [Nat.mul_assoc 9 s n]
      rw [aa,bb]
      exact lo.trans hi.symm

theorem at_child {c : Chart} (ok : c.verify = true) (e : Child) (mem : e ∈ c.children) (n : ℕ) :
    shortcutStep^[c.clock] (buyer (e.input n)) = shortcutStep^[c.clock] (9*buyer (e.input n)-1) := by
  have hm := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 e mem
  obtain ⟨_,start,stride⟩ := of_decide_eq_true hm
  have step : (e.stride*n)%c.period=0 := by rw [Nat.mul_mod,stride]; simp
  have h : e.input n = e.start+e.stride*n := by unfold Child.input Child.start Child.stride; ring
  have base : (e.input n)%c.period=c.start := by
    rw [h,Nat.add_mod,step,Nat.add_zero,Nat.mod_mod,start]
  have eqn := Nat.mod_add_div (e.input n) c.period
  rw [base] at eqn
  exact eqn ▸ ordinary ok ((e.input n)/c.period)

private theorem invariant_iter {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (x h : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    exact (inv x).trans (ih (shortcutStep x))

theorem whole {c : Chart} (ok : c.verify=true) (n : ℕ)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (buyer (c.start+c.period*n)) ↔ P (9*buyer (c.start+c.period*n)-1) := by
  have lo := invariant_iter inv (buyer (c.start+c.period*n)) c.clock
  rw [ordinary ok n] at lo
  exact lo.trans (invariant_iter inv _ _).symm

/-- The original buyer comparison needs only invariance on these ordinary meetings. -/
theorem original {c : Chart} (ok : c.verify=true) (e : Child) (mem : e∈c.children) (n : ℕ)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (buyer (e.input n)) ↔ P (9*buyer (e.input n)-1) := by
  have lo := invariant_iter inv (buyer (e.input n)) c.clock
  rw [at_child ok e mem n] at lo
  exact lo.trans (invariant_iter inv _ _).symm

#print axioms ordinary
#print axioms original
end CollatzConjecture.Row314SignedDirectBuyer
