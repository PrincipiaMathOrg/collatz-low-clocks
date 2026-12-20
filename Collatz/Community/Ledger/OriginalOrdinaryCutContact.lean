import Collatz.Community.Ledger.OriginalSeparatedRunHeights

/-! # Reducing an entire upper prefix to one physical vertex

A reverse certificate forces a particular last approach to the end of
the prefix. If its penultimate value differs from the upper trajectory's
penultimate value, the same certificate excludes every earlier contact.
-/
namespace CollatzConjecture.OriginalOrdinaryCutContact

open Function
open OriginalSeparatedRunHeights (Bounded)
local notation "T" => shortcutStep
set_option Elab.async false

structure Cut (x v floor ceiling e d : ℕ) : Prop where
  header : Bounded x (e+1) ceiling
  suffix : Bounded v (d+1) ceiling
  arrives : T^[d+1] v=T^[e+1] x
  different : T^[d] v≠T^[e] x
  forced : ∀ {y j}, y<floor → Bounded y j ceiling → T^[j] y=T^[e+1] x →
    ∃ i, j=i+(d+1) ∧ T^[i] y=v

private theorem append {x y n m L : ℕ} (first : Bounded y n L) (hit : T^[n] y=x)
    (second : Bounded x m L) : Bounded y (m+n) L := by
  intro i range
  by_cases early : i ≤ n
  · exact first i early
  · rw [show i=(i-n)+n by omega,iterate_add_apply,hit]
    exact second _ (by omega)

theorem Cut.contact {x v F L e d y j s : ℕ} (cut : Cut x v F L e d)
    (cheap : y<F) (cap : Bounded y j L) (scope : s ≤ e+1) :
    T^[j] y=T^[s] x ↔ s=e+1 ∧ ∃ i, j=i+(d+1) ∧ T^[i] y=v := by
  constructor
  · intro hit
    have final : s=e+1 := by
      by_contra! earlier
      let r:=e+1-s
      have add : r+s=e+1 := by dsimp only [r];omega
      have endHit : T^[r+j] y=T^[e+1] x := by rw [iterate_add_apply,hit,←iterate_add_apply,add]
      have room : Bounded (T^[s] x) r L := by
        intro i small
        rw [←iterate_add_apply]
        exact cut.header _ (by omega)
      obtain ⟨i,when,mark⟩:=cut.forced cheap (append cap hit room) endHit
      have time : d+i=(e-s)+j := by omega
      have step : T^[d+i] y=T^[e] x := by
        rw [time,iterate_add_apply,hit,←iterate_add_apply,show e-s+s=e by omega]
      rw [iterate_add_apply,mark] at step
      exact cut.different step
    subst s
    exact ⟨rfl,cut.forced cheap cap hit⟩
  · rintro ⟨rfl,i,rfl,mark⟩
    rw [Nat.add_comm i,iterate_add_apply,mark,cut.arrives]

/-- The incoming clock and the upper clock can both be existential.
The right-hand side has a single target with a bounded path to it. -/
theorem Cut.reaches {x v F L e d y : ℕ} (cut : Cut x v F L e d) (cheap : y<F) :
    (∃ j s, s ≤ e+1 ∧ Bounded y j L ∧ T^[j] y=T^[s] x) ↔
    ∃ i, Bounded y i L ∧ T^[i] y=v := by
  constructor
  · rintro ⟨j,s,scope,cap,hit⟩
    obtain ⟨_,i,rfl,mark⟩:=(cut.contact cheap cap scope).mp hit
    exact ⟨i,fun a le=>cap a (by omega),mark⟩
  · rintro ⟨i,room,mark⟩
    exact ⟨(d+1)+i,e+1,le_rfl,append room mark cut.suffix,
      by rw [iterate_add_apply,mark,cut.arrives]⟩

/-- Every ordinary ancestor of a multiple of three consists exclusively
of inverse doublings. -/
theorem ancestor_of_three {y v i : ℕ} (div : 3∣v) (hit : T^[i] y=v) : y=2^i*v := by
  induction i generalizing v with
  | zero => simpa using hit
  | succ i ih =>
    let z:=T^[i] y
    have step : T z=v := by simpa only [z,iterate_succ_apply'] using hit
    have twice : z=2*v := by
      by_cases par : Even z
      · rw [shortcutStep,ite_eq_left par] at step
        rw [Nat.even_iff] at par
        omega
      · rw [shortcutStep,ite_eq_right par] at step
        rw [Nat.even_iff] at par
        obtain ⟨a,ea⟩:=div
        omega
    have start:=ih (div.mul_left 2) (show T^[i] y=2*v from twice)
    simpa only [pow_succ,Nat.mul_assoc] using start

/-- If the marked vertex is a multiple of three and its double meets
the floor, it is the only smaller start that can realize any contact
in the whole upper prefix under the stated cap. -/
theorem Cut.unique {x v F L e d y j s : ℕ} (cut : Cut x v F L e d)
    (div : 3∣v) (double : F ≤ 2*v) (cheap : y<F) (cap : Bounded y j L) (scope : s ≤ e+1) :
    T^[j] y=T^[s] x ↔ y=v ∧ s=e+1 ∧ j=d+1 := by
  constructor
  · intro hit
    obtain ⟨phase,i,time,mark⟩:=(cut.contact cheap cap scope).mp hit
    have donor:=ancestor_of_three div mark
    have zero : i=0 := by
      by_contra! nz
      have enough : 2 ≤ 2^i := (by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have large:=(Nat.mul_le_mul_right v enough).trans_eq donor.symm
      omega
    subst i
    simp only [pow_zero,Nat.one_mul,Nat.zero_add] at donor time
    exact ⟨donor,phase,time⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact cut.arrives

#print axioms Cut.unique
#print axioms Cut.contact
#print axioms Cut.reaches
end CollatzConjecture.OriginalOrdinaryCutContact
