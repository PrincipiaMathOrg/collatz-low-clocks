import Collatz.Community.Ledger.Row314Common13UpperPorts
import Collatz.Community.Ledger.Row314Common13TicketDatum

namespace CollatzConjecture.Row314Common13OddTraces
open Row314Common13TicketData (Entry)
open Row314Common13PricedTable (Contacts)
open Row314AffineWordReplay (run sound)
abbrev Pair := ℕ × ℕ
abbrev val (p : Pair) (k : ℕ) := p.1+p.2*k

structure Ports where
  lower : Pair
  upper : Pair

def after (h : ℕ) (p : Pair) : Option Ports := do
  let l ← run h p.1 p.2
  let u ← run h (9*p.1-1) (9*p.2)
  return ⟨l,u⟩

theorem after_sound {p : Pair} {h : ℕ} {ports : Ports} (positive : 0<p.1)
    (check : after h p = some ports) (k : ℕ) :
    shortcutStep^[h] (val p k) = val ports.lower k ∧
    shortcutStep^[h] (9*val p k-1) = val ports.upper k := by
  cases h0 : run h p.1 p.2 with
  | none => simp [after,h0] at check
  | some l =>
    cases h1 : run h (9*p.1-1) (9*p.2) with
    | none => simp [after,h0,h1] at check
    | some u =>
      have equal : Ports.mk l u = ports := by simpa [after,h0,h1] using check
      subst ports
      refine ⟨sound _ _ _ _ _ h0 k, ?_⟩
      have arg : 9*val p k-1=(9*p.1-1)+(9*p.2)*k := by
        unfold val
        rw [Nat.mul_add, ←Nat.mul_assoc]
        omega
      rw [arg]
      exact sound _ _ _ _ _ h1 k

abbrev source (a b : ℕ) (e : Entry) : Pair := (a+b*e.first,b*e.stride)
abbrev donor (e : Entry) : Pair := (e.donorBase,e.donorStep)
abbrev dilate (p : Pair) : Pair := (3*p.1+2,3*p.2)

theorem dilation (p : Pair) (k : ℕ) : val (dilate p) k = 3*val p k+2 := by
  unfold dilate val
  ring

def allowed (signed : Bool) (clock : ℕ) (e : Entry) (u v : Pair) : Bool := decide
  ((e.configuration=1 ∧ u=v) ∨
   (signed=true ∧ e.sourceClock=clock ∧ u.1%3=2 ∧ u.2%3=0 ∧
    ((e.configuration=0 ∧ e.signs=1 ∧ u=dilate v) ∨
     (e.configuration=2 ∧ e.signs=2 ∧ v=dilate u))))

def checked (a b clock : ℕ) (signed : Bool) (e : Entry) : Bool :=
  match after e.sourceClock (source a b e), after e.donorClock (donor e) with
  | some s, some d =>
      decide (s.lower=(if e.crossed then d.upper else d.lower)) &&
        allowed signed clock e s.upper (if e.crossed then d.lower else d.upper)
  | _, _ => false

noncomputable def physical (a b clock : ℕ) (signed : Bool) (n : ℕ) : ℕ :=
  if signed then (Row314Common13UpperPorts.sign ((shortcutStep^[clock]) (9*(a+b*n)-1))).val else 0

theorem with_ports {a b clock : ℕ} {signed : Bool} (e : Entry) (k : ℕ) (s d : Ports)
    (sl : shortcutStep^[e.sourceClock] (a+b*(e.first+e.stride*k)) = val s.lower k ∧
      shortcutStep^[e.sourceClock] (9*(a+b*(e.first+e.stride*k))-1) = val s.upper k)
    (dl : shortcutStep^[e.donorClock] (val (donor e) k) = val d.lower k ∧
      shortcutStep^[e.donorClock] (9*val (donor e) k-1) = val d.upper k)
    (low : decide (s.lower=(if e.crossed then d.upper else d.lower)) = true)
    (shape : allowed signed clock e s.upper (if e.crossed then d.lower else d.upper) = true)
    (choice : e.signs.testBit (physical a b clock signed (e.first+e.stride*k))=true) :
    Contacts e.crossed (a+b*(e.first+e.stride*k)) (val (donor e) k) := by
  have directEq := of_decide_eq_true low
  have lower : shortcutStep^[e.sourceClock] (a+b*(e.first+e.stride*k)) =
      shortcutStep^[e.donorClock] (if e.crossed then 9*val (donor e) k-1 else val (donor e) k) := by
    cases side : e.crossed <;> simp only [side, Bool.false_eq_true, ite_false, ite_true] at directEq ⊢
    · exact sl.1.trans ((congrArg (fun f => val f k) directEq).trans dl.1.symm)
    · exact sl.1.trans ((congrArg (fun f => val f k) directEq).trans dl.2.symm)
  let v := (if e.crossed then d.lower else d.upper)
  have donorUp : shortcutStep^[e.donorClock] (if e.crossed then val (donor e) k else 9*val (donor e) k-1) =
      val v k := by
    cases side : e.crossed
    · simpa [v, side] using dl.2
    · simpa [v, side] using dl.1
  change allowed signed clock e s.upper v=true at shape
  unfold allowed at shape
  rcases of_decide_eq_true shape with ⟨_,same⟩ | ⟨sTrue,atClock,unit0,unit1,mode⟩
  · apply Row314Common13UpperPorts.direct e.crossed lower
    exact sl.2.trans ((congrArg (fun p => val p k) same).trans donorUp.symm)
  · subst signed
    let u := (shortcutStep^[e.sourceClock]) (9*(a+b*(e.first+e.stride*k))-1)
    have unit : u%3=2 := by simpa [u,sl.2,val,Nat.add_mod,Nat.mul_mod,unit0,unit1]
    have choice' : e.signs.testBit (Row314Common13UpperPorts.sign u).val=true := by
      simpa only [physical,ite_true,u,atClock] using choice
    rcases mode with ⟨_,bits,eqn⟩ | ⟨_,bits,eqn⟩
    · refine Row314Common13UpperPorts.at_clocks e.crossed .contract unit ?_ lower ?_
      · change Row314Common13UpperPorts.sign u=0
        apply Fin.ext
        have range := (Row314Common13UpperPorts.sign u).isLt
        by_contra nz
        have bad : (Row314Common13UpperPorts.sign u).val=1 := by omega
        rw [bits,bad] at choice'
        exact (by decide : Nat.testBit 1 1 ≠ true) choice'
      · change u=3*_+2
        exact sl.2.trans ((congrArg (fun p => val p k) eqn).trans ((dilation v k).trans
          (congrArg (fun x => 3*x+2) donorUp.symm)))
    · refine Row314Common13UpperPorts.at_clocks e.crossed .expand unit ?_ lower ?_
      · change Row314Common13UpperPorts.sign u=1
        apply Fin.ext
        have range := (Row314Common13UpperPorts.sign u).isLt
        by_contra nz
        have bad : (Row314Common13UpperPorts.sign u).val=0 := by omega
        simp [bits,bad] at choice'
      · change _=3*u+2
        exact donorUp.trans ((congrArg (fun p => val p k) eqn).trans ((dilation s.upper k).trans
          (congrArg (fun x => 3*x+2) sl.2.symm)))

theorem contacts {a b clock : ℕ} {signed : Bool} (e : Entry) (ha : 0<a)
    (pos : 0<e.donorBase) (ok : checked a b clock signed e=true) (k : ℕ)
    (choice : e.signs.testBit (physical a b clock signed (e.first+e.stride*k))=true) :
    Contacts e.crossed (a+b*(e.first+e.stride*k)) (val (donor e) k) := by
  cases hs : after e.sourceClock (source a b e) with
  | none => simp [checked,hs] at ok
  | some s =>
    cases hd : after e.donorClock (donor e) with
    | none => simp [checked,hs,hd] at ok
    | some d =>
      obtain ⟨low,shape⟩ := Bool.and_eq_true_iff.mp (by simpa only [checked,hs,hd] using ok)
      have base : 0<(source a b e).1 := by change 0<a+b*_; omega
      have sl := after_sound base hs k
      have dl := after_sound pos hd k
      have rewriteS : val (source a b e) k=a+b*(e.first+e.stride*k) := by unfold val source; ring
      rw [rewriteS] at sl
      exact with_ports e k s d sl dl low shape choice

#print axioms contacts
end CollatzConjecture.Row314Common13OddTraces
