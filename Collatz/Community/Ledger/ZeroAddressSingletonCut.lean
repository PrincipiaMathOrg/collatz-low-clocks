import Collatz.Community.Ledger.LastExitComponent

/-!
# The zero-address singleton cut, certified by a bounded contact test

Part lean-7da0df267fa4.

Ports carry synchronous labels `(x, s)` (value `x + s*t`) along one stream of bits.  A target
port `g` whose evaluated argument stays even forever (its *zero address*, e.g. `t = -y/s` for an
odd slope `s`) has a sharp contact deadline: if `(P g 0).1 < 2^h`, any port that ever shares
its label already shares it at depth `h` (`Deadline.deadline`).  Section `Deadline` reproduces
kelvinleung's locally checked `RayZeroDeadline.rewind / hit / deadline` from
research note n-98efaea85a (not landed separately), so that this file builds on its own.

New here:
* `singleton_cut` / `singleton_cut_rev` : if no other port has `g`'s label at depth `h`, and no
  helper swap leaves or enters `g`, then `g` is joined to no other port by any sequence of
  helper swaps and equal-label transitions at any depth (`LastExitComponent.Move`), in
  either direction.
* `zeroPath`, `zeroBits` : the zero address of an odd-slope label, chosen bit by bit so that
  its argument is even; `zero_even` proves it stays even forever.
* `checkList` : a finite Boolean checker (run every listed label `h` steps on the zero
  address and compare with the target); `zero_cut_of_check` turns `checkList = true` plus
  `y < 2^h` into the cut for any port family whose non-target labels lie in the list.
* `no_payment_tree` : with the cut, no payment leaf on this address can exist, for any
  covering of the address by paid prefixes whose payments imply a connection on this stream.
* `ray29_buyer_arms` : the instance `Y = (1956916415, 3^19)`, `h = 31` against the other buyer
  arm `X = (1426592066453, 3^25)`, checked by `decide`.  The 27725 remaining ray-29 helpers are
  an explicit table hypothesis (`checkList ... = true` on that list) in `ray29_cut`; the table
  itself is not in this file.
-/

namespace CollatzConjecture.ZeroAddressSingletonCut
open RayLabelDescent LastExitComponent Relation

namespace Deadline

theorem rewind (b : Bool) (p q : Label) (ev : arg b q % 2 = 0)
    {m r : ℕ} (pos : 0 < m)
    (sl : (step b q).2 = m*(step b p).2)
    (gap : m*(step b p).1 + r ≤ (step b q).1) :
    ∃ n : ℕ, 0 < n ∧ q.2 = n*p.2 ∧ n*p.1 + 2*r ≤ q.1 := by
  have hq : step b q = (arg b q / 2,q.2) := ite_eq_right (by omega)
  rw [hq] at sl gap
  simp only at sl gap
  have he : 2*(arg b q/2) = q.1+b.toNat*q.2 := by unfold arg at *; omega
  by_cases h : arg b p % 2 = 1
  · have hp : step b p = ((3*arg b p+1)/2,3*p.2) := ite_eq_left h
    rw [hp] at sl gap
    simp only at sl gap
    have hd : 2*((3*arg b p+1)/2) = 3*(p.1+b.toNat*p.2)+1 := by unfold arg at *; omega
    refine ⟨m*3, by omega, by rw [sl,Nat.mul_assoc], ?_⟩
    rw [sl] at he
    nlinarith only [he, congrArg (m * ·) hd, gap, pos]
  · have hp : step b p = (arg b p/2,p.2) := ite_eq_right h
    rw [hp] at sl gap
    simp only at sl gap
    have hd : 2*(arg b p/2) = p.1+b.toNat*p.2 := by unfold arg at *; omega
    refine ⟨m,pos,sl,?_⟩
    rw [sl] at he
    nlinarith only [he, congrArg (m * ·) hd, gap]

variable {bits : ℕ → Bool} {p q : ℕ → Label}
variable (left : ∀ i, p (i+1) = step (bits i) (p i))
  (right : ∀ i, q (i+1) = step (bits i) (q i))
  (ev : ∀ i, arg (bits i) (q i) % 2 = 0)

include left right ev in
theorem hit (d : ℕ) (before : p d ≠ q d) (after : p (d+1) = q (d+1)) :
    ∃ m : ℕ, 0 < m ∧ (q 0).2 = m*(p 0).2 ∧ m*(p 0).1 + 2^d ≤ (q 0).1 := by
  rw [left,right] at after
  have eq : partner (p d) = q d := by
    rcases (collide _ _ _).mp after with e|h|h
    · exact (before e).elim
    · exact h.2
    · have := h.1; have := ev d; omega
  suffices aux : ∀ j i : ℕ, i+j = d →
      ∃ m : ℕ, 0 < m ∧ (q i).2 = m*(p i).2 ∧ m*(p i).1 + 2^j ≤ (q i).1 from
    aux d 0 (Nat.zero_add _)
  intro j
  induction j with
  | zero =>
    intro i hei
    have : i = d := by omega
    subst i
    rw [← eq]
    exact ⟨3,by decide,rfl,le_rfl⟩
  | succ j ih =>
    intro i hei
    obtain ⟨m,hm,hs,hg⟩ := ih (i+1) (by omega)
    rw [left,right] at hs hg
    rw [pow_succ']
    exact rewind _ _ _ (ev i) hm hs hg

include left right ev in
theorem deadline (h : ℕ) (cap : (q 0).1 < 2^h) :
    (∃ d, p d = q d) ↔ p h = q h := by
  refine ⟨?_,fun e => ⟨h,e⟩⟩
  rintro ⟨d,hd⟩
  by_cases hle : d ≤ h
  · clear cap
    induction h, hle using Nat.le_induction with
    | base => exact hd
    | succ k _ ih =>
      rw [left,right,ih]
  · have back : ∀ k, h ≤ k → p k = q k → p h = q h := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact id
      | succ i hi ih =>
        intro eq
        by_cases e : p i = q i
        · exact ih e
        · obtain ⟨_,_,_,hg⟩ := hit left right ev i e eq
          have : 2^h ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) hi
          omega
    exact back d (by omega) hd

end Deadline

section Cut
variable {ι : Type*} {P : ι → ℕ → Label} {Swap : ι → ι → Prop} {bits : ℕ → Bool}

/-- Singleton cut: the target `g` is joined to no other port. -/
theorem singleton_cut (stream : ∀ i t, P i (t+1) = step (bits t) (P i t)) {g goal : ι}
    (ev : ∀ t, arg (bits t) (P g t) % 2 = 0) (h : ℕ) (cap : (P g 0).1 < 2^h)
    (closed : ∀ j, Swap g j → j = g) (miss : ∀ j, j ≠ g → P j h ≠ P g h)
    (hgoal : goal ≠ g) : ¬ ReflTransGen (Move P Swap) g goal := by
  refine no_join_of_separated ({g} : Set ι) ?_ ?_ (Set.mem_singleton g) hgoal
  · intro i j hs hi
    rw [Set.mem_singleton_iff] at hi ⊢
    rw [hi] at hs
    exact closed j hs
  · intro i hi j hj d hd
    rw [Set.mem_singleton_iff] at hi hj
    rw [hi] at hd
    exact miss j hj ((Deadline.deadline (stream j) (stream g) ev h cap).1 ⟨d, hd.symm⟩)

/-- The same cut in the other direction: no other port reaches `g`. -/
theorem singleton_cut_rev (stream : ∀ i t, P i (t+1) = step (bits t) (P i t)) {g start : ι}
    (ev : ∀ t, arg (bits t) (P g t) % 2 = 0) (h : ℕ) (cap : (P g 0).1 < 2^h)
    (closed : ∀ i, Swap i g → i = g) (miss : ∀ j, j ≠ g → P j h ≠ P g h)
    (hstart : start ≠ g) : ¬ ReflTransGen (Move P Swap) start g := by
  refine no_join_of_separated ({g}ᶜ : Set ι) ?_ ?_ hstart (fun hg => hg rfl)
  · intro i j hs hi hj
    rw [Set.mem_singleton_iff] at hj
    rw [hj] at hs
    exact hi (closed i hs)
  · intro i hi j hj d hd
    have hj' : j = g := by
      by_contra hne
      exact hj hne
    rw [hj'] at hd
    exact miss i hi ((Deadline.deadline (stream i) (stream g) ev h cap).1 ⟨d, hd⟩)

end Cut

/-! ## The zero address and the finite checker -/

/-- Labels run `n` steps along `bits`. -/
def run (bits : ℕ → Bool) : ℕ → Label → Label
  | 0, p => p
  | n+1, p => step (bits n) (run bits n p)

/-- The target's own path on its zero address: each bit makes its argument even. -/
def zeroPath (g : Label) : ℕ → Label
  | 0 => g
  | n+1 => step ((zeroPath g n).1 % 2 == 1) (zeroPath g n)

/-- The zero address of `g`, bit by bit. -/
def zeroBits (g : Label) (n : ℕ) : Bool := (zeroPath g n).1 % 2 == 1

theorem arg_parityBit (p : Label) (hs : p.2 % 2 = 1) : arg (p.1 % 2 == 1) p % 2 = 0 := by
  unfold arg
  rcases Nat.mod_two_eq_zero_or_one p.1 with h | h
  · have hb : (p.1 % 2 == 1) = false := by simp [h]
    rw [hb]
    simp only [Bool.toNat_false, zero_mul, Nat.add_zero]
    exact h
  · have hb : (p.1 % 2 == 1) = true := by simp [h]
    rw [hb]
    simp only [Bool.toNat_true, one_mul]
    omega

theorem zeroPath_snd (g : Label) (hs : g.2 % 2 = 1) : ∀ n, (zeroPath g n).2 = g.2
  | 0 => rfl
  | n+1 => by
    have ih := zeroPath_snd g hs n
    have ev := arg_parityBit (zeroPath g n) (by rw [ih]; exact hs)
    show (step ((zeroPath g n).1 % 2 == 1) (zeroPath g n)).2 = g.2
    unfold step
    rw [if_neg (by omega)]
    exact ih

/-- On its zero address an odd-slope target stays even forever. -/
theorem zero_even (g : Label) (hs : g.2 % 2 = 1) (n : ℕ) :
    arg (zeroBits g n) (zeroPath g n) % 2 = 0 :=
  arg_parityBit (zeroPath g n) (by rw [zeroPath_snd g hs n]; exact hs)

theorem run_succ (bits : ℕ → Bool) (t : ℕ) (p : Label) :
    run bits (t+1) p = step (bits t) (run bits t p) := rfl

theorem run_zeroBits (g : Label) : ∀ n, run (zeroBits g) n g = zeroPath g n
  | 0 => rfl
  | n+1 => by
    rw [run_succ, run_zeroBits g n]
    rfl

/-- Finite checker: no listed label agrees with the target after `h` steps. -/
def checkList (bits : ℕ → Bool) (h : ℕ) (g : Label) (L : List Label) : Bool :=
  L.all fun x => decide (run bits h x ≠ run bits h g)

theorem checkList_spec {bits : ℕ → Bool} {h : ℕ} {g : Label} {L : List Label}
    (hc : checkList bits h g L = true) : ∀ x ∈ L, run bits h x ≠ run bits h g :=
  fun x hx => of_decide_eq_true (List.all_eq_true.mp hc x hx)

/-- The zero-address singleton cut from a finite check.  Ports `i` start at `init i` and run on
the target's zero address; every non-target port starts at a label of `L`. -/
theorem zero_cut_of_check {ι : Type*} {Swap : ι → ι → Prop} (init : ι → Label) {g goal : ι}
    (hs : (init g).2 % 2 = 1) (h : ℕ) (cap : (init g).1 < 2^h) (L : List Label)
    (mem : ∀ j, j ≠ g → init j ∈ L) (hc : checkList (zeroBits (init g)) h (init g) L = true)
    (closed : ∀ j, Swap g j → j = g) (closed' : ∀ i, Swap i g → i = g) (hgoal : goal ≠ g) :
    ¬ ReflTransGen (Move (fun i t => run (zeroBits (init g)) t (init i)) Swap) g goal ∧
    ¬ ReflTransGen (Move (fun i t => run (zeroBits (init g)) t (init i)) Swap) goal g := by
  have stream : ∀ i t, run (zeroBits (init g)) (t+1) (init i) =
      step (zeroBits (init g) t) (run (zeroBits (init g)) t (init i)) := fun _ _ => rfl
  have ev : ∀ t, arg (zeroBits (init g) t) (run (zeroBits (init g)) t (init g)) % 2 = 0 := by
    intro t
    rw [run_zeroBits]
    exact zero_even _ hs t
  have miss : ∀ j, j ≠ g →
      run (zeroBits (init g)) h (init j) ≠ run (zeroBits (init g)) h (init g) :=
    fun j hj => checkList_spec hc _ (mem j hj)
  exact ⟨singleton_cut (P := fun i t => run (zeroBits (init g)) t (init i)) stream ev h cap
      closed miss hgoal,
    singleton_cut_rev (P := fun i t => run (zeroBits (init g)) t (init i)) stream ev h cap
      closed' miss hgoal⟩

/-- No paid prefix on the address: if every payment on a prefix of this address yields a
connection on this stream (the explicit table/payment assumption) and the cut holds, then no
prefix of the address is paid, so no finite synchronous payment tree covers the address. -/
theorem no_payment_tree {Paid : ℕ → Prop} {Conn : Prop} (pay : ∀ n, Paid n → Conn)
    (cut : ¬ Conn) : ∀ n, ¬ Paid n :=
  fun n hn => cut (pay n hn)

/-! ## The ray-29 instance -/

/-- The zero-address buyer arm `Y` of ray 29 and the other buyer arm `X`. -/
def Y29 : Label := (1956916415, 3^19)
def X29 : Label := (1426592066453, 3^25)

theorem Y29_odd : Y29.2 % 2 = 1 := by decide
theorem Y29_cap : Y29.1 < 2^31 := by decide

set_option maxRecDepth 100000 in
/-- The other buyer arm does not meet `Y` by depth 31 on `Y`'s zero address (kernel evaluation). -/
theorem ray29_buyer_arms : checkList (zeroBits Y29) 31 Y29 [X29] = true := by decide +kernel

/-- Ray-29 cut with the helper table as an explicit hypothesis: if every helper arm in `Hs`
passes the depth-31 check (arithmetic over the 27725 remaining helpers, n-98efaea85a), then on
`Y`'s zero address `Y` is separated from every other port, in particular from `X`. -/
theorem ray29_cut {ι : Type*} {Swap : ι → ι → Prop} (init : ι → Label) {g goal : ι}
    (hg : init g = Y29) (Hs : List Label) (mem : ∀ j, j ≠ g → init j ∈ X29 :: Hs)
    (table : checkList (zeroBits Y29) 31 Y29 Hs = true)
    (closed : ∀ j, Swap g j → j = g) (closed' : ∀ i, Swap i g → i = g) (hgoal : goal ≠ g) :
    ¬ ReflTransGen (Move (fun i t => run (zeroBits (init g)) t (init i)) Swap) g goal ∧
    ¬ ReflTransGen (Move (fun i t => run (zeroBits (init g)) t (init i)) Swap) goal g := by
  have hc : checkList (zeroBits (init g)) 31 (init g) (X29 :: Hs) = true := by
    rw [hg]
    unfold checkList at table ⊢
    rw [List.all_cons, Bool.and_eq_true]
    exact ⟨List.all_eq_true.mp ray29_buyer_arms X29 (List.mem_singleton_self _), table⟩
  exact zero_cut_of_check init (by rw [hg]; exact Y29_odd) 31 (by rw [hg]; exact Y29_cap)
    (X29 :: Hs) mem hc closed closed' hgoal

#print axioms singleton_cut
#print axioms singleton_cut_rev
#print axioms zero_cut_of_check
#print axioms ray29_buyer_arms
#print axioms ray29_cut

end CollatzConjecture.ZeroAddressSingletonCut
