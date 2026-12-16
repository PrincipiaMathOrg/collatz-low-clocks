import Collatz.Community.Ledger.ShortPairedMeetingWords
import Collatz.Community.Ledger.PermutedMeetingShareCeiling

/-!
# Literal ordered paired-block paths and their terminal ternary class

The starter, expanding block and returning block are given by their actual
ordinary shortcut parities. For every ordering, the lower-arm path fixes
its affine intercept. Together with the original parent residue and final
affine relation, it fixes one terminal class modulo 3^(O+20). This class
is computed from the word, including when no occurrence is known.
-/

namespace CollatzConjecture.LiteralPairedMeetingWords

open Function Monks
open ShortPairedMeetingWords (Grammar head)
open PermutedMeetingShareCeiling (length odds Occurrence)
open TriplingOneFamilySparseRequests (drops)
open SparseRowZeroPrefixCodes
open private slope_of_path from Collatz.Community.Ledger.SparseRowZeroPrefixCodes

private def letters (s : String) : List Bool := s.toList.map (fun c => c == 'O')

/-- True selects the expanding block and false selects the returning block. -/
def grammar : Grammar where
  start := letters "EOEEEOEEEEOOEEE"
  block := fun b => if b then letters "OOOOOOOOOOEOOOEEEOEEEE" else letters "EOEEOOOOEOEEEEOOEEE"
  start_length := by decide
  block_lo := by intro b;cases b <;> decide
  block_hi := by intro b;cases b <;> decide

theorem starter_spec : grammar.start.length=15 ∧ oddCount grammar.start=4 ∧
    correction grammar.start=5462 := by decide +kernel

theorem expanding_spec : (grammar.block true).length=22 ∧ oddCount (grammar.block true)=14 ∧
    correction (grammar.block true)=4947833 := by decide +kernel

theorem returning_spec : (grammar.block false).length=19 ∧ oddCount (grammar.block false)=8 ∧
    correction (grammar.block false)=118982 := by decide +kernel

private theorem counts (w : List Bool) :
    (w.flatMap grammar.block).length=22*w.count true+19*w.count false ∧
    oddCount (w.flatMap grammar.block)=14*w.count true+8*w.count false := by
  induction w with
  | nil => decide
  | cons b w ih =>
    obtain ⟨len,cnt⟩ := ih
    cases b <;>
      simp [List.flatMap_cons,oddCount_append,len,cnt,
        expanding_spec.1,expanding_spec.2.1,returning_spec.1,returning_spec.2.1] <;> omega

theorem length_eq (w : List Bool) : (head grammar w).length=length w := by
  rw [head,List.length_append,starter_spec.1,(counts w).1,length];omega

theorem odds_eq (w : List Bool) : oddCount (head grammar w)=odds w := by
  rw [head,oddCount_append,starter_spec.2.1,(counts w).2,odds];omega

/-- The ordered affine intercept of the complete physical lower path. -/
def q (w : List Bool) : ℕ := correction (head grammar w)

private def rhs (w : List Bool) : ℕ :=
  3^(odds w+7)*2041573258+2^(length w)*49218+3^7*q w

private def solution (D Q v : ℕ) (co : D.Coprime Q) : ℕ :=
  ((Nat.chineseRemainder co 0 v).val / D)%Q

private theorem solution_spec {D Q v : ℕ} (dp : 0<D) (qp : 0<Q) (co : D.Coprime Q) :
    solution D Q v co < Q ∧ D*solution D Q v co ≡ v [MOD Q] := by
  let z:=Nat.chineseRemainder co 0 v
  obtain ⟨k,eqn⟩ := Nat.modEq_zero_iff_dvd.mp z.prop.1
  change z.val=D*k at eqn
  have form : solution D Q v co=k%Q := by
    change (z.val/D)%Q=_
    rw [eqn,Nat.mul_div_cancel_left _ dp]
  rw [form]
  exact ⟨Nat.mod_lt _ qp,((Nat.mod_modEq k Q).mul_left D).trans (eqn ▸ z.prop.2)⟩

/-- A computable ternary class of terminal addresses for the exact ordered
word. No sample trajectory or physical existence hypothesis enters it. -/
def a (w : List Bool) : ℕ :=
  solution (2^(length w+15)) (3^(odds w+20)) (rhs w) ((by decide : Nat.Coprime 2 3).pow _ _)

theorem address_spec (w : List Bool) :
    a w < 3^(odds w+20) ∧ 2^(length w+15)*a w ≡
      3^(odds w+7)*2041573258+2^(length w)*49218+3^7*q w [MOD 3^(odds w+20)] :=
  solution_spec (by positivity) (by positivity) _

/-- Every ordered word has actual ordinary lower paths at arbitrarily large
parents of the indicated original row, already satisfying the terminal
affine equation. This realization precedes the two balance and source tests. -/
theorem cofinal_lower_heads (w : List Bool) (H : ℕ) : ∃ B X t : ℕ,
    H < B ∧ 0 < X ∧ 2*B=6561*X+6581 ∧ B ≡ 2041573258 [MOD 3^13] ∧
    Path (head grammar w) B (shortcutStep^[length w] B) ∧
      32768*t=2187*shortcutStep^[length w] B+49218 := by
  let L:=2^(length w)
  let P:=2^(length w+15)
  let A:=3^(odds w)
  let D:=A*1594323
  let c:=A*2041573258+q w
  let v:=(P-1)*c+L*14586
  have pp : 0<P := by dsimp only [P];positivity
  have ap : 0<A := by dsimp only [A];positivity
  have dp : 0<D := by dsimp only [D];positivity
  have form : P=L*32768 := by dsimp [P,L];rw [pow_add,show (2:ℕ)^15=32768 by decide]
  have co : D.Coprime P := by
    have de : D=3^(odds w+13) := by dsimp only [D,A];rw [pow_add,show (3:ℕ)^13=1594323 by decide]
    rw [de];exact (by decide : Nat.Coprime 3 2).pow _ _
  let r:=solution D P v co
  let s:=r+(H+L*14586+1)*P
  let B:=2041573258+1594323*s
  have sbase : s ≡ r [MOD P] := Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl r)
  have slope : D*s ≡ v [MOD P] := (sbase.mul_left D).trans (solution_spec dp pp co).2
  have pc : (P-1)*c+c=P*c := by rw [←Nat.succ_mul,show (P-1).succ=P by omega]
  have cc : v+c=P*c+L*14586 := by dsimp only [v];omega
  have lin : D*s+c=A*B+q w := by dsimp only [D,c,B];ring
  have full := slope.add_right c
  rw [lin,cc] at full
  have zero : P*c+L*14586 ≡ L*14586 [MOD P] := by
    simpa only [Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right P c)).add_right (L*14586)
  have pay := full.trans zero
  have bigs := Nat.le_mul_of_pos_right (H+L*14586+1) pp
  have bigB : H < B ∧ L*14586 ≤ B := by dsimp only [B,s];omega
  have cap := bigB.2.trans (Nat.le_mul_of_pos_left B ap)
  obtain ⟨k,kform⟩ := (Nat.modEq_iff_exists_eq_add (by omega : L*14586 ≤ A*B+q w)).mp pay.symm
  let N:=14586+32768*k
  have eqn : A*B+q w=L*N := by rw [kform,form];dsimp only [N];ring
  have run : Path (head grammar w) B N := path_of_equation _ _ _ (Nat.zero_lt_of_lt bigB.1) (by
    rw [length_eq,odds_eq];exact eqn)
  have endpt := run.iterate
  rw [length_eq] at endpt
  have row : B ≡ 2041573258 [MOD 3^13] := by
    change 2041573258+1594323*s ≡ 2041573258 [MOD 1594323]
    rw [Nat.mul_comm 1594323 s]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  refine ⟨B,622335+486*s,975+2187*k,bigB.1,by omega,by dsimp only [B];omega,row,?_,?_⟩
  · rw [endpt];exact run
  · rw [endpt];dsimp only [N];omega

/-- Actual row data, an ordinary lower path in the literal parities, and
the inclusive survival test for its source. -/
structure Physical (w : List Bool) (B X t : ℕ) : Prop where
  parent_pos : 0<B
  source_pos : 0<X
  source_eq : 2*B=6561*X+6581
  parent_class : B ≡ 2041573258 [MOD 3^13]
  lower_balance : 64*2^(length w) ≤ 3^(odds w)
  upper_balance : 3^(odds w) ≤ 74*2^(length w)
  path : Path (head grammar w) B (shortcutStep^[length w] B)
  terminal : 32768*t=2187*shortcutStep^[length w] B+49218
  endpoint : shortcutStep^[length w+16] X=t-1
  live : drops X (Nat.size X) X=false

theorem path_of_physical {w : List Bool} {B X t : ℕ} (h : Physical w B X t) :
    ∃ z, Path (head grammar w) B z := ⟨_,h.path⟩

private theorem intercept_of_physical {w : List Bool} {B X t : ℕ} (h : Physical w B X t) :
    2^(length w)*shortcutStep^[length w] B=3^(odds w)*B+q w := by
  have eqn:=h.path.equation.symm
  rw [length_eq,odds_eq] at eqn
  exact eqn

/-- Clearing the two dyadic denominators before reducing gives this exact
physical identity. Its integer intercept is the correction of the whole word. -/
theorem terminal_equation {w : List Bool} {B X t : ℕ} (h : Physical w B X t) :
    2^(length w+15)*t=3^(odds w+7)*B+2^(length w)*49218+3^7*q w := by
  let M:=length w
  let O:=odds w
  let N:=shortcutStep^[M] B
  have eqn : 2^M*N=3^O*B+q w := intercept_of_physical h
  have term : 32768*t=2187*N+49218 := h.terminal
  change 2^(M+15)*t=3^(O+7)*B+2^M*49218+3^7*q w
  calc
    2^(M+15)*t = 2^M*(32768*t) := by rw [pow_add,show (2:ℕ)^15=32768 by decide,Nat.mul_assoc]
    _ = 2187*(2^M*N)+2^M*49218 := by rw [term];ring
    _ = _ := by rw [eqn,pow_add 3 O 7];ring

theorem terminal_class {w : List Bool} {B X t : ℕ} (h : Physical w B X t) :
    t ≡ a w [MOD 3^(odds w+20)] := by
  have scale := h.parent_class.mul_left' (3^(odds w+7))
  rw [←pow_add,show odds w+7+13=odds w+20 by omega] at scale
  have phase := (scale.add_right (2^(length w)*49218)).add_right (3^7*q w)
  rw [←terminal_equation h] at phase
  exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow _ _)
    (phase.trans (address_spec w).2.symm)

/-- Each literal physical occurrence supplies every receipt field used by
the share ceiling, including the predetermined address for its ordering. -/
theorem occurrence {w : List Bool} {B X t : ℕ} (h : Physical w B X t) :
    Occurrence q a w B X t := by
  have slope := slope_of_path h.path
  rw [length_eq,odds_eq] at slope
  exact ⟨⟨h.parent_pos,h.source_pos,h.source_eq,h.lower_balance,h.upper_balance,slope,
    intercept_of_physical h,h.terminal,terminal_class h⟩,h.endpoint,h.live⟩

#print axioms starter_spec
#print axioms expanding_spec
#print axioms returning_spec
#print axioms address_spec
#print axioms cofinal_lower_heads
#print axioms terminal_equation
#print axioms occurrence
end CollatzConjecture.LiteralPairedMeetingWords
