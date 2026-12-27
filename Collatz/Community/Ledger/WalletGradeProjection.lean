import Collatz.Community.Ledger.WalletFixedShellProjection
namespace CollatzConjecture.WalletGradeProjection
open WalletFixedShellProjection

/-- The cost of each odd inverse step can be charged partly to the change of reciprocal gap. -/
theorem telescopes (w : List Bool) {C m g : ℚ} (c : 0<C) (p : 0<g) (ok : safe C w g) :
    4*C*((track w m g).1/(track w m g).2-m/g)  ≤ 
      w.length+2*C/(track w m g).2-2*C/g :=by
  induction w generalizing m g with
  | nil=>simp [track]
  | cons b w ih=>
    obtain ⟨own,tail⟩:=ok
    have now:=ih (m:=mag b m) (gap_pos p b) tail
    have step : 4*C*(mag b m/gap b g-m/g) ≤ 1+2*C/gap b g-2*C/g :=by
      cases b <;> simp only [mag,gap,Bool.false_eq_true,ite_false,ite_true]
      all_goals field_simp; nlinarith
    simp only [track,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem end_gap (w : List Bool) {C m g : ℚ} (c : 0<C) (p : 0<g) (initial : C ≤ g)
    (ok : safe C w g) : 2*C ≤ 3*(track w m g).2 :=by
  induction w generalizing m g with
  | nil=>simp [track];linarith
  | cons b w ih=>
    obtain ⟨own,tail⟩:=ok
    cases w with
    | nil=>cases b <;> simp [track,gap] <;> linarith
    | cons d v=>exact ih (gap_pos p b) tail.1 tail

theorem relative (w : List Bool) {C m g : ℚ} (c : 0<C) (p : 0<g) (initial : C ≤ g)
    (ok : safe C w g) : (track w m g).1/(track w m g).2 ≤ m/g+((w.length : ℚ)+3)/(4*C) :=by
  have t:=telescopes w (m:=m) c p ok
  have ep:=track_pos w (m:=m) p
  have last:=end_gap w (m:=m) c p initial ok
  have fee : 2*C/(track w m g).2 ≤ 3:=(div_le_iff₀ ep).2 (by linarith)
  have init : 0 ≤ 2*C/g:=by positivity
  have bound : (track w m g).1/(track w m g).2-m/g  ≤  ((w.length : ℚ)+3)/(4*C) :=by
    apply (le_div_iff₀ (show 0<4*C by positivity)).2
    nlinarith only [t,fee,init]
  linarith

#print axioms relative
end CollatzConjecture.WalletGradeProjection
