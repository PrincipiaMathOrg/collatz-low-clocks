import Collatz.Community.Ledger.OriginalParentReturnWords

/-!
# Composing ordinary returns of the original pair, in either orientation

A whole return path preserves the same meeting problem. Its contraction is
the product of the individual guarantees. The next dyadic return can always
be imposed on a nonempty progression, independently of the earlier choices.
-/
namespace CollatzConjecture.OriginalParentReturnChains

open Function OriginalParentReturnWords

inductive Run : List ReturnWord → ℕ → ℕ → Prop
  | nil (C : ℕ) : Run [] C C
  | cons (w : ReturnWord) (t : ℕ) {ws : List ReturnWord} {C : ℕ}
      (later : Run ws (w.child t) C) : Run (w::ws) (w.parent t) C

def budget (ws : List ReturnWord) := (ws.map ReturnWord.clock).sum
def gain (ws : List ReturnWord) := (ws.map ReturnWord.gain).prod

theorem Run.meeting {ws B C} (h : Run ws B C) :
    Meet B (9*B-1) ↔ Meet C (9*C-1) := by
  induction h with
  | nil => rfl
  | cons w t _ ih => exact (w.meeting_iff t).trans ih

private theorem label_iter {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j x : ℕ) :
    P x ↔ P (shortcutStep^[j] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (inv x).trans (ih (shortcutStep x))

/-- The equivalence transports any invariant label in both directions.
Temporary parents in a path need no sparse-membership or tariff argument. -/
theorem Run.labels {ws B C} (h : Run ws B C) {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (P B ↔ P (9*B-1)) ↔ (P C ↔ P (9*C-1)) := by
  induction h with
  | nil => rfl
  | cons w t _ ih =>
    apply Iff.trans _ ih
    have e:=w.endpoints t
    rw [label_iter inv w.clock (w.parent t),label_iter inv w.clock (9*w.parent t-1)]
    cases r:w.reversed <;> simp only [r,orient,Prod.mk.injEq] at e <;> rw [e.1,e.2]
    exact iff_comm

theorem Run.contraction {ws B C} (h : Run ws B C) : gain ws*C≤B := by
  induction h with
  | nil => simp [gain]
  | cons w t _ ih =>
    change (w.gain*gain _)*_≤_
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans (w.contracts t)

private theorem run_live {ws B C} (h : Run ws B C) (p : 0<B) (phase : B%9=1) :
    0<C ∧ C%9=1 := by
  induction h with
  | nil => exact ⟨p,phase⟩
  | cons w t _ ih => exact ih (w.child_phase t).1 (w.child_phase t).2

private theorem le_source {ws B C} (h : Run ws B C) : C≤B := by
  induction h with
  | nil => rfl
  | cons w t _ ih => exact ih.trans (w.smaller t).le

theorem Run.terminal {w ws B C} (h : Run (w::ws) B C) : 0<C ∧ C%9=1 ∧ C<B := by
  cases h with
  | cons w t tail =>
    have phase:=run_live tail (w.child_phase t).1 (w.child_phase t).2
    exact ⟨phase.1,phase.2,(le_source tail).trans_lt (w.smaller t)⟩

private theorem address {X b d p r : ℕ} (db : b<d) (dp : 0<d) :
    (∃ t, X=b+d*t ∧ t ≡ r [MOD p]) ↔ X ≡ b+d*r [MOD d*p] := by
  constructor
  · rintro ⟨t,rfl,e⟩
    exact (e.mul_left' d).add_left b
  · intro e
    have atBase : X ≡ b [MOD d] := (e.of_dvd (dvd_mul_right d p)).trans (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _))
    have eq : X%d=b%d := atBase
    have residue : X%d=b := eq.trans (Nat.mod_eq_of_lt db)
    have form : X=b+d*(X/d) := by rw [←residue,Nat.mod_add_div]
    refine ⟨X/d,form,?_⟩
    have cmp : b+d*(X/d) ≡ b+d*r [MOD d*p] := (congrArg (·%(d*p)) form).symm.trans e
    exact Nat.ModEq.mul_left_cancel' dp.ne' (Nat.ModEq.add_left_cancel' b cmp)

/-- For every prescribed ordering there is exactly one source residue
modulo two to the sum of the ordinary block lengths. -/
theorem source_class (ws : List ReturnWord) :
    ∃ a<2^budget ws, ∀ B, (∃ C, Run ws B C) ↔ B ≡ a [MOD 2^budget ws] := by
  induction ws with
  | nil => exact ⟨0,by decide,fun B => ⟨fun _ => Nat.mod_one B,fun _ => ⟨_,.nil _⟩⟩⟩
  | cons w ws ih =>
    obtain ⟨a,_,tail⟩:=ih
    obtain ⟨r,small,child⟩:=w.child_address (budget ws) a
    have hsum : 2^budget (w::ws)=2^w.clock*2^budget ws := by
      simp only [budget,List.map_cons,List.sum_cons,pow_add]
    have base:=w.arithmetic.2.1
    have width : w.parentBase+2^w.clock*r<2^w.clock*2^budget ws := calc
      _ < 2^w.clock+2^w.clock*r := Nat.add_lt_add_right base _
      _ = 2^w.clock*(r+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ small
    rw [hsum]
    refine ⟨_,width,fun B => ?_⟩
    rw [←address base (by positivity)]
    constructor
    · rintro ⟨C,h⟩
      cases h with
      | cons _ t later => exact ⟨t,rfl,(child t).mp ((tail _).mp ⟨C,later⟩)⟩
    · rintro ⟨t,form,res⟩
      obtain ⟨C,h⟩:=(tail _).mpr ((child t).mpr res)
      exact ⟨C,form ▸ Run.cons w t h⟩

private theorem first_form {B C w ws} (h : Run (w::ws) B C) : ∃ t, B=w.parent t := by
  cases h with | cons _ t _ => exact ⟨t,rfl⟩

/-- Every nonempty itinerary starting with the physical branch has arbitrarily
large genuine (2;1,4) profile representatives. The sparse survival test is
separate and can use the actual source of a physical paper row. -/
theorem physical_parents (ws : List ReturnWord) (D : ℕ) :
    ∃ B>D, B%144=10 ∧ ∃ C, Run (physical::ws) B C := by
  obtain ⟨a,_,shape⟩:=source_class (physical::ws)
  let p:=2^budget (physical::ws)
  have pp : 0<p := by dsimp only [p];positivity
  let z:=Nat.chineseRemainder ((by decide : Nat.Coprime 2 9).pow_left (budget (physical::ws))) a 1
  let B:=z.val+(p*9)*(D+1)
  have hi : D<B := by have lb:=Nat.le_mul_of_pos_left (D+1) (Nat.mul_pos pp (by decide : 0<9));dsimp only [B];omega
  have cp : p∣p*9*(D+1) := ⟨9*(D+1),by ring⟩
  have cq : 9∣p*9*(D+1) := ⟨p*(D+1),by ring⟩
  have dy : B ≡ a [MOD p] := by
    simpa only [B,Nat.add_zero] using z.prop.1.add (Nat.modEq_zero_iff_dvd.mpr cp)
  have ter' : B ≡ 1 [MOD 9] := by
    simpa only [B,Nat.add_zero] using z.prop.2.add (Nat.modEq_zero_iff_dvd.mpr cq)
  obtain ⟨C,h⟩ := (shape B).mpr dy
  have ter : B%9=1 := ter'
  obtain ⟨t,form⟩:=first_form h
  have low : B%16=10 := by rw [form];change (3978+32768*t)%16=10;omega
  exact ⟨B,hi,by omega,C,h⟩

def branch (flippedOrder : Bool) := if flippedOrder then flipped else physical

theorem sufficient_gain (bs : List Bool) (depth : 5≤bs.length) :
    9*196609<gain (bs.map branch) := by
  have factors (xs : List Bool) : 18^xs.length≤gain (xs.map branch) := by
    induction xs with
    | nil => decide
    | cons b xs ih =>
      simp only [List.length_cons,List.map_cons,gain,List.prod_cons,pow_succ']
      apply Nat.mul_le_mul _ ih
      cases b <;> decide
  exact (by decide : 9*196609<(18:ℕ)^5).trans_le
    ((Nat.pow_le_pow_right (by decide : 0<(18:ℕ)) depth).trans (factors bs))

/-- Neither of the two certified returns can begin at a stopped input. -/
def Stopped (B : ℕ) : Prop := B%32768 ≠ 3978 ∧ B%512 ≠ 185

private theorem entrances (B : ℕ) :
    (∃ b t, B=(branch b).parent t) ↔ ¬Stopped B := by
  constructor
  · rintro ⟨b,t,rfl⟩ h
    cases b with
    | false =>
      change (3978+32768*t)%32768≠3978 ∧ _ at h
      exact h.1 (by omega)
    | true =>
      change _ ∧ (185+512*t)%512≠185 at h
      exact h.2 (by omega)
  · intro h
    unfold Stopped at h
    by_cases e : B%32768=3978
    · exact ⟨false,B/32768,by change B=3978+32768*(B/32768);omega⟩
    · have f : B%512=185 := by by_contra f;exact h ⟨e,f⟩
      exact ⟨true,B/512,by change B=185+512*(B/512);omega⟩

private theorem unique_entrance {b d : Bool} {t s : ℕ}
    (same : (branch b).parent t=(branch d).parent s) : b=d ∧ t=s := by
  cases b <;> cases d
  · change 3978+32768*t=3978+32768*s at same
    exact ⟨rfl,by omega⟩
  · change 3978+32768*t=185+512*s at same
    have parity := congrArg (·%2) same
    norm_num [Nat.add_mod,Nat.mul_mod] at parity
  · change 185+512*t=3978+32768*s at same
    have parity := congrArg (·%2) same
    norm_num [Nat.add_mod,Nat.mul_mod] at parity
  · change 185+512*t=185+512*s at same
    exact ⟨rfl,by omega⟩

/-- Iterating both returns until neither address occurs always terminates. -/
theorem normal_form (B : ℕ) : ∃ (bs : List Bool) (C : ℕ), Run (bs.map branch) B C ∧ Stopped C := by
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    by_cases halt : Stopped B
    · exact ⟨[],B,Run.nil B,halt⟩
    obtain ⟨b,t,rfl⟩ := (entrances B).mpr halt
    obtain ⟨bs,C,tail,stop⟩ := ih _ ((branch b).smaller t)
    exact ⟨b::bs,C,Run.cons _ t tail,stop⟩

private theorem first_child {b : Bool} {bs : List Bool} {B C : ℕ}
    (h : Run ((b::bs).map branch) B C) :
    ∃ t, B=(branch b).parent t ∧ Run (bs.map branch) ((branch b).child t) C := by
  cases h with | cons _ t tail => exact ⟨t,rfl,tail⟩

/-- The maximal itinerary and its terminal input are uniquely determined. -/
theorem unique_normal_form {B C D : ℕ} {bs ds : List Bool}
    (h : Run (bs.map branch) B C) (hC : Stopped C)
    (k : Run (ds.map branch) B D) (hD : Stopped D) : bs=ds ∧ C=D := by
  induction bs generalizing B ds with
  | nil =>
    cases h
    cases ds with
    | nil => cases k;exact ⟨rfl,rfl⟩
    | cons d ds =>
      obtain ⟨t,e,_⟩ := first_child k
      exact ((entrances _).mp ⟨d,t,e⟩ hC).elim
  | cons b bs ih =>
    obtain ⟨t,rfl,tail⟩ := first_child h
    cases ds with
    | nil =>
      cases k
      exact ((entrances _).mp ⟨b,t,rfl⟩ hD).elim
    | cons d ds =>
      obtain ⟨s,e,rest⟩ := first_child k
      obtain ⟨rfl,rfl⟩ := unique_entrance e
      obtain ⟨rfl,last⟩ := ih tail rest
      exact ⟨rfl,last⟩

#print axioms Run.meeting
#print axioms Run.labels
#print axioms source_class
#print axioms physical_parents
#print axioms normal_form
#print axioms unique_normal_form
end CollatzConjecture.OriginalParentReturnChains
