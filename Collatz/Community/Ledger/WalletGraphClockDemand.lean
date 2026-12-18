import Collatz.Community.Ledger.RayComponentReduction

namespace CollatzConjecture.WalletGraphClockDemand
open RayComponentCore
local notation "T" => shortcutStep

def At (m z : ℕ) (e : Edge) : Prop :=
  T^[m] (evalAt e.1 z) = T^[m] (evalAt e.2 z)

private theorem colors {m z : ℕ} {es : List Edge}
    (h : ∀ e∈es,At m z e) (v : ℕ) :
    Paid (fun n=>T^[m] n=v) z es :=by
  intro e mem
  change (T^[m] _=v) ↔ (T^[m] _=v)
  rw [h e mem]

private theorem joined {m z : ℕ} {es : List Edge} (h : ∀ e∈es,At m z e)
    {g : Edge} (hit : find (merge es) g.1 128 = find (merge es) g.2 128) :
    At m z g :=by
  let v := T^[m] (evalAt g.2 z)
  have hm := (colors h v).merge_sound
  have l := hm.find_sound g.1 128
  have r := hm.find_sound g.2 128
  rw [hit] at l
  exact l.mpr (r.mp rfl)

private theorem compressed {m z : ℕ} {es : List Edge} (h : ∀ e∈es,At m z e) :
    ∀ e∈(merge es).toList,At m z e :=by
  intro e mem
  exact (((colors h (T^[m] (evalAt e.2 z))).merge_sound.compress) e mem).mpr rfl

private theorem child_eval (a : Label) (r t : ℕ) :
    evalAt (child r a) t = T (evalAt a (r+2*t)) :=by
  have lift : evalAt a (r+2*t)=evalAt (restrict r a) t :=by
    simp only [evalAt,restrict];ring
  rw [lift]
  generalize h : restrict r a = x
  have even : x.2%2=0 :=by rw [←h];simp [restrict]
  change evalAt (advance (restrict r a)) t = T (evalAt x t)
  rw [h]
  unfold advance
  rw [ite_eq_left even]
  have scale : x.2*t=2*(x.2/2*t) :=by
    rw [←Nat.mul_assoc,show 2*(x.2/2)=x.2 by omega]
  unfold shortcutStep evalAt
  simp only [Nat.even_iff]
  rw [scale]
  split <;> split <;> simp only [Nat.mul_assoc] <;> omega

private theorem lower_at (e : Edge) (m r t : ℕ) :
    At (m+1) (r+2*t) e ↔ At m t (lower r e) :=by
  simp only [At,lower,child_eval,Function.iterate_succ_apply]

theorem necessity {fuel m z : ℕ} {g : Edge} {es : List Edge}
    (checked : verify fuel g es=true) (bound : fuel ≤ m)
    (input : ∀ e∈es,At m z e) : At m z g :=by
  induction fuel generalizing m z g es with
  | zero =>
    rw [verify] at checked
    split at checked
    · rename_i hit;exact joined input (eq_of_beq hit)
    · contradiction
  | succ k ih =>
    rw [verify] at checked
    dsimp only at checked
    split at checked
    · rename_i hit;exact joined input (eq_of_beq hit)
    · obtain ⟨ev,od⟩:=Bool.and_eq_true_iff.mp checked
      obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
      have step (r t : ℕ) (zt : z=r+2*t)
          (good : verify k (lower r g) ((merge es).toList.map (lower r))=true) :
          At (m+1) z g :=by
        subst z
        apply (lower_at g m r t).mpr
        apply ih good (by omega)
        intro e he
        obtain ⟨u,hu,rfl⟩:=List.mem_map.mp he
        exact (lower_at u m r t).mp (compressed input u hu)
      by_cases even : z%2=0
      · exact step 0 (z/2) (by omega) ev
      · exact step 1 (z/2) (by omega) od

theorem delayed_input {fuel m z : ℕ} {g : Edge} {es : List Edge}
    (checked : verify fuel g es=true) (bound : fuel ≤ m) (miss : ¬At m z g) :
    ∃ e∈es,¬At m z e :=by
  by_contra! h
  exact miss (necessity checked bound h)

#print axioms necessity
#print axioms delayed_input
end CollatzConjecture.WalletGraphClockDemand
