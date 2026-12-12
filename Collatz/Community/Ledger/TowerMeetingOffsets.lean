import Collatz.Community.Ledger.TowerClockAntiphase

namespace CollatzConjecture.TowerMeetingOffsets
open Function

/-- The first visit to 1 under the shortcut map. -/
def First (x h : ℕ) : Prop :=
  shortcutStep^[h] x = 1 ∧ ∀ i < h, shortcutStep^[i] x ≠ 1

theorem unique {x a b : ℕ} (left : First x a) (right : First x b) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (right.2 a h left.1)
  · exact h
  · exact False.elim (left.2 b h right.1)

private theorem split_time (x i t : ℕ) :
    shortcutStep^[i+t] x = shortcutStep^[t] (shortcutStep^[i] x) := by
  rw [Nat.add_comm,iterate_add_apply]

theorem remaining {x h : ℕ} (arr : First x h) {i : ℕ} (le : i≤h) :
    First (shortcutStep^[i] x) (h-i) := by
  refine ⟨?_,fun k hk eq => arr.2 (i+k) (by omega) ((split_time x i k).trans eq)⟩
  rw [←split_time, Nat.add_sub_of_le le]
  exact arr.1

theorem cycle (t : ℕ) : shortcutStep^[t] 1 = if t%2=0 then 1 else 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply',ih]
    by_cases e : t%2=0
    · simp only [ite_eq_left e,ite_eq_right (show ¬((t+1)%2=0) by omega)];decide
    · simp only [ite_eq_right e,ite_eq_left (show (t+1)%2=0 by omega)];decide

private theorem before {x h i : ℕ} (arr : First x h) (outside : 2<shortcutStep^[i] x) : i<h := by
  by_contra! le
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le le
  rw [split_time,arr.1,cycle] at outside
  split at outside <;> omega

/-- Every meeting outside the terminal cycle has the same signed offset. -/
theorem offset_forced {x y a b i j : ℕ} (hx : First x a) (hy : First y b)
    (hit : shortcutStep^[i] x=shortcutStep^[j] y) (above : 2<shortcutStep^[i] x) :
    j+a=i+b := by
  have ax:=before hx above
  have ay:=before hy (hit ▸ above)
  have left:=remaining hx ax.le
  rw [hit] at left
  have eq:=unique left (remaining hy ay.le)
  omega

private theorem step1 {x : ℕ} (eq : shortcutStep x=1) : x=2 := by
  simp only [shortcutStep,Nat.even_iff] at eq
  split at eq <;> omega
private theorem step2 {x : ℕ} (eq : shortcutStep x=2) : x=1 ∨ x=4 := by
  simp only [shortcutStep,Nat.even_iff] at eq
  split at eq <;> omega
private theorem step4 {x : ℕ} (eq : shortcutStep x=4) : x=8 := by
  simp only [shortcutStep,Nat.even_iff] at eq
  split at eq <;> omega

/-- There is always an above-cycle meeting at 8 when the first arrivals take
at least three steps. This realizes the necessary offset exactly. -/
theorem at_eight {x h : ℕ} (arr : First x h) (deep : 3≤h) :
    shortcutStep^[h-3] x=8 := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le deep
  have form : 3+t=t+1+1+1 := by omega
  have last:=arr.1
  rw [form,iterate_succ_apply'] at last
  have two:=step1 last
  rw [iterate_succ_apply'] at two
  have four:=(step2 two).resolve_left (arr.2 _ (by omega))
  rw [iterate_succ_apply'] at four
  simpa using step4 four

/-- Complete spectrum of signed offsets j-i for meetings at values >2. -/
theorem spectrum {x y a b : ℕ} (hx : First x a) (hy : First y b) (ax : 3≤a)
    (by' : 3≤b) (d : ℤ) :
    (∃ i j : ℕ, (j:ℤ)-i=d ∧ shortcutStep^[i] x=shortcutStep^[j] y ∧ 2<shortcutStep^[i] x) ↔
    d=(b:ℤ)-a := by
  constructor
  · rintro ⟨i,j,off,hit,out⟩
    have h:=offset_forced hx hy hit out
    omega
  · intro eq
    exact ⟨a-3,b-3,by omega,(at_eight hx ax).trans (at_eight hy by').symm,by rw [at_eight hx ax];decide⟩

/-- At unrestricted meeting values the entire parity class, and no other
offset, occurs. -/
theorem parity_spectrum {x y a b : ℕ} (hx : First x a) (hy : First y b) (d : ℤ) :
    (∃ i j : ℕ, (j:ℤ)-i=d ∧ shortcutStep^[i] x=shortcutStep^[j] y) ↔
    (d-((b:ℤ)-a))%2=0 := by
  constructor
  · rintro ⟨i,j,off,eq⟩
    let t:=a+b
    have eq':=congrArg (shortcutStep^[t]) eq
    have right (u h k : ℕ) (start : First u h) (room : h≤k+t) :
        shortcutStep^[t] (shortcutStep^[k] u) = if (k+t-h)%2=0 then 1 else 2 := by
      calc
        _ = shortcutStep^[k+t] u := (split_time u k t).symm
        _ = shortcutStep^[h+(k+t-h)] u := congrArg (fun n : ℕ => shortcutStep^[n] u) (by omega)
        _ = _ := by rw [split_time,start.1,cycle]
    rw [right x a i hx (by dsimp [t];omega),right y b j hy (by dsimp [t];omega)] at eq'
    split at eq' <;> split at eq' <;> omega
  · intro par
    let t:=a+b+d.natAbs
    have big : (0:ℤ)≤(t:ℤ)+d-b := by dsimp [t];omega
    let j:=((t:ℤ)+d).toNat
    have form : (j:ℤ)=(t:ℤ)+d := by dsimp [j];omega
    have ht : a≤t := by dsimp [t];omega
    have hj : b≤j := by omega
    refine ⟨t,j,by omega,?_⟩
    conv_lhs => rw [show t=a+(t-a) by omega,split_time,hx.1,cycle]
    conv_rhs => rw [show j=b+(j-b) by omega,split_time,hy.1,cycle]
    have ep : (t-a)%2=(j-b)%2 := by omega
    rw [ep]

def checks : ℕ → ℕ → Bool
  | 0,x => x==1
  | h+1,x => x != 1 && checks h (shortcutStep x)

theorem checked {x h : ℕ} (ok : checks h x=true) : First x h := by
  induction h generalizing x with
  | zero => exact ⟨by simpa [checks] using ok,by omega⟩
  | succ h ih =>
    simp only [checks,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨one,early⟩:=ih ok.2
    refine ⟨by rw [iterate_succ_apply];exact one,?_⟩
    intro i hi
    cases i with
    | zero => exact ok.1
    | succ i => rw [iterate_succ_apply];exact early i (by omega)

#print axioms spectrum
#print axioms parity_spectrum
#print axioms checked
end CollatzConjecture.TowerMeetingOffsets
