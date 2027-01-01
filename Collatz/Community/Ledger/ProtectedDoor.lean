import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Reduction

/-!
# Smaller visitors before a descent

See n-419a214782 and n-b4580d5c02. Arithmetic tests alone force the
itinerary. The protected family has no meeting when both shortcut
clocks are at most k+4. At k=4 an actual candidate realizes max clock 9.

The last theorem records an equivalence. This leaves universal hitting open.
-/

namespace CollatzConjecture.SideDoor

open Function

/-- Number of odd letters. The first letter records the parity of the start. -/
def cnt : List Bool → ℕ
  | [] => 0
  | b :: w => cnt w + if b then 1 else 0

/-- The affine intercept in the numerator with denominator 2^length. -/
def offset : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 3^(cnt w) else 0) + 2*offset w

def itinerary : ℕ → ℕ → List Bool
  | 0, _ => []
  | e+1, x => (if Even x then false else true) :: itinerary e (shortcutStep x)

private theorem powThreeParity (m x : ℕ) : 3^m*x%2=x%2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',mul_assoc]; omega

private theorem shift (w : List Bool) (b : Bool) (x y : ℕ) :
    2^(b::w).length*y = 3^cnt (b::w)*x + offset (b::w) ↔
    2*(2^w.length*y) = 3^cnt w*(if b then 3*x+1 else x)+2*offset w := by
  cases b <;> simp only [cnt,offset,List.length_cons,pow_succ, Bool.false_eq_true,
    ↓reduceIte,add_zero,zero_add] <;> ring_nf

/-- The exact affine equality forces the parity word, without a separate residue test. -/
theorem decode_full {w : List Bool} {x y : ℕ}
    (h : 2^w.length*y = 3^cnt w*x+offset w) :
    itinerary w.length x=w ∧ shortcutStep^[w.length] x=y := by
  induction w generalizing x with
  | nil => exact ⟨rfl,by simpa [cnt,offset] using h.symm⟩
  | cons b w ih =>
    have p := (shift w b x y).mp h
    have hh : 2*shortcutStep x = (if b then 3*x+1 else x) ∧
        (if Even x then false else true) = b := by
      have parity := powThreeParity (cnt w) (if b then 3*x+1 else x)
      cases b <;> simp only [shortcutStep,Nat.even_iff,Bool.false_eq_true,↓reduceIte] at p parity ⊢ <;>
        split_ifs <;> first | exact ⟨by omega,rfl⟩ | omega
    rw [← hh.1,mul_left_comm _ 2,← mul_add] at p
    obtain ⟨it,val⟩ := ih (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) p)
    rw [List.length_cons,itinerary,hh.2,it,iterate_succ_apply,val]
    exact ⟨rfl,rfl⟩

theorem decode {w : List Bool} {x y : ℕ} (h : 2^w.length*y=3^cnt w*x+offset w) :
    shortcutStep^[w.length] x=y :=
  (decode_full h).2

theorem encode (e x : ℕ) :
    ∃ w : List Bool, w.length=e ∧ cnt w=shortcutOddCount e x ∧
      2^w.length*shortcutStep^[e] x = 3^cnt w*x + offset w := by
  induction e generalizing x with
  | zero => exact ⟨[],rfl,rfl,by simp [cnt,offset]⟩
  | succ e ih =>
    obtain ⟨w,len,c,h⟩ := ih (shortcutStep x)
    let b := if Even x then false else true
    refine ⟨b::w,by simp only [List.length_cons,len],?_,?_⟩
    · by_cases ev : Even x <;> simp [cnt,b,shortcutOddCount,c,ev]
    rw [iterate_succ_apply,shift,h]
    have step : (if b then 3*x+1 else x)=2*shortcutStep x := by
      by_cases ev : Even x <;> simp [b,shortcutStep,ev] <;> rw [Nat.even_iff] at ev <;> omega
    rw [step]
    ring

theorem visitor {w : List Bool} {n y : ℕ} (pos : offset w < 2^w.length*y)
    (lt : 2^w.length*y - offset w < 3^cnt w*n)
    (dv : 3^cnt w ∣ 2^w.length*y - offset w) :
    ∃ x, 0<x ∧ x<n ∧ shortcutStep^[w.length] x=y := by
  obtain ⟨x,hx⟩ := dv
  rw [hx] at lt
  refine ⟨x, ?_, Nat.lt_of_mul_lt_mul_left lt, decode (by omega)⟩
  by_contra! h
  rw [show x=0 by omega,mul_zero] at hx
  omega

#print axioms decode_full
#print axioms encode
#print axioms visitor
end CollatzConjecture.SideDoor

namespace CollatzConjecture.SideDoor

open Function

/-- The shortcut orbit has not yet passed below its starting value. -/
def Before (n j : ℕ) : Prop := ∀ b ≤ j, n ≤ shortcutStep^[b] n

/-- A predecessor word with the arithmetic tests, through a date before descent. -/
def Door (n j : ℕ) (w : List Bool) : Prop :=
  0 < cnt w ∧ offset w < 2^w.length*shortcutStep^[j] n ∧
  2^w.length*shortcutStep^[j] n - offset w < 3^cnt w*n ∧
  3^cnt w ∣ 2^w.length*shortcutStep^[j] n - offset w ∧ Before n j

private theorem goes (n t : ℕ) :
    ∃ i, shortcutStep^[i] n=shortcutStep (collatzStep^[t] n) := by
  induction t with
  | zero => exact ⟨1,rfl⟩
  | succ t ih =>
    obtain ⟨i,hi⟩ := ih
    rw [iterate_succ_apply']
    let x := collatzStep^[t] n
    by_cases e : Even x
    · have he : collatzStep x = shortcutStep x := by
        rw [collatzStep, shortcutStep, ite_eq_left e, ite_eq_left e]
      refine ⟨i+1,?_⟩
      rw [iterate_succ_apply',hi,he]
    have he : shortcutStep (collatzStep x) = shortcutStep x := by
      have h : Even (3*x+1) := by rw [Nat.even_iff] at e ⊢; omega
      rw [collatzStep, ite_eq_right e, shortcutStep, ite_eq_left h,
        shortcutStep, ite_eq_right e]
    exact ⟨i,hi.trans he.symm⟩

theorem shortcut_meeting {n : ℕ} :
    MeetsSmaller n ↔
      ∃ z j e : ℕ, 0<z ∧ z<n ∧ shortcutStep^[e] z=shortcutStep^[j] n := by
  constructor
  · rintro ⟨z,i,k,zp,zl,h⟩
    obtain ⟨j,p⟩ := goes n i
    obtain ⟨e,q⟩ := goes z k
    rw [h] at p
    exact ⟨z,j,e,zp,zl,q.trans p.symm⟩
  rintro ⟨z,j,e,zp,zl,h⟩
  obtain ⟨i,p⟩ := exists_collatzIterate_eq_shortcutIterate j n
  obtain ⟨k,q⟩ := exists_collatzIterate_eq_shortcutIterate e z
  exact ⟨z,i,k,zp,zl,by rw [p,q,h]⟩

private theorem pos_walk {n : ℕ} (p : 0<n) (j : ℕ) : 0<shortcutStep^[j] n := by
  induction j with
  | zero => exact p
  | succ j ih =>
    rw [iterate_succ_apply',shortcutStep]
    simp only [Nat.even_iff]
    split <;> omega

private theorem rise {z e : ℕ} (h : z < shortcutStep^[e] z) :
    0 < shortcutOddCount e z ∧ ¬3 ∣ shortcutStep^[e] z := by
  induction e generalizing z with
  | zero => exact False.elim ((Nat.lt_irrefl _) h)
  | succ e ih =>
    by_cases ev : Even z
    · have le : shortcutStep z ≤ z := by rw [shortcutStep,ite_eq_left ev]; omega
      rw [iterate_succ_apply] at h ⊢
      rw [shortcutOddCount,ite_eq_left ev,add_zero]
      exact ih (le.trans_lt h)
    refine ⟨?_,three_not_dvd_shortcutIterate_of_odd_input (Nat.zero_lt_succ e) ev⟩
    rw [shortcutOddCount,ite_eq_right ev]
    omega

theorem before_word {n j z e : ℕ} (hz : 0<z) (lt : z<n) (b : Before n j)
    (hit : shortcutStep^[e] z=shortcutStep^[j] n) :
    ∃ w : List Bool, w.length=e ∧ itinerary e z=w ∧ Door n j w := by
  obtain ⟨w,len,hc,eq⟩ := encode e z
  have hi := (rise (show z < shortcutStep^[e] z by rw [hit]; exact lt.trans_le (b j le_rfl))).1
  have word : itinerary e z=w := by
    have a : 2^w.length*shortcutStep^[e] z=3^cnt w*z+offset w := eq
    exact len ▸ (decode_full a).1
  rw [hit] at eq
  have prod := Nat.mul_lt_mul_of_pos_left lt (Nat.pow_pos (by decide : 0<3) (n:=cnt w))
  have pp : 0<3^cnt w*z := by positivity
  exact ⟨w,len,word,by omega,by omega,by omega,⟨z,by omega⟩,b⟩

theorem Door.hit {n j : ℕ} {w : List Bool} (door : Door n j w) :
    ∃ z, 0<z ∧ z<n ∧ shortcutStep^[w.length] z=shortcutStep^[j] n :=
  visitor door.2.1 door.2.2.1 door.2.2.2.1

theorem Door.unit {n j : ℕ} {w : List Bool} (door : Door n j w) :
    ¬3 ∣ shortcutStep^[j] n := by
  obtain ⟨z,_,lt,h⟩ := door.hit
  have grow := lt.trans_le (door.2.2.2.2 j le_rfl)
  rw [← h] at grow ⊢
  exact (rise grow).2

/-- At a first contact the two finite paths are disjoint except at the endpoint. -/
def Fresh (n z j e : ℕ) : Prop :=
  ∀ b ≤ j, ∀ c ≤ e, shortcutStep^[c] z=shortcutStep^[b] n → b=j ∧ c=e

theorem first_contact {n : ℕ} (h : MeetsSmaller n) :
    (∃ j, 0<shortcutStep^[j] n ∧ shortcutStep^[j] n<n) ∨
    (∃ j w z, Door n j w ∧ 0<z ∧ z<n ∧ itinerary w.length z=w ∧
      shortcutStep^[w.length] z=shortcutStep^[j] n ∧ Fresh n z j w.length) := by
  classical
  by_cases d : ∃ j, 0<shortcutStep^[j] n ∧ shortcutStep^[j] n<n
  · exact Or.inl d
  obtain ⟨z,j,e,zp,lt,hit⟩ := shortcut_meeting.mp h
  have before (b : ℕ) : n ≤ shortcutStep^[b] n :=
    le_of_not_gt fun l => d ⟨b,pos_walk (zp.trans lt) b,l⟩
  have vs : ∃ a : ℕ, ∃ c : ℕ, shortcutStep^[c] z=shortcutStep^[a] n := ⟨j,e,hit⟩
  let a := Nat.find vs
  have es : ∃ c : ℕ, shortcutStep^[c] z=shortcutStep^[a] n := Nat.find_spec vs
  let s := Nat.find es
  have hs : shortcutStep^[s] z=shortcutStep^[a] n := Nat.find_spec es
  have fresh : Fresh n z a s := by
    intro b hb c hc hc'
    have ha : a ≤ b := Nat.find_min' vs ⟨c,hc'⟩
    have v : b=a := le_antisymm hb ha
    subst b
    exact ⟨rfl,le_antisymm hc (Nat.find_min' es hc')⟩
  obtain ⟨w,len,it,door⟩ := before_word zp lt (fun b _ => before b) hs
  refine Or.inr ⟨a,w,z,door,zp,lt,?_,?_,?_⟩
  · rw [len,it]
  · rw [len,hs]
  · rwa [len]

theorem door_or_descent (n : ℕ) :
    MeetsSmaller n ↔ (∃ j, 0<shortcutStep^[j] n ∧ shortcutStep^[j] n<n) ∨
      (∃ j w, Door n j w) := by
  constructor
  · intro h
    rcases first_contact h with d | ⟨j,w,_,door,_⟩
    · exact Or.inl d
    exact Or.inr ⟨j,w,door⟩
  intro h
  apply shortcut_meeting.mpr
  rcases h with ⟨j,p,l⟩ | ⟨j,w,door⟩
  · exact ⟨_,j,0,p,l,rfl⟩
  obtain ⟨z,p,l,hit⟩ := door.hit
  exact ⟨z,j,w.length,p,l,hit⟩

#print axioms door_or_descent
#print axioms first_contact
#print axioms Door.unit
end CollatzConjecture.SideDoor

namespace CollatzConjecture.SideDoor
open Function

private theorem sizeRatio {a : ℕ} (ha : 3 ≤ a) : 27 * 2^a ≤ 8 * 3^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a _ ih => rw [pow_succ, pow_succ]; omega

private theorem sizeStep (x : ℕ) :
    x ≤ 2 * shortcutStep x ∧ 2 * shortcutStep x ≤ 3*x+1 ∧
    (shortcutStep x % 3 = 1 → 2 * shortcutStep x = x) := by
  unfold shortcutStep
  split_ifs with h <;> rw [Nat.even_iff] at h <;> omega

/-- The three possible late targets in the short residual window remain
at least the original start, with an absolute common lower bound. -/
theorem late_size {n k t f : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (eq : n+1=2^(k+1)*t) (ht : (3^k*t)%4=1) (hf : k+1<f) (hmax : f≤k+4) :
    n ≤ shortcutStep^[f] n ∧ 3^(k+2)*t ≤ 2*(4*shortcutStep^[f] n+1) := by
  have nz := hn.ne'
  have rise : shortcutStep^[k+1] n + 1 = 3^(k+1)*t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2) (n:=k+1))
    rw [shortcutIterate_add_one_of_allOdd (allOddShortcutPrefix_of_dvd_add_one ⟨t,eq⟩),eq]
    ring
  have size : 27 * (n+1) ≤ 8 * (shortcutStep^[k+1] n + 1) := by
    rw [eq, rise, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right t (sizeRatio (by omega))
  rw [pow_succ',mul_assoc] at rise
  have half : 2 * shortcutStep^[k+2] n = shortcutStep^[k+1] n := by
    rw [iterate_succ_apply', shortcutStep, ite_eq_left (by rw [Nat.even_iff]; omega)]
    omega
  have bump : 2 * shortcutStep^[k+3] n = 3 * shortcutStep^[k+2] n + 1 := by
    rw [iterate_succ_apply', shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have last : shortcutStep^[k+3] n ≤ 2 * shortcutStep^[k+4] n := by
    rw [iterate_succ_apply' shortcutStep (k+3)]
    exact (sizeStep _).1
  rw [pow_succ' 3 (k+1),mul_assoc 3,pow_succ' 3 k,mul_assoc 3]
  rcases (show f=k+2 ∨ f=k+3 ∨ f=k+4 by omega) with rfl|rfl|rfl <;> omega

/-- A smaller visitor of short clock cannot reach the full odd-run scale. -/
theorem growth {n k t i z : ℕ} (eq : n+1=2^(k+1)*t)
    (hi : i≤k+2) (hz : z<n) : 2*(shortcutStep^[i] z+1)<3^(k+2)*t := by
  have bound (j a : ℕ) (ha : j ≤ a) :
      2^a * (shortcutStep^[j] z + 1) ≤ 3^a * (z+1) := by
    induction j generalizing a with
    | zero =>
      exact Nat.mul_le_mul_right (z+1) (Nat.pow_le_pow_left (by decide) _)
    | succ j ih =>
      cases a with
      | zero => omega
      | succ a =>
        have up : 2*(shortcutStep (shortcutStep^[j] z)+1) ≤ 3*(shortcutStep^[j] z+1) := by
          have := (sizeStep (shortcutStep^[j] z)).2.1
          omega
        rw [iterate_succ_apply',pow_succ 2,pow_succ' 3,mul_assoc,mul_assoc 3]
        exact (Nat.mul_le_mul_left _ up).trans
          (by rw [mul_left_comm _ 3];exact Nat.mul_le_mul_left 3 (ih a (by omega)))
  have strict : 2^(k+2) * (shortcutStep^[i] z+1) < 3^(k+2)*(n+1) :=
    (bound i (k+2) hi).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega)
      (Nat.pow_pos (by decide : 0<3)))
  rw [eq,pow_succ 2 (k+1),mul_assoc _ 2,mul_left_comm (3^(k+2))] at strict
  exact Nat.lt_of_mul_lt_mul_left strict

#print axioms late_size
#print axioms growth
end CollatzConjecture.SideDoor

namespace CollatzConjecture.SideDoor
open Function
variable {k n t i f z : ℕ}

private theorem stepCases (x : ℕ) :
    (Even x ∧ 2*shortcutStep x=x) ∨
    (¬Even x ∧ 2*shortcutStep x=3*x+1 ∧ shortcutStep x%3=2) := by
  by_cases h : Even x
  · left
    refine ⟨h,?_⟩
    rw [shortcutStep,ite_eq_left h]; rw [Nat.even_iff] at h; omega
  right
  refine ⟨h,?_⟩
  rw [shortcutStep,ite_eq_right h]
  rw [Nat.even_iff] at h
  omega

theorem terminal_unit {y : ℕ} (sm : z<y)
    (hit : shortcutStep^[i] z=y) : ¬3 ∣ y := by
  induction i generalizing y with
  | zero => change z=y at hit; omega
  | succ i ih =>
    rw [iterate_succ_apply'] at hit
    intro h
    rcases stepCases (shortcutStep^[i] z) with q|q
    · exact ih (y:=2*y) (by omega) (by omega) (by omega)
    omega

/-- Any genuinely new contact comes via two halvings if even x rules
out an alternate odd predecessor at this date. -/
theorem fork {x y : ℕ} (e : shortcutStep x=y)
    (ok : Even x → y%3≠2) (small : z<y)
    (hit : shortcutStep^[i+1] z=y)
    (new' : shortcutStep^[i] z≠x) :
    ∃ l, i=l+1 ∧ shortcutStep^[l] z=4*y ∧
      shortcutOddCount (i+1) z=shortcutOddCount l z := by
  rw [iterate_succ_apply'] at hit
  have eq : shortcutStep^[i] z=2*y ∧ y%3=2 := by
    rcases stepCases x with q|q <;>
      rcases stepCases (shortcutStep^[i] z) with p|p
    · omega
    · have := ok q.1; omega
    · omega
    omega
  cases i with
  | zero => change z=_ ∧ _ at eq; omega
  | succ l =>
    rw [iterate_succ_apply'] at eq
    have last : shortcutStep^[l] z=4*y := by
      rcases stepCases (shortcutStep^[l] z) with p|p <;> omega
    refine ⟨l,rfl,last,?_⟩
    have s : shortcutSlope (l+1+1) z=shortcutSlope l z := by
      rw [show l+1+1=l+2 from rfl,shortcutSlope_add, last]
      have ha : shortcutStep (4*y)=2*y := by
        rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega)]; omega
      simp [shortcutSlope,ha,Nat.even_iff]
    rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow] at s
    exact Nat.pow_right_injective (by decide : 2≤3) s

private theorem uniqueEven (eq : n+1=2^(k+1)*t) (ht : (3^k*t)%4=1)
    (hf : f≤k+3) (he : Even (shortcutStep^[f] n)) :
    shortcutStep^[f+1] n%3≠2 := by
  have pref := allOddShortcutPrefix_of_dvd_add_one (F:=k+1) (n:=n) ⟨t,eq⟩
  have first : k+1≤f := le_of_not_gt (fun h => pref _ h he)
  have rise : shortcutStep^[k+1] n + 1 = 3^(k+1)*t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2) (n:=k+1))
    rw [shortcutIterate_add_one_of_allOdd pref,eq]
    ring
  rw [pow_succ',mul_assoc] at rise
  have half : 2 * shortcutStep^[k+2] n = shortcutStep^[k+1] n := by
    rw [iterate_succ_apply', shortcutStep, ite_eq_left (by rw [Nat.even_iff]; omega)]
    omega
  have bump : 2 * shortcutStep^[k+3] n = 3 * shortcutStep^[k+2] n + 1 := by
    rw [iterate_succ_apply', shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  rw [iterate_succ_apply',shortcutStep,ite_eq_left he]
  rw [Nat.even_iff] at he
  rcases (show f=k+1 ∨ f=k+2 ∨ f=k+3 by omega) with rfl|rfl|rfl <;> omega

/-- Independent target and visitor clocks. The residual bound is on
their maximum, so it also applies to total depth. -/
theorem protected_window (hk : 2 ≤ k) (hn : 0 < n)
    (eq : n+1=2^(k+1)*t) (ht : (3^k*t)%4=1) (dv : 3^(k+1) ∣ n)
    (hz : z<n) (h : shortcutStep^[i] z = shortcutStep^[f] n) :
    k+5≤ max f i := by
  have dv3 : 3∣n := (dvd_pow_self 3 (by omega : k+1≠0)).trans dv
  have dy : 2^(k+1) ∣ n+1 := ⟨t,eq⟩
  have bound := shortcutClockProtected_of_dvd hn dy dv
  by_contra! small
  induction f generalizing i with
  | zero => exact terminal_unit hz h dv3
  | succ f ih =>
    have bigger : n ≤ shortcutStep^[f+1] n := by
      rcases le_or_gt (f+1) (k+1) with p|p
      · exact le_shortcutIterate_of_allOdd
          (allOddShortcutPrefix_of_dvd_add_one ((pow_dvd_pow 2 p).trans dy))
      exact (late_size hk hn eq ht p (by omega)).1
    cases i with
    | zero => change z=_ at h; omega
    | succ i =>
      have ne : shortcutStep^[i] z ≠ shortcutStep^[f] n :=
        fun m => ih m (by omega)
      obtain ⟨l,rfl,prev,count⟩ := fork (iterate_succ_apply' shortcutStep f n).symm
        (uniqueEven eq ht (by omega)) (hz.trans_le bigger) h ne
      rcases le_or_gt (f+1) (k+1) with p|p
      · have := bound _ p _ _ hz h
        have := shortcutOddCount_le l z
        omega
      have lo := (late_size hk hn eq ht p (by omega)).2
      have top := growth eq (show l≤k+2 by omega) hz
      rw [prev] at top
      exact (not_lt_of_ge lo) top

#print axioms protected_window
end CollatzConjecture.SideDoor

namespace CollatzConjecture.SideDoor
open Function

/-- The largest intercept at fixed length and odd count has all evens first. -/
theorem offset_bound (w : List Bool) :
    cnt w ≤ w.length ∧
    2^cnt w*(offset w+2^w.length) ≤ 3^cnt w * 2^w.length ∧
    (0<cnt w → 0<offset w) := by
  induction w with
  | nil => simp [cnt,offset]
  | cons b w ih =>
    obtain ⟨len,prev,pp⟩ := ih
    have sm := Nat.mul_le_mul_right (3^cnt w)
      (Nat.pow_le_pow_right (by decide : 0<2) len)
    have pos : 0 < 3^cnt w := by positivity
    cases b <;> simp only [cnt,offset,Bool.false_eq_true,↓reduceIte,List.length_cons,
      add_zero,zero_add,pow_succ] <;> refine ⟨by omega,?_,by intros;omega⟩ <;>
      linarith only [sm,prev]

/-- Entering an arbitrary rational band together with one affordable
predecessor residue suffices. No itinerary hypothesis is needed. -/
theorem band {n j a b : ℕ} {w : List Bool}
    (hn : 0<n) (hb : 0<b) (od : 0<cnt w)
    (size : 3^cnt w < 2^cnt w*(n+1))
    (pay : a*2^w.length ≤ b*3^cnt w)
    (hi : b*shortcutStep^[j] n ≤ a*n)
    (res : 2^w.length*shortcutStep^[j] n ≡ offset w [MOD 3^cnt w]) :
    (∃ f≤j, 0<shortcutStep^[f] n ∧ shortcutStep^[f] n<n) ∨ Door n j w := by
  by_cases prior : Before n j
  · have low := prior j le_rfl
    obtain ⟨_,bd,p⟩ := offset_bound w
    have ps := p od
    have big : 2^w.length*shortcutStep^[j] n ≤ 3^cnt w*n := by
      apply Nat.le_of_mul_le_mul_left _ hb
      have h := Nat.mul_le_mul_left (2^w.length) hi
      have s := Nat.mul_le_mul_right n pay
      linarith only [h,s]
    have positive : offset w < 2^w.length*shortcutStep^[j] n := by
      have h := Nat.mul_lt_mul_of_pos_right size (by positivity : 0<2^w.length)
      have f := Nat.mul_le_mul_left (2^cnt w*2^w.length) low
      apply Nat.lt_of_mul_lt_mul_left (a:=2^cnt w)
      linarith only [h,bd,f]
    exact Or.inr ⟨od,positive,by omega,
      (Nat.modEq_iff_dvd' positive.le).mp res.symm,prior⟩
  unfold Before at prior
  push Not at prior
  obtain ⟨f,hf,l⟩ := prior
  exact Or.inl ⟨f,hf,by
    clear l hf
    induction f with
    | zero => exact hn
    | succ f ih =>
      have p := ih
      rw [iterate_succ_apply',shortcutStep]
      split_ifs with e <;> rw [Nat.even_iff] at e <;> omega,l⟩

private theorem shiftRem (k : ℕ) : (3^k*3^(k+1))%4=3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3^(k+1)*3^(k+1+1) = 9*(3^k*3^(k+1)) by ring]
    omega

/-- The joint obstruction occurs in actual candidate families. -/
theorem protected_class (k : ℕ) (hk : 11≤k) :
    ∃ a, 0<a ∧ a<4*6^(k+1) ∧ ∀ v : ℕ,
      let n := a+4*6^(k+1)*v
      1<n ∧ MixedShortcutCandidate n ∧
      ∀ f i z : ℕ, z<n → shortcutStep^[i] z=shortcutStep^[f] n → k+5 ≤ max f i := by
  obtain ⟨r,rp,rl,⟨t,et⟩,dv⟩ := exists_dyadic_ternary_class (k+1) (k+1) (by omega)
  have eq : 2^(k+1)*3^(k+1)=6^(k+1) := by rw [←mul_pow];rfl
  rw [eq] at rl
  let b := (3^k*t+3)%4
  let a := r+6^(k+1)*b
  have ba : 0<a := by unfold a;omega
  have ab : a<4*6^(k+1) := by
    have aux := Nat.mul_le_mul_left (6^(k+1)) (show b≤3 by unfold b;omega)
    unfold a
    omega
  refine ⟨a,ba,ab,fun v => ?_⟩
  let s := b+4*v
  let n := a+4*6^(k+1)*v
  have hn : 0<n := by unfold n;omega
  have rep : n=r+2^(k+1)*3^(k+1)*s := by unfold n a s;rw [eq];ring
  have dv3 : 3^(k+1)∣n := by rw [rep];exact dvd_add dv ⟨2^(k+1)*s,by ring⟩
  have dy : n+1=2^(k+1)*(t+3^(k+1)*s) := by
    rw [rep,add_right_comm,et];ring
  have rem : (3^k*(t+3^(k+1)*s))%4=1 := by
    rw [mul_add,←mul_assoc]
    have aux : 3^k*3^(k+1) ≡ 3 [MOD 4] := shiftRem k
    have r' := (aux.mul_right s).add_left (3^k*t)
    unfold Nat.ModEq at r'
    exact r'.trans (show (3^k*t+3*s)%4=1 by unfold s b;omega)
  have m₃ : 2187 ∣ n := (pow_dvd_pow 3 (show 7≤k+1 by omega)).trans dv3
  have m₂ : 4096 ∣ n+1 := (pow_dvd_pow 2 (show 12≤k+1 by omega)).trans ⟨_,dy⟩
  have := Nat.le_of_dvd hn m₃
  exact ⟨show 1<n by omega,mixedShortcutCandidate_of_dvd m₂ m₃,
    fun _ _ _ hz h => protected_window (by omega) hn dy rem dv3 hz h⟩

theorem sharp :
    MixedShortcutCandidate 8991 ∧ 8991+1=2^5*281 ∧ (3^4*281)%4=1 ∧ 3^5∣8991 ∧
    0<8535 ∧ 8535<8991 ∧ shortcutStep 8535=shortcutStep^[9] 8991 := by
  unfold MixedShortcutCandidate MixedResidueCandidate HasShortShortcutDescent
  decide +kernel

#print axioms protected_class
#print axioms sharp

/-- Equivalence only. No hitting assumption is discharged here. -/
theorem doors_iff :
    (∀ n, 1<n → MixedShortcutCandidate n →
      (∃ j, 0<shortcutStep^[j] n ∧ shortcutStep^[j] n<n) ∨ (∃ j w, Door n j w)) ↔
      NoNontrivialCycle ∧ NoDivergentOrbit := by
  constructor
  · intro all
    exact open_steps_of_collatz (collatz_of_mixedShortcutCandidates
      (fun n h p => (door_or_descent n).mpr (all n h p)))
  rintro ⟨cyc,div⟩ n h _
  exact (door_or_descent n).mp
    (mixed_descent_of_collatz (collatz_of_open_steps cyc div) n h)

#print axioms doors_iff

#print axioms band
end CollatzConjecture.SideDoor
