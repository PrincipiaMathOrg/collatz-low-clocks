import Collatz.Community.Ledger.SparseCofinalClockBarrier

/-! Actual undirected shortcut paths, padded with idle steps. On each residue
class of period 6^L, every L-letter instruction has a fixed domain and an
affine output with positive integral slope. Consequently the existence of a
64-fold descent stabilizes on each class, and the physical cofinal
first-contact theorem supplies a class on which it fails. -/
namespace CollatzConjecture.SparseGateOrdinaryObstruction
open Function

inductive Move | idle | forward | double | inverseOdd
deriving DecidableEq

def advance : Move → ℕ → Option ℕ
  | .idle, x => some x
  | .forward, x => some (shortcutStep x)
  | .double, x => some (2*x)
  | .inverseOdd, x => if x%3=2 then some ((2*x-1)/3) else none

def run : List Move → ℕ → Option ℕ
  | [], x => some x
  | m::w, x => (advance m x).bind (run w)

/-- Idle is included so that a word of length L describes any path of
length at most L. -/
def edge (x y : ℕ) := x=y ∨ shortcutStep x=y ∨ shortcutStep y=x

theorem move_iff (x y : ℕ) : (∃ m, advance m x = some y) ↔ edge x y := by
  constructor
  · rintro ⟨m,h⟩
    cases m with
    | idle => exact Or.inl (Option.some.inj h)
    | forward => exact Or.inr (Or.inl (Option.some.inj h))
    | double =>
      have e : 2*x=y := Option.some.inj h
      right; right
      rw [←e,shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]
      omega
    | inverseOdd =>
      change (if x%3=2 then some ((2*x-1)/3) else none) = some y at h
      split at h
      · have e : (2*x-1)/3=y := Option.some.inj h
        right; right
        rw [←e,shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
        omega
      · contradiction
  · rintro (same|fwd|back)
    · exact ⟨.idle,congrArg some same⟩
    · exact ⟨.forward,congrArg some fwd⟩
    · unfold shortcutStep at back
      split at back
      · rename_i ev
        rw [Nat.even_iff] at ev
        refine ⟨.double,?_⟩
        change some (2*x)=some y
        congr 1; omega
      · rename_i odd
        rw [Nat.even_iff] at odd
        refine ⟨.inverseOdd,?_⟩
        simp only [advance,show x%3=2 by omega, if_true,Option.some.injEq]
        omega

theorem run_meet {w : List Move} {x y : ℕ} (h : run w x=some y) :
    ∃ i j : ℕ, i ≤ w.length ∧ j ≤ w.length ∧ shortcutStep^[i] x=shortcutStep^[j] y := by
  induction w generalizing x with
  | nil => exact ⟨0,0,le_rfl,le_rfl,Option.some.inj h⟩
  | cons a w ih =>
    cases step : advance a x with
    | none => simp [run,step] at h
    | some z =>
      have tail : run w z=some y := by simpa only [run,step,Option.bind] using h
      obtain ⟨i,j,hi,hj,e⟩ := ih tail
      rcases (move_iff x z).mp ⟨a,step⟩ with eq|fwd|back
      · exact ⟨i,j,by simp;omega,by simp;omega,eq ▸ e⟩
      · exact ⟨i+1,j,by simp;omega,by simp;omega,by rw [iterate_succ_apply,fwd,e]⟩
      · by_cases pos : i=0
        · subst i
          change z=shortcutStep^[j] y at e
          refine ⟨0,j+1,by simp,by simp;omega,?_⟩
          change x=shortcutStep^[j+1] y
          rw [iterate_succ_apply',←e,back]
        · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
          rw [iterate_succ_apply,back] at e
          exact ⟨k,j,by simp;omega,by simp;omega,e⟩

/-- Translation of a single instruction on a sixfold stride. -/
theorem advance_lift (m : Move) (x : ℕ) :
    ∃ a : ℕ, 0<a ∧ ∀ t, advance m (x+6*t) = (advance m x).map (fun y => y+a*t) := by
  cases m with
  | idle => exact ⟨6,by decide,fun _ => rfl⟩
  | double =>
    refine ⟨12,by decide,?_⟩
    intro t; simp [advance]; ring
  | forward =>
    by_cases ev : Even x
    · refine ⟨3,by decide,?_⟩
      intro t
      have ev' : Even (x+6*t) := by rw [Nat.even_iff] at ev ⊢; omega
      simp only [advance,shortcutStep,ev,ev',ite_true,Option.map_some,Option.some.injEq]
      omega
    · refine ⟨9,by decide,?_⟩
      intro t
      have ev' : ¬Even (x+6*t) := by rw [Nat.even_iff] at ev ⊢; omega
      simp only [advance,shortcutStep,ev,ev',ite_false,Option.map_some,Option.some.injEq]
      omega
  | inverseOdd =>
    refine ⟨4,by decide,?_⟩
    intro t
    by_cases ph : x%3=2
    · simp only [advance,ph,show (x+6*t)%3=2 by omega,ite_true,Option.map_some,Option.some.injEq]
      omega
    · simp [advance,ph,show (x+6*t)%3≠2 by omega]

/-- One positive-slope affine chart for the entire word on each residue. -/
theorem run_lift (w : List Move) (x d : ℕ) (dp : 0<d) :
    ∃ a : ℕ, 0<a ∧ ∀ t,
      run w (x+6^w.length*d*t) = (run w x).map (fun y=>y+a*t) := by
  induction w generalizing x d with
  | nil => exact ⟨d,dp,fun _ => by simp [run]⟩
  | cons m w ih =>
    obtain ⟨b,bp,lift⟩ := advance_lift m x
    have step (t : ℕ) :
        advance m (x+6^(m::w).length*d*t) =
          (advance m x).map (fun y=>y+6^w.length*(b*d)*t) := by
      have e := lift (6^w.length*d*t)
      rw [show 6^(m::w).length*d*t=6*(6^w.length*d*t) by simp [pow_succ];ring]
      rw [e,show 6^w.length*(b*d)*t = b*(6^w.length*d*t) by ring]
    cases one : advance m x with
    | none => exact ⟨1,by decide,fun t=>by simp only [run,step,one,Option.map_none,Option.bind]⟩
    | some z =>
      obtain ⟨a,ap,next⟩ := ih z (b*d) (Nat.mul_pos bp dp)
      exact ⟨a,ap,fun t=>by simpa only [run,step,one,Option.map_some,Option.bind] using next t⟩

def descends (w : List Move) (n : ℕ) : Prop :=
  ∃ y, run w n = some y ∧ 64*y ≤ n

def shortDescent (L n : ℕ) : Prop := ∃ w, w.length=L ∧ descends w n

theorem cofinal_rejection (L N : ℕ) :
    ∃ B>N, TriplingMersenneSupport.S B ∧ ¬shortDescent L (9*B-1) := by
  obtain ⟨B,gt,live,avoid,_⟩ := SparseCofinalClockBarrier.cofinal_first_contact L N
  refine ⟨B,gt,live,?_⟩
  rintro ⟨w,len,y,runw,cheap⟩
  obtain ⟨i,j,hi,hj,eq⟩ := run_meet runw
  exact avoid y i j (len ▸ hi) (len ▸ hj) (by omega) eq

/-- Eventually always true or eventually always false. -/
def Settles (P : ℕ→Prop) : Prop :=
  (∃ K, ∀ k ≥ K, P k) ∨ (∃ K, ∀ k ≥ K, ¬P k)

private theorem affine_settles (r d b a : ℕ) :
    Settles (fun k=>64*(b+a*k) ≤ r+d*k) := by
  by_cases lower : 64*a<d
  · left
    refine ⟨64*b,?_⟩
    intro k hk
    have := Nat.mul_le_mul_right k (show 64*a+1 ≤ d by omega)
    nlinarith only [this,hk]
  · by_cases same : 64*a=d
    · by_cases base : 64*b ≤ r
      · exact Or.inl ⟨0,fun k _ => by nlinarith only [base,congrArg (·*k) same]⟩
      · exact Or.inr ⟨0,fun k _ => by nlinarith only [Nat.lt_of_not_ge base,congrArg (·*k) same]⟩
    · right
      refine ⟨r+1,?_⟩
      intro k hk
      have gap := Nat.mul_le_mul_right k (show d+1 ≤ 64*a by omega)
      nlinarith only [gap,hk]

private theorem word_settles (w : List Move) (r : ℕ) :
    Settles (fun k=>descends w (r+6^w.length*k)) := by
  obtain ⟨a,_,lift⟩ := run_lift w r 1 (by decide)
  simp only [Nat.mul_one] at lift
  cases val : run w r with
  | none => exact Or.inr ⟨0,fun k _ => by simp [descends,lift,val]⟩
  | some b =>
    have eq (k : ℕ) : descends w (r+6^w.length*k) ↔ 64*(b+a*k) ≤ r+6^w.length*k := by
      simp [descends,lift,val]
    rcases affine_settles r (6^w.length) b a with ⟨K,h⟩|⟨K,h⟩
    · exact Or.inl ⟨K,fun k hk => (eq k).mpr (h k hk)⟩
    · exact Or.inr ⟨K,fun k hk hd => h k hk ((eq k).mp hd)⟩

def moves : List Move := [.idle,.forward,.double,.inverseOdd]

def words : ℕ → List (List Move)
  | 0 => [[]]
  | n+1 => moves.flatMap (fun a => (words n).map (a::·))

theorem mem_words (w : List Move) (L : ℕ) : w∈words L ↔ w.length=L := by
  induction L generalizing w with
  | zero => simp [words]
  | succ L ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      have member : a∈moves := by cases a <;> simp [moves]
      simp [words,ih,member]

private theorem finite_settles {α : Type*} (xs : List α) (P : α→ℕ→Prop)
    (each : ∀ a∈xs, Settles (P a)) : Settles (fun n=>∃a∈xs,P a n) := by
  induction xs with
  | nil => exact Or.inr ⟨0,fun _ _ => by simp⟩
  | cons a as ih =>
    rcases each a (by simp) with ⟨K,h⟩ | ⟨K,h⟩
    · exact Or.inl ⟨K,fun j hj=>⟨a,by simp,h j hj⟩⟩
    · rcases ih (fun b hb=>each b (by simp [hb])) with ⟨J,g⟩ | ⟨J,g⟩
      · left
        refine ⟨J,?_⟩
        intro j hj
        obtain ⟨b,mem,hp⟩ := g j hj
        exact ⟨b,by simp [mem],hp⟩
      · right
        refine ⟨max K J,?_⟩
        rintro j hj ⟨b,mem,hp⟩
        rcases List.mem_cons.mp mem with eq|tail
        · exact h j ((le_max_left K J).trans hj) (eq ▸ hp)
        · exact g j ((le_max_right K J).trans hj) ⟨b,tail,hp⟩

theorem settles_on_residue (L r : ℕ) : Settles (fun k=>shortDescent L (r+6^L*k)) := by
  have all := finite_settles (words L) (fun w k=>descends w (r+6^L*k)) (by
    intro w hw
    rw [←(mem_words w L).mp hw]
    exact word_settles w r)
  simpa only [shortDescent,mem_words] using all

private theorem common_cutoff (D : ℕ) (P : ℕ→ℕ→Prop)
    (h : ∀ r<D, ∃ K, ∀ k ≥ K, P r k) :
    ∃ K, ∀ r<D, ∀ k ≥ K, P r k := by
  induction D with
  | zero => exact ⟨0,by simp⟩
  | succ D ih =>
    obtain ⟨K,old⟩ := ih (fun r hr=>h r (by omega))
    obtain ⟨J,new⟩ := h D (by omega)
    refine ⟨max K J,?_⟩
    intro r hr k hk
    by_cases atEnd : r=D
    · exact atEnd ▸ new k ((le_max_right K J).trans hk)
    · exact old r (by omega) k ((le_max_left K J).trans hk)

/-- One complete rejecting progression at each prescribed ordinary cap. -/
theorem rejecting_residue (L : ℕ) :
    ∃ r<6^L, ∃ K, ∀ k ≥ K, ¬shortDescent L (r+6^L*k) := by
  classical
  by_contra! none
  have accepted (r : ℕ) (hr : r<6^L) : ∃ K, ∀ k ≥ K, shortDescent L (r+6^L*k) := by
    rcases settles_on_residue L r with yes|⟨K,no⟩
    · exact yes
    · obtain ⟨k,hk,yes⟩ := none r hr K
      exact False.elim (no k hk yes)
  obtain ⟨K,all⟩ := common_cutoff (6^L) _ accepted
  obtain ⟨B,gt,_,reject⟩ := cofinal_rejection L (6^L*K+1)
  let n := 9*B-1
  have pp : 0<(6:ℕ)^L := by positivity
  have div : K ≤ n/(6^L) := (Nat.le_div_iff_mul_le pp).mpr (by
    rw [Nat.mul_comm]; dsimp only [n]; omega)
  have hit := all (n%6^L) (Nat.mod_lt _ pp) (n/6^L) div
  exact reject (by simpa only [Nat.mod_add_div] using hit)

end CollatzConjecture.SparseGateOrdinaryObstruction
