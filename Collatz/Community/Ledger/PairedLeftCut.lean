import Collatz.Community.Ledger.PairedPeel
import Collatz.Community.Ledger.PairedLast
import Collatz.Community.Ledger.PairedPure

/-!
# Secondary order through the first potentially unpaid left comparison

We assume agreement only below the preceding price. The input can be
strictly below the price of its own last separation.
-/
namespace CollatzConjecture.PairedLeftCut
open PairedOrbitCover PairedGapTransfer PairedPeel
set_option maxHeartbeats 3200000
set_option maxRecDepth 54000

variable {T V H fee : ℕ → ℕ} {b c p u y q M x : ℕ} {P : ℕ → Prop}
private theorem gl {p : ℕ} (a : 0<p) : PairedPeel.grade (left p)=8*left p := by
  unfold PairedPeel.grade left
  rw [ite_eq_right (by omega)]
private theorem gr {p : ℕ} (a : 0<p) : PairedPeel.grade (right p)=9*right p := by
  unfold PairedPeel.grade right
  rw [ite_eq_left (by omega)]
private theorem gt {p : ℕ} (a : 0<p) : PairedPeel.grade (turn p)=8*turn p := by
  unfold PairedPeel.grade turn
  rw [ite_eq_right (by omega)]

private theorem stable (x : ℕ) : Stable (Same x) := by
  intro y
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨i+1,j,by rw [Function.iterate_succ_apply',e,← Function.iterate_succ_apply,
      Function.iterate_succ_apply']⟩
  rintro ⟨i,j,e⟩
  exact ⟨i,j+1,by rw [Function.iterate_succ_apply,e]⟩

private theorem labels {x : ℕ} (i : Stable P) (e : Same x y) : P x ↔ P y := by
  have h (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply]; exact (i n).trans (ih _)
  obtain ⟨a,b,l⟩ := e
  rw [h a x,h b y,l]

variable (r : Costs T fee) (o : 0<q) (h : PairedLast.Last T x (left q))
    (w : Window T V Door (left q) b M) (cost : 2^40*(q-1) ≤ M)

include r o w cost in
private theorem small (i : Stable P) (l : Below T P (left q)) (a : 0<p) (f : p<q) :
    P (B p) ↔ P 1 := by
  have k : T (left p) < T (left q) := by
    rw [r.left_eq a,r.left_eq o];unfold left;omega
  exact ((r.first i a).mp (l _ (by unfold left;omega) (by unfold left;omega) k)).trans
    (w.low _ i l _ (by unfold A;omega) (by unfold A;omega))

include r o h w cost in
theorem singleton (arm : PairedLast.Arms T) :
    PairedPure.Pure T x (left q) ∧
    (∀ u, 0<u → Same x (C u) → q<threshold u) ∧
    (∀ p, 0<p → Same x (B p) → q≤p) ∧
    (∀ y, 0<y → Same x y → M≤y) := by
  classical
  obtain ⟨P,i,l,_,f⟩ := w.witness
  have miss : ¬(P x ↔ P 1) := fun e => f ((h.2 _ i l).mpr e)
  have base (y) (a : 0<y) (e : Same x y) : M≤y :=
    le_of_not_gt fun k => miss ((labels i e).trans (w.low _ i l _ a k))
  have before : Below T (Same x) (left q) := by
    let S := Same x
    have st : Stable S := stable _
    by_contra bad
    have ex : ∃ k, ∃ c, Valid c ∧ ¬Q S c ∧ T c=k ∧ k<T (left q) := by
      by_contra no
      exact bad fun c a z v => Classical.byContradiction fun n => no ⟨_,c,⟨a,z⟩,n,rfl,v⟩
    obtain ⟨c,z,g,e,k⟩ := Nat.find_spec ex
    have prior : Below T S c := by
      intro y a d t
      by_contra n
      have j := t.trans_eq e
      exact Nat.find_min ex j ⟨y,⟨a,d⟩,n,rfl,j.trans k⟩
    have a := e.trans_lt k
    obtain ⟨p,y,u,_,v,_,eq⟩ := arm (c:=c) ⟨z,S,st,prior,g⟩
    have t := v.trans_lt a
    rw [r.left_eq u,r.left_eq o] at t
    have earlier := w.low _ i l (A p) (by unfold A;omega) (by unfold A;unfold left at t;omega)
    have other := (eq _ i (fun _ a₁ d₁ r₁ => l _ a₁ d₁ (r₁.trans a))).mp (l _ z.1 z.2 a)
    exact g ((eq _ st prior).mpr (iff_of_false
      (fun e => miss ((labels i e).trans (other.trans earlier)))
      (fun e => miss ((labels i e).trans earlier))))
  refine ⟨⟨h.1.1,before,?_⟩,?_,?_,base⟩
  · intro g
    exact miss (labels i (((h.2 _ (stable _) before).mp g).mp ⟨0,0,rfl⟩))
  · intro u v e
    by_contra! k
    have a := wide u v
    have t : T (right u)<T (left q) :=
      lt_of_not_ge (fun g => k.not_gt (PairedPure.right_bound r o v g))
    have y := (r.second i v).mp (l _ (by unfold right;omega) (by unfold right;omega) t)
    exact miss ((labels i e).trans (y.trans (small r o w cost i l v (by omega))))
  intro p v e
  exact le_of_not_gt fun k => miss ((labels i e).trans (small r o w cost i l v k))

variable (j : Prices T V) (sec : Secondary V H Door)
    (lim : V b ≤ V (left q))

include r o w cost j lim in
private theorem classify (i : Stable P) (l : Below T P (left q))
    (a : Active V c) (d : Door c) (k : V c ≤ V b) (f : ¬Q P c) :
    c=left q ∨ ∃ v, 0<v ∧ 9*v<8*q ∧ c=right v ∧ ¬(P (C v) ↔ P 1) := by
  have g : PairedPeel.grade c ≤ PairedPeel.grade (left q) :=
    le_of_not_gt fun e => (j.lower a d w.primary.1 e).not_ge (k.trans lim)
  rw [gl o] at g
  obtain ⟨p,t,rfl|rfl|rfl⟩ := d
  · rw [gl t] at g
    have p₀ : p≤q := by unfold left at g;omega
    rcases p₀.eq_or_lt with rfl|lt
    · exact .inl rfl
    have lt' : T (left p)<T (left q) := by
      rw [r.left_eq t,r.left_eq o];unfold left;omega
    exact (f (l _ (by unfold left;omega) (by unfold left;omega) lt')).elim
  · rw [gr t] at g
    have e : 9*p<8*q := by unfold right left at g;omega
    exact .inr ⟨p,t,e,rfl,fun eq => f ((r.second i t).mpr
      (eq.trans (small r o w cost i l t (by omega)).symm))⟩
  rw [gt t] at g
  have e : 2*p<q := by unfold turn left at g;omega
  exact (f ((j.third i t).mpr ((small r o w cost i l (by omega) e).trans
    (w.low _ i l _ (by unfold A;omega) (by unfold A;omega)).symm))).elim

include r o h w cost in
/-- When the record is no farther away than the next left price,
even a miss by one price still forces actual contact with one arm. -/
theorem split (arm : PairedLast.Arms T) :
    (Same x (B q) ∧ ¬Same x (A q)) ∨ (Same x (A q) ∧ ¬Same x (B q)) := by
  have e := (singleton r o h w cost arm).1.2.2
  have k : ¬(Same x (B q) ↔ Same x (A q)) := fun t => e ((r.first (stable _) o).mpr t)
  tauto

def End (x q b : ℕ) : Prop :=
  (b=left q ∧ ∀ u, 0<u → Same x (C u) → 8*q≤9*u) ∨
  ∃ v, 0<v ∧ 9*v<8*q ∧ b=right v ∧ Same x (C v) ∧ q<threshold v ∧
    ∀ u, 0<u → Same x (C u) → v≤u

include r o h w cost j sec lim in
theorem least (arm : PairedLast.Arms T) : End x q b := by
  obtain ⟨F,i,l,z,f⟩ := w.witness
  have m : ¬(F x ↔ F 1) := fun e => f ((h.2 _ i l).mpr e)
  have gd := secondary_door sec w
  have g : PairedPeel.grade b ≤ PairedPeel.grade (left q) :=
    le_of_not_gt fun e => (j.lower w.active gd w.primary.1 e).not_ge lim
  have before (u : ℕ) (a : 0<u) (e : Same x (C u)) : PairedPeel.grade b ≤ PairedPeel.grade (right u) := by
    by_contra! bad
    have less := j.lower w.active gd (show Door (right u) from ⟨u,a,.inr (.inl rfl)⟩) bad
    have k := bad.trans_le g
    rw [gr a,gl o] at k
    have t : u<q := by unfold right left at k;omega
    have pay := (r.second i a).mp (z _ (by unfold right;omega) (by unfold right;omega) less)
    exact m ((labels i e).trans (pay.trans (small r o w cost i l a t)))
  have data := singleton r o h w cost arm
  let S := Same x
  have st : Stable S := stable _
  have one : ¬S 1 := fun a => m (labels i a)
  have prior := data.1.2.1
  have earlier : Earlier V Door b S := by
    intro c ac lt dc
    by_contra bad
    rcases classify r o w cost j lim st prior ac dc lt.le bad with e|⟨v,a,t,e,k⟩
    · rw [e] at lt
      exact lt.not_ge lim
    have s : Same x (C v) := Classical.byContradiction fun n => k (iff_of_false n one)
    have bnd := before v a s
    have rev : PairedPeel.grade c ≤ PairedPeel.grade b :=
      le_of_not_gt fun e => (j.lower ac dc gd e).not_ge lt.le
    rw [e] at rev
    have ge := le_antisymm bnd rev
    obtain ⟨p,u,hb|hb|hb⟩ := gd
    · rw [hb,gl u,gr a] at ge
      unfold left right at ge;omega
    · rw [hb,gr u,gr a] at ge
      have eq : p=v := by unfold right at ge;omega
      rw [e,hb,eq] at lt;omega
    rw [hb,gt u,gr a] at ge
    unfold turn right at ge;omega
  have bad : ¬Q S b := fun k => data.1.2.2 ((agreement sec w st prior earlier).mpr k)
  rcases classify r o w cost j lim st prior w.active gd le_rfl bad with e|⟨v,a,t,e,k⟩
  · left
    refine ⟨e,?_⟩
    intro u p s
    have k := before u p s
    rw [e,gl o,gr p] at k
    unfold left right at k;omega
  have s : Same x (C v) := Classical.byContradiction fun n => k (iff_of_false n one)
  refine .inr ⟨v,a,t,e,s,data.2.1 v a s,?_⟩
  intro u p k
  have bnd := before u p k
  rw [e,gr a,gr p] at bnd
  unfold right at bnd;omega

#print axioms singleton
#print axioms split
#print axioms least
end CollatzConjecture.PairedLeftCut
