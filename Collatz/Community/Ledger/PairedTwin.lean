import Collatz.Community.Ledger.PairedMixed

/-!
# A common last separation with no bound on its price

At an ordinary record either the true class pays the whole primary
prefix, or two specific arms share that same last separation and
individually pay the earlier prefix at their own left index.
-/

namespace CollatzConjecture.PairedTwin
open PairedOrbitCover PairedGapTransfer PairedLast PairedMixed
set_option maxHeartbeats 3500000
set_option maxRecDepth 54000

variable {T fee : ℕ → ℕ} {x y c b q p v : ℕ} {P : ℕ → Prop}

def Fresh (T : ℕ → ℕ) (c q y : ℕ) : Prop :=
  Last T y c ∧ Below T (Same y) (left q) ∧ ¬Hit y q ∧
  (∀ p, 0<p → Same y (A p) → q≤p) ∧
  (∀ v, 0<v → Same y (C v) → v<q → T c ≤ T (right v))

def Twin (T : ℕ → ℕ) (c q : ℕ) : Prop :=
  0<q ∧ T (left q) < T c ∧ Fresh T c q (A q) ∧ Fresh T c q (B q) ∧
  ∀ p, 0<p → Last T (A p) c → q≤p

def Early (T : ℕ → ℕ) (c : ℕ) : Prop :=
  ∃ p, 0<p ∧ T (left p) < T c ∧ Last T (A p) c

private theorem labels (i : Stable P) (e : Same x y) : P x ↔ P y := by
  have h (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply]; exact (i n).trans (ih _)
  obtain ⟨a,b,l⟩ := e
  rw [h a x,h b y,l]

private theorem stable (x : ℕ) : Stable (Same x) := by
  intro y
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨i+1,j,by rw [Function.iterate_succ_apply',e,← Function.iterate_succ_apply,
      Function.iterate_succ_apply']⟩
  rintro ⟨i,j,e⟩
  exact ⟨i,j+1,by rw [Function.iterate_succ_apply,e]⟩

private theorem flips (e : Same x y) : Same y x := by
  obtain ⟨i,j,h⟩ := e
  exact ⟨j,i,h.symm⟩

theorem transport (h : Last T x c)
    (e : ∀ P, Stable P → Below T P c → (P x ↔ P y)) : Last T y c :=
  ⟨h.1,fun P i l => (h.2 P i l).trans (iff_congr (e _ i l) Iff.rfl)⟩

theorem coincide (g : Last T x c) (h : Last T y c)
    (i : Stable P) (l : Below T P c) : P x ↔ P y := by
  have eq := (g.2 _ i l).symm.trans (h.2 _ i l)
  tauto

theorem outside (g : Last T x c) : ¬Same x 1 := by
  obtain ⟨P,i,b,f⟩ := g.1.2
  exact fun e => f ((g.2 _ i b).mpr (labels i e))

theorem together (g : Last T x c) (h : Last T y c)
    (s : PairedPure.Pure T x c) : Same x y :=
  (coincide g h (stable _) s.2.1).mp ⟨0,0,rfl⟩

private theorem toA (r : Costs T fee) (h : Last T (B p) c)
    (o : 0<p) (l : T (left p)<T c) : Last T (A p) c := by
  apply transport h
  intro P i b
  exact (r.first i o).mp (b _ (by unfold left;omega) (by unfold left;omega) l)

private theorem toB (r : Costs T fee) (h : Last T (A p) c)
    (o : 0<p) (l : T (left p)<T c) : Last T (B p) c := by
  apply transport h
  intro P i b
  exact ((r.first i o).mp (b _ (by unfold left;omega) (by unfold left;omega) l)).symm

/-- A failure of the single component below b exposes a shared A arm.
Only the cheap arm bound at an earlier active address is used. -/
theorem exposed (arm : Arms T) (g : Last T x c) (k : T b ≤ T c)
    (no : ¬Below T (Same x) b) :
    ∃ p, 0<p ∧ T (left p) < T b ∧ Last T (A p) c := by
  classical
  let S := Same x
  have st : Stable S := stable _
  have ex : ∃ n, ∃ e, Valid e ∧ ¬Q S e ∧ T e=n ∧ n<T b := by
    by_contra bad
    exact no fun e a z v => Classical.byContradiction fun m => bad ⟨_,e,⟨a,z⟩,m,rfl,v⟩
  obtain ⟨e,a,f,w,l⟩ := Nat.find_spec ex
  have prior : Below T S e := by
    intro y u z t
    by_contra m
    have j := t.trans_eq w
    exact Nat.find_min ex j ⟨y,⟨u,z⟩,m,rfl,j.trans l⟩
  obtain ⟨p,y,o,_,v,_,eq⟩ := arm (c:=e) ⟨a,S,st,prior,f⟩
  have small := w.trans_lt l
  refine ⟨p,o,v.trans_lt small,transport g ?_⟩
  intro P i d
  have u := small.trans_le k
  have h := (eq _ i (fun _ t z r => d _ t z (r.trans u))).mp (d _ a.1 a.2 u)
  by_cases z : Same x (A p)
  · exact labels i z
  have m : Same x y :=
    Classical.byContradiction fun n => f ((eq _ st prior).mpr (iff_of_false n z))
  exact (labels i m).trans h

theorem pure_of_no_early (arm : Arms T) (g : Last T x c) (no : ¬Early T c) :
    PairedPure.Pure T x c := by
  have b : Below T (Same x) c :=
    Classical.byContradiction fun n => no (exposed arm g le_rfl n)
  exact ⟨g.1.1,b,fun f => outside g (((g.2 _ (stable _) b).mp f).mp ⟨0,0,rfl⟩)⟩

private theorem lt (r : Costs T fee) (o : 0<p) (a : 0<q) :
    T (left p) < T (left q) ↔ p<q := by
  rw [r.left_eq o,r.left_eq a];unfold left;omega

private theorem fresh (r : Costs T fee) (arm : Arms T) (a : 0<q)
    (l : T (left q)<T c) (minA : ∀ p, 0<p → Last T (A p) c → q≤p)
    (g : Last T y c) : Fresh T c q y := by
  have fromB (p) (o : 0<p) (e : Last T (B p) c) : q≤p := by
    by_contra! smaller
    exact smaller.not_ge (minA _ o (toA r e o (((lt r o a).mpr smaller).trans l)))
  refine ⟨g,?_,?_,?_,?_⟩
  · by_contra no
    obtain ⟨p,o,m,e⟩ := exposed arm g l.le no
    exact ((lt r o a).mp m).not_ge (minA p o e)
  · rintro (e|⟨p,o,m,k⟩)
    · exact outside g e
    exact m.not_ge (fromB p o (transport g (fun _ i _ => labels i k)))
  · intro p o e
    exact minA p o (transport g (fun _ i _ => labels i e))
  intro v o e m
  by_contra! earlier
  refine m.not_ge (fromB v o (transport g ?_))
  intro P i b
  exact (labels i e).trans ((r.second i o).mp
    (b _ (by unfold right;omega) (by unfold right;omega) earlier))

theorem earliest (r : Costs T fee) (arm : Arms T) (a : Early T c) :
    ∃ q, Twin T c q := by
  classical
  obtain ⟨o,l,g⟩ := Nat.find_spec a
  have low (p) (u : 0<p) (h : Last T (A p) c) : Nat.find a≤p := by
    by_contra! t
    exact Nat.find_min a t ⟨u,((lt r u o).mpr t).trans l,h⟩
  exact ⟨_,o,l,fresh r arm o l low g,fresh r arm o l low (toB r g o l),low⟩


theorem Twin.not_paid (t : Twin T c q) : ¬Covers threshold := by
  intro paid
  have a := t.1
  have g := paid.1 (A q) (by unfold A;omega)
  rw [show (A q)/2^40+1=q by unfold A;omega] at g
  exact t.2.2.1.2.2.1 g

theorem Twin.price (r : Costs T fee) (arm : Arms T) (t : Twin T c q)
    (g : Last T y c) (a : 0<v) (e : Same y (C v)) : q<threshold v := by
  rcases le_or_gt q v with l|l
  · exact lt_of_le_of_lt l (wide v a)
  apply PairedPure.right_bound r t.1 a
  have m := fresh r arm t.1 t.2.1 t.2.2.2.2 g
  exact t.2.1.le.trans (m.2.2.2.2 v a e l)

theorem Twin.either (r : Costs T fee) (t : Twin T c q) :
    Same (A q) (B q) ∨
    (PairedPure.Pure T (A q) (left q) ∧ PairedPure.Pure T (B q) (left q)) := by
  by_cases h : Same (A q) (B q)
  · exact .inl h
  have v : Valid (left q) := by have := t.1;unfold Valid left;constructor <;> omega
  right
  refine ⟨⟨v,t.2.2.1.2.1,?_⟩,v,t.2.2.2.1.2.1,?_⟩
  · exact fun e => h (((r.first (stable _) t.1).mp e).mpr ⟨0,0,rfl⟩)
  exact fun e => h (flips (((r.first (stable _) t.1).mp e).mp ⟨0,0,rfl⟩))

private theorem dropA (k u : ℕ) : Same (A (3^k*u)) (A (2^k*u)) := by
  refine ⟨0,k,?_⟩
  rw [Function.iterate_zero_apply]
  unfold A
  rw [Nat.mul_left_comm (2^40) (2^k),shortcutIterate_two_pow_mul_sub_one,
    Nat.mul_left_comm (2^40) (3^k)]

theorem Twin.unit (t : Twin T c q) : ¬3∣q := by
  rintro ⟨v,rfl⟩
  have a := t.1
  have k := t.2.2.1.2.2.2.1 (2*v) (by omega) (dropA 1 v)
  omega

/-- Even meetings with B above the current price can reduce the bound.
No upper bound on k, no requirement that the visitor fit below q. -/
theorem Twin.over (r : Costs T fee) (t : Twin T c q)
    (g : Last T y c) (k u : ℕ) (o : 0<u) (low : 2^k*u<q)
    (e : Same y (B (3^k*u))) : T c ≤ T (left (3^k*u)) := by
  by_contra! bound
  have z := toA r (transport g (fun _ i _ => labels i e)) (by positivity) bound
  exact low.not_ge (t.2.2.2.2 _ (by positivity)
    (transport z (fun _ i _ => labels i (dropA k u))))

theorem Twin.room (t : Twin T c q) (g : Joint T x (2*x) c) : x<2^40*q := by
  by_contra! bad
  have a := t.1
  obtain ⟨P,i,b,f⟩ := g.last.1.2
  have e := g.early _ _ (.ordinary (show 0 < A q by unfold A;omega))
    (by unfold A;omega) P i b
  exact f ((t.2.2.1.1.2 _ i b).mpr e)

/-- All ordinary records, even with arbitrarily large price defects. -/
theorem reduce (r : Costs T fee) (arm : Arms T) (g : Last T x c) :
    PairedPure.Pure T x c ∨ ∃ q, Twin T c q := by
  by_cases a : Early T c
  · exact .inr (earliest r arm a)
  exact .inl (pure_of_no_early arm g a)

def Inspect {α : Type} (T : ℕ → ℕ) (d : α → ℕ) (U Affordable : α → Prop) :=
  ∀ x c, Joint T x (2*x) c → PairedPure.Pure T x c → ∃ a, U a ∧ d a=c ∧ Affordable a

/-- A record test on actual single components plus two obstructions.
The site chosen need not preserve the original label. -/
theorem gap_iff {α : Type} {d m : α → ℕ} {label : α → ℕ → Prop} {U Affordable : α → Prop}
    (r : Costs T fee) (s : Sites T d m label U Affordable)
    (valid : ∀ a, U a → Valid (d a)) (z : Distinct T) (arm : Arms T) :
    (∀ a, U a → Affordable a) ↔
    Inspect T d U Affordable ∧ (∀ c q, ¬Twin T c q) ∧ ∀ v, ¬Block T v := by
  have h := gap_iff_two r s valid z arm
  constructor
  · intro a
    obtain ⟨p,n⟩ := h.mp a
    exact ⟨fun x c g _ => p x c g,
      fun _ _ t => t.not_paid ((PairedGapTransfer.gapA_iff r s).mp a),n⟩
  rintro ⟨p,n,k⟩
  refine h.mpr ⟨?_,k⟩
  intro x c g
  rcases reduce r arm g.last with y|⟨q,t⟩
  · exact p x c g y
  exact (n c q t).elim

#print axioms exposed
#print axioms earliest
#print axioms together
#print axioms Twin.price
#print axioms Twin.either
#print axioms Twin.over
#print axioms Twin.unit
#print axioms Twin.room
#print axioms Twin.not_paid
#print axioms reduce
#print axioms gap_iff

/-- Either arm may use an earlier A, an earlier B, or a C through
the present tariff. No hypothesis that the target has itself paid. -/
def Touch (q y : ℕ) :=
  Hit y q ∨ (∃ p, 0<p ∧ p<q ∧ Same y (A p)) ∨
    ∃ v, 0<v ∧ threshold v≤q ∧ Same y (C v)

def EitherArm := ∀ q, 0<q → ¬3∣q → Touch q (A q) ∨ Touch q (B q)

theorem Twin.untouched (r : Costs T fee) (arm : Arms T) (t : Twin T c q)
    (g : Last T y c) : ¬Touch q y := by
  have f := fresh r arm t.1 t.2.1 t.2.2.2.2 g
  rintro (a|⟨p,o,l,e⟩|⟨v,o,l,e⟩)
  · exact f.2.2.1 a
  · exact l.not_ge (f.2.2.2.1 _ o e)
  exact l.not_gt (t.price r arm g o e)

theorem every_last (r : Costs T fee) (arm : Arms T) (weak : EitherArm)
    (g : Last T x c) : PairedPure.Pure T x c := by
  rcases reduce r arm g with a|⟨q,t⟩
  · exact a
  rcases weak q t.1 t.unit with e|e
  · exact (t.untouched r arm t.2.2.1.1 e).elim
  exact (t.untouched r arm t.2.2.2.1.1 e).elim

/-- Under the either-arm test the fibers of the last-address map
are exactly the ordinary meeting classes outside the class of 1. -/
theorem fibers (r : Costs T fee) (arm : Arms T) (weak : EitherArm)
    (g : Last T x c) : Last T y c ↔ Same x y :=
  ⟨fun h => together g h (every_last r arm weak g),
    fun e => transport g (fun _ i _ => labels i e)⟩

theorem gap_iff_arms {α : Type} {d m : α → ℕ} {label : α → ℕ → Prop} {U Affordable : α → Prop}
    (r : Costs T fee) (s : Sites T d m label U Affordable)
    (valid : ∀ a, U a → Valid (d a)) (z : Distinct T) (arm : Arms T) :
    (∀ a, U a → Affordable a) ↔
    EitherArm ∧ Inspect T d U Affordable ∧ ∀ v, ¬Block T v := by
  constructor
  · intro g
    obtain ⟨p,_,stop⟩ := (gap_iff r s valid z arm).mp g
    refine ⟨?_,p,stop⟩
    intro q a _
    have h := ((PairedGapTransfer.gapA_iff r s).mp g).1 (A q) (by unfold A;omega)
    rw [show (A q)/2^40+1=q by unfold A;omega] at h
    exact .inl (.inl h)
  rintro ⟨weak,p,stop⟩
  exact (gap_iff_two r s valid z arm).mpr
    ⟨fun x c g => p x c g (every_last r arm weak g.last),stop⟩

#print axioms Twin.untouched
#print axioms every_last
#print axioms fibers
#print axioms gap_iff_arms

private theorem before (r : Costs T fee) (arm : Arms T) (a : 0<q)
    (o : ¬Touch q y) : Below T (Same y) (left q) := by
  classical
  let S := Same y
  have st : Stable S := stable _
  by_contra bad
  have ex : ∃ k, ∃ c, Valid c ∧ ¬Q S c ∧ T c=k ∧ k<T (left q) := by
    by_contra no
    exact bad fun e j z v => Classical.byContradiction fun n => no ⟨_,e,⟨j,z⟩,n,rfl,v⟩
  obtain ⟨c,d,h,w,k⟩ := Nat.find_spec ex
  have prior : Below T S c := by
    intro u i z t
    by_contra n
    have j := t.trans_eq w
    exact Nat.find_min ex j ⟨u,⟨i,z⟩,n,rfl,j.trans k⟩
  have l := w.trans_lt k
  obtain ⟨p,x,f,_,v,cases,eq⟩ := arm (c:=c) ⟨d,S,st,prior,h⟩
  have m := (lt r f a).mp (v.trans_lt l)
  have miss : ¬S (A p) := fun e => o (.inr (.inl ⟨p,f,m,e⟩))
  have noB (u) (i : 0<u) (g : u<q) : ¬S (B u) := fun e => o (.inl (.inr ⟨u,i,g,e⟩))
  rcases cases with e | ⟨_,rfl,cap⟩ | ⟨rfl,less⟩
  · rw [e] at h
    exact h ((r.first st f).mpr (iff_of_false (noB p f m) miss))
  · have small : threshold p≤q := le_of_not_gt fun t => (cap _ a t).not_ge l.le
    exact h ((eq _ st prior).mpr (iff_of_false (fun e => o (.inr (.inr ⟨p,f,small,e⟩))) miss))
  have j : 0<2*p := by omega
  exact h ((eq _ st prior).mpr (iff_of_false (noB _ j ((lt r j a).mp (less.trans l))) miss))

/-- The obstruction has a statement using only actual ordinary meetings.
The earliest witness obtained in the reverse direction may have a
smaller index than the original missed pair. -/
theorem arms_iff (r : Costs T fee) (z : Distinct T) (arm : Arms T) :
    EitherArm ↔ ∀ c q, ¬Twin T c q := by
  constructor
  · intro weak c q t
    rcases weak q t.1 t.unit with e|e
    · exact t.untouched r arm t.2.2.1.1 e
    exact t.untouched r arm t.2.2.2.1.1 e
  intro no q a _
  by_contra! bad
  have u : ¬Touch q (A q) := bad.1
  have v : ¬Touch q (B q) := bad.2
  have ua : ¬Same (A q) 1 := fun k => u (.inl (.inl k))
  have vb : ¬Same (B q) 1 := fun k => v (.inl (.inl k))
  have uA := u
  have l := before r arm a u
  have h := before r arm a v
  let S := fun t => Same (A q) t ∨ Same (B q) t
  have i : Stable S := fun n => or_congr (stable _ n) (stable _ n)
  have pay : Below T S (left q) := fun e j p t => or_congr (l e j p t) (h e j p t)
  have also : Q S (left q) :=
    (r.first i a).mpr (iff_of_true (.inr ⟨0,0,rfl⟩) (.inl ⟨0,0,rfl⟩))
  obtain ⟨c,g⟩ := exists_last r z (show 0 < A q by unfold A;omega) ua
  have low : T (left q) < T c := by
    by_contra! w
    have paid : Q S c := by
      rcases w.lt_or_eq with t|t
      · exact pay _ g.1.1.1 g.1.1.2 t
      obtain ⟨p,y,u,_,k,cases,eq⟩ := arm g.1
      have prior : Below T S c := fun _ e j d => pay _ e j (d.trans_eq t)
      have k' := k.trans_eq t
      have small : p≤q := le_of_not_gt fun e => ((lt r a u).mpr e).not_ge k'
      have miss (j : p<q) : ¬S (A p) := fun d =>
        d.elim (fun f => uA (.inr (.inl ⟨p,u,j,f⟩))) (fun f => v (.inr (.inl ⟨p,u,j,f⟩)))
      rcases cases with e|⟨_,rfl,cap⟩|⟨rfl,less⟩
      · have m : p=q := by
          rw [e,r.left_eq u,r.left_eq a] at t
          unfold left at t;omega
        rw [e,m]
        exact also
      · have bound : threshold p≤q := le_of_not_gt fun d => (cap _ a d).ne t.symm
        have j := (wide p u).trans_le bound
        exact (eq _ i prior).mpr (iff_of_false
          (fun d => d.elim (fun f => uA (.inr (.inr ⟨p,u,bound,f⟩)))
             (fun f => v (.inr (.inr ⟨p,u,bound,f⟩)))) (miss j))
      have pos : 0<2*p := by omega
      have j := (lt r pos a).mp (less.trans_eq t)
      exact (eq _ i prior).mpr (iff_of_false
        (fun d => d.elim (fun f => uA (.inl (.inr ⟨_,pos,j,f⟩)))
          (fun f => v (.inl (.inr ⟨_,pos,j,f⟩)))) (miss (by omega)))
    have cut := ((g.2 _ i (fun _ p j b => pay _ p j (b.trans_le w))).mp paid).mp
      (.inl ⟨0,0,rfl⟩)
    exact cut.elim ua vb
  obtain ⟨p,t⟩ := earliest r arm ⟨q,a,low,g⟩
  exact no _ _ t

#print axioms arms_iff

private theorem lap (u : ℕ) (o : 0<u) : shortcutStep^[3] (8*u-5)=9*u-5 := by
  rw [Function.iterate_succ_apply,Function.iterate_succ_apply,Function.iterate_one]
  have a : shortcutStep (8*u-5)=12*u-7 := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)];omega
  have b : shortcutStep (12*u-7)=18*u-10 := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)];omega
  rw [a,b,shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega)]
  omega

private theorem cycle (j u : ℕ) (o : 0<u) :
    shortcutStep^[3*j] (8^j*u-5)=9^j*u-5 := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    have z : 0 < 8^j*u := by positivity
    rw [Nat.mul_succ,Function.iterate_add_apply,pow_succ',Nat.mul_assoc,lap _ z,
      Nat.mul_left_comm 9,ih _ (by omega),pow_succ,Nat.mul_assoc]

/-- Let the visitor be overpriced, provided a ternary discount at the
other arm brings its new index below q. All four clocks may vary. -/
theorem Twin.discount (r : Costs T fee) (t : Twin T c q) (g : Last T y c)
    (i h j k u : ℕ) (o : 0<u)
    (div : 2^h * shortcutStep^[i] y + 5 = 9^(21+j)*(3^k*u))
    (cut : 2^k*(8^j*u)<q) :
    T c ≤ T (left (3^k*(8^j*u))) := by
  apply t.over r g k _ (by positivity) cut
  refine ⟨i,h+3*(21+j),?_⟩
  have w : 0<3^k*u := by positivity
  rw [Function.iterate_add_apply]
  unfold B
  rw [show 2^63*(3^k*(8^j*u))=8^(21+j)*(3^k*u) by
    rw [pow_add,Nat.mul_assoc,Nat.mul_left_comm (3^k)];rfl,
    cycle _ _ w,←div,Nat.add_sub_cancel,shortcutIterate_two_pow_mul]

#print axioms Twin.discount
end CollatzConjecture.PairedTwin
