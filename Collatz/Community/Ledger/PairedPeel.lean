import Collatz.Community.Ledger.PairedGapTransfer

/-!
# Eliminate the earlier secondary comparisons outside the door family

Below the linked price, auxiliary secondary comparisons can be
cancelled one at a time while preserving all required door comparisons
and the primary discrepancy. The initial predicate need not agree
with the predicate of the link on any other component.
-/
namespace CollatzConjecture.PairedPeel
open PairedOrbitCover PairedGapTransfer
set_option maxHeartbeats 2700000
set_option maxRecDepth 54000

def Distinct (V : ℕ → ℕ) : Prop :=
  ∀ {x y}, Active V x → Active V y → V x=V y → x=y

def Supply (D : ℕ → Prop) (P : ℕ → Prop) (c : ℕ) :=
  ∀ y, D y → y<2^45*c → Q P y

/-- In the project, H is PowerHubRank.rank and V is PowerDoorOrder.rank.
The witness for obstruction comes from PowerCofactorRank, not the link. -/
structure Secondary (V H : ℕ → ℕ) (D : ℕ → Prop) : Prop where
  sep : Distinct V
  hub : Distinct H
  order : ∀ {x y}, ¬D x → V x ≤ V y → H x ≤ H y
  obstruction : ∀ {c}, Active V c → ¬D c → 2^43 ≤ c →
    ∃ R, Stable R ∧ Below H R c ∧ Supply D R c ∧ ¬Q R c
  norm : ∀ {c}, Active V c → ∃ t, c=7570+294912*t ∧
    ∀ P, Stable P → (Q P c ↔ (P (506+19683*t) ↔ P (1516+59049*t)))

/-- Only local size, prefix and agreement information on the chosen pair. -/
def Window (T V : ℕ → ℕ) (D : ℕ → Prop) (d b M : ℕ) : Prop :=
  (2^43 ≤ 4*M) ∧
  (∀ P, Stable P → Below T P d → ∀ y, 0<y → y<M → (P y ↔ P 1)) ∧
  (D d ∧ d < 2^45*(4*M)) ∧
  (∀ {x}, Active T x → T x < T d → D x ∧ x < 2^45*(4*M)) ∧
  (∀ {x}, Active V x → V x ≤ V b → D x → x < 2^45*(4*M)) ∧
  (Active V b) ∧
  (∀ P, Stable P → Below T P d → Below V P b → (Q P d ↔ Q P b)) ∧
  (∃ P, Stable P ∧ Below T P d ∧ Below V P b ∧ ¬Q P d)

theorem Window.high {T V : ℕ → ℕ} {D : ℕ → Prop} {d b M : ℕ} (a : Window T V D d b M) :
    2^43 ≤ 4*M :=
  a.1

theorem Window.low {T V : ℕ → ℕ} {D : ℕ → Prop} {d b M : ℕ} (a : Window T V D d b M) :
    ∀ P, Stable P → Below T P d → ∀ y, 0<y → y<M → (P y ↔ P 1) :=
  a.2.1

theorem Window.primary {T V : ℕ → ℕ} {D : ℕ → Prop} {d b M : ℕ} (a : Window T V D d b M) :
    D d ∧ d < 2^45*(4*M) :=
  a.2.2.1

theorem Window.earlier {T V : ℕ → ℕ} {D : ℕ → Prop} {d b M : ℕ} (a : Window T V D d b M) :
    ∀ {x}, Active T x → T x < T d → D x ∧ x < 2^45*(4*M) :=
  a.2.2.2.1

theorem Window.secondary {T V : ℕ → ℕ} {D : ℕ → Prop} {d b M : ℕ} (a : Window T V D d b M) :
    ∀ {x}, Active V x → V x ≤ V b → D x → x < 2^45*(4*M) :=
  a.2.2.2.2.1

theorem Window.active {T V : ℕ → ℕ} {D : ℕ → Prop} {d b M : ℕ} (a : Window T V D d b M) :
    Active V b :=
  a.2.2.2.2.2.1

theorem Window.agreement {T V : ℕ → ℕ} {D : ℕ → Prop} {d b M : ℕ} (a : Window T V D d b M) :
    ∀ P, Stable P → Below T P d → Below V P b → (Q P d ↔ Q P b) :=
  a.2.2.2.2.2.2.1

theorem Window.witness {T V : ℕ → ℕ} {D : ℕ → Prop} {d b M : ℕ} (a : Window T V D d b M) :
    ∃ P, Stable P ∧ Below T P d ∧ Below V P b ∧ ¬Q P d :=
  a.2.2.2.2.2.2.2

variable {T V H : ℕ → ℕ} {D P : ℕ → Prop} {d b M c : ℕ}

private theorem first_bad (i : Stable P) (e : ¬Below T P d) :
    ∃ x, Active T x ∧ T x < T d ∧ Below T P x ∧ ¬Q P x := by
  classical
  have ex : ∃ k, ∃ x, Valid x ∧ ¬Q P x ∧ T x=k ∧ k<T d := by
    by_contra no
    apply e
    intro x p z w
    by_contra h
    exact no ⟨_,x,⟨p,z⟩,h,rfl,w⟩
  obtain ⟨x,z,h,b,w⟩ := Nat.find_spec ex
  have prior : Below T P x := by
    intro y o p l
    by_contra u
    have j := l.trans_eq b
    exact Nat.find_min ex j ⟨y,⟨o,p⟩,u,rfl,j.trans w⟩
  exact ⟨x,⟨z,P,i,prior,h⟩,b.trans_lt w,prior,h⟩

private theorem wide (v : Secondary V H D) (w : Window T V D d b M)
    (a : Active V c) (i : Stable P) (l : Below T P d) (f : ¬Q P c) : 4*M<c := by
  obtain ⟨t,e,j⟩ := v.norm a
  by_contra! no
  have h := w.low _ i l
  exact f ((j _ i).mpr ((h _ (by omega) (by omega)).trans
    (h _ (by omega) (by omega)).symm))

def Through (V : ℕ → ℕ) (D : ℕ → Prop) (b : ℕ) (P : ℕ → Prop) :=
  ∀ x, Active V x → V x ≤ V b → D x → Q P x

/-- The correction predicate preserves every earlier door, as well as
both sides of the entire earlier primary comparison table. -/
theorem correction (v : Secondary V H D) (w : Window T V D d b M)
    (a : Active V c) (h : V c ≤ V b) (o : ¬D c) (g : 4*M<c) :
    ∃ R, Stable R ∧ Below T R d ∧ Q R d ∧ Supply D R (4*M) ∧ Below V R c ∧ ¬Q R c := by
  obtain ⟨R,i,l,s,f⟩ := v.obstruction a o (w.high.trans g.le)
  have small (x : ℕ) (q : D x) (k : x < 2^45*(4*M)) : Q R x :=
    s _ q (by omega)
  have lo : Below T R d := by
    by_contra bad
    obtain ⟨x,u,k,_,e⟩ := first_bad i bad
    have p := w.earlier u k
    exact e (small _ p.1 p.2)
  have paid : Through V D b R := fun x u k q => small _ q (w.secondary u k q)
  refine ⟨R,i,lo,small _ w.primary.1 w.primary.2,fun _ h => small _ h,?_,f⟩
  by_contra bad
  obtain ⟨x,u,k,_,e⟩ := first_bad i bad
  by_cases q : D x
  · exact e (paid x u (k.le.trans h) q)
  rcases (v.order q k.le).lt_or_eq with t|t
  · exact e (l _ u.1.1 u.1.2 t)
  have lo' : Below H R x := fun _ p z j => l _ p z (j.trans_eq t)
  have same := v.hub (x:=x) (y:=c) ⟨u.1,R,i,lo',e⟩ ⟨a.1,R,i,l,f⟩ t
  exact k.ne (congrArg V same)

theorem secondary_door (v : Secondary V H D) (w : Window T V D d b M) : D b := by
  by_contra bad
  obtain ⟨P,i,l,k,e⟩ := w.witness
  have f : ¬Q P b := fun p => e ((w.agreement _ i l k).mpr p)
  obtain ⟨R,j,lo,q,_,u,z⟩ := correction v w w.active le_rfl bad (wide v w w.active i l f)
  exact z ((w.agreement _ j lo u).mp q)

def Table (D : ℕ → Prop) (M : ℕ) (P R : ℕ → Prop) :=
  ∀ x, D x → x < 2^45*(4*M) → (Q P x ↔ Q R x)

def Earlier (V : ℕ → ℕ) (D : ℕ → Prop) (b : ℕ) (P : ℕ → Prop) :=
  ∀ x, Active V x → V x < V b → D x → Q P x

private def Bad (T V : ℕ → ℕ) (D : ℕ → Prop) (d b M : ℕ) (P : ℕ → Prop) (k : ℕ) :=
  ∃ S c, Stable S ∧ Below T S d ∧ Table D M P S ∧
    Active V c ∧ V c < V b ∧ Below V S c ∧ ¬Q S c ∧ V b-V c=k

/-- Lift the primary label through the secondary prefix while preserving
all comparison signs on every door in the whole window, not just the
active doors. No assumption that the primary comparison fails. -/
theorem lift (v : Secondary V H D) (w : Window T V D d b M)
    (i : Stable P) (l : Below T P d) (a : Earlier V D b P) :
    ∃ F, Stable F ∧ Below T F d ∧ Below V F b ∧ Table D M P F := by
  classical
  by_contra fail
  have next (S : ℕ → Prop) (j : Stable S) (u : Below T S d) (g : Table D M P S) :
      ¬Below V S b := fun z => fail ⟨S,j,u,z,g⟩
  have ex : ∃ k, Bad T V D d b M P k := by
    have self : Table D M P P := fun _ _ _ => Iff.rfl
    obtain ⟨c,r,s,t,e⟩ := first_bad i (next _ i l self)
    exact ⟨_,P,c,i,l,self,r,s,t,e,rfl⟩
  obtain ⟨S,c,j,u,g,r,s,t,e,y⟩ := Nat.find_spec ex
  have off : ¬D c :=
    fun p => e ((g _ p (w.secondary r s.le p)).mp (a _ r s p))
  obtain ⟨R,k,lo,_,h,p,n⟩ := correction v w r s.le off (wide v w r j u e)
  let F := fun m => (S m ↔ R m)
  have st : Stable F := fun m => iff_congr (j m) (k m)
  have low : Below T F d := fun x o a' b' => iff_congr (u _ o a' b') (lo _ o a' b')
  have keep : Table D M P F := by
    intro m f sm
    apply (g m f sm).trans
    have eq := h m f sm
    unfold Q at eq ⊢
    unfold F
    rw [eq]
    tauto
  have yes : Q F c := by
    unfold Q at e n ⊢
    unfold F
    tauto
  obtain ⟨x,m,jx,jp,jf⟩ := first_bad st (next _ st low keep)
  have high : V c < V x := by
    rcases lt_trichotomy (V x) (V c) with lt|eq|gt
    · exact (jf (iff_congr (t _ m.1.1 m.1.2 lt) (p _ m.1.1 m.1.2 lt))).elim
    · exact (jf ((v.sep m r eq).symm ▸ yes)).elim
    exact gt
  exact Nat.find_min ex (m:=V b-V x) (by omega)
    ⟨F,x,st,low,keep,m,jx,jp,jf,rfl⟩

theorem agreement (v : Secondary V H D) (w : Window T V D d b M)
    (i : Stable P) (l : Below T P d) (a : Earlier V D b P) : Q P d ↔ Q P b := by
  obtain ⟨F,j,u,z,g⟩ := lift v w i l a
  have o := secondary_door v w
  exact (g _ w.primary.1 w.primary.2).trans ((w.agreement _ j u z).trans
    (g _ o (w.secondary w.active le_rfl o)).symm)

theorem transfer (v : Secondary V H D) (w : Window T V D d b M)
    (i : Stable P) (l : Below T P d) (a : Through V D b P) : Q P d :=
  (agreement v w i l (fun x p t => a x p t.le)).mpr
    (a _ w.active le_rfl (secondary_door v w))

def turn (u : ℕ) := 7570+294912*(2^63*(9*u)-7)

def Door (e : ℕ) : Prop := ∃ p, 0<p ∧ (e=left p ∨ e=right p ∨ e=turn p)
def grade (e : ℕ) := if e%2359296=1482130 then 9*e else 8*e
private theorem gl {p : ℕ} (a : 0<p) : grade (left p)=8*left p := by
  unfold grade left
  rw [ite_eq_right (by omega)]
private theorem gr {p : ℕ} (a : 0<p) : grade (right p)=9*right p := by
  unfold grade right
  rw [ite_eq_left (by omega)]
private theorem gt {p : ℕ} (a : 0<p) : grade (turn p)=8*turn p := by
  unfold grade turn
  rw [ite_eq_right (by omega)]

/-- Project facts used after the cancellation. -/
def Prices (T V : ℕ → ℕ) : Prop :=
  (∀ {P : ℕ → Prop} {p}, Stable P → 0<p → (Q P (turn p) ↔ (P (B (2*p)) ↔ P (A p)))) ∧
  (∀ {p v}, 0<v → Active T (right v) → 0<p → p<threshold v → T (left p)<T (right v)) ∧
  (∀ {x y}, Active V y → Door y → Door x → grade x<grade y → V x<V y)

theorem Prices.third {T V : ℕ → ℕ} (a : Prices T V) :
    ∀ {P : ℕ → Prop} {p}, Stable P → 0<p → (Q P (turn p) ↔ (P (B (2*p)) ↔ P (A p))) :=
  a.1

theorem Prices.earlier {T V : ℕ → ℕ} (a : Prices T V) :
    ∀ {p v}, 0<v → Active T (right v) → 0<p → p<threshold v → T (left p)<T (right v) :=
  a.2.1

theorem Prices.lower {T V : ℕ → ℕ} (a : Prices T V) :
    ∀ {x y}, Active V y → Door y → Door x → grade x<grade y → V x<V y :=
  a.2.2

variable {p u v y : ℕ} {fee : ℕ → ℕ}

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

private theorem large (o : 0<v) : 2*v < threshold v := by
  have e := Nat.mul_le_mul_right v (band v).1
  unfold threshold
  rw [Nat.mul_assoc]
  omega

variable (r : Costs T fee) (q : Prices T V) (s : Secondary V H Door)
    (win : Window T V Door (right v) b (2^40*threshold v)) (o : 0<v)
    (act : Active T (right v)) (bound : V b ≤ V (right v))

include r q win o act in
private theorem funded (i : Stable P) (l : Below T P (right v)) (a : 0<p)
    (k : p<threshold v) : (P (A p) ↔ P 1) ∧ (P (B p) ↔ P 1) := by
  have t := win.low P i l (A p) (by unfold A;omega) (by unfold A;omega)
  exact ⟨t,((r.first i a).mp
    (l _ (by unfold left;omega) (by unfold left;omega) (q.earlier o act a k))).trans t⟩

include r q win o act bound in
private theorem missing (i : Stable P) (l : Below T P (right v))
    (h : Active V c) (f : Door c) (low : V c ≤ V b) (no : ¬Q P c) :
    ∃ u, 0<u ∧ u≤v ∧ c=right u ∧ ¬(P (C u) ↔ P 1) := by
  have g : grade c ≤ grade (right v) := le_of_not_gt fun t =>
    (q.lower h f win.primary.1 t).not_ge (low.trans bound)
  have lim := large o
  rw [gr o] at g
  obtain ⟨p,j,rfl|rfl|rfl⟩ := f
  · rw [gl j] at g
    have k : p<threshold v := by unfold left right at g;omega
    obtain ⟨a,z⟩ := funded r q win o act i l j k
    exact (no ((r.first i j).mpr (z.trans a.symm))).elim
  · rw [gr j] at g
    have k : p≤v := by unfold right at g;omega
    have z := (funded r q win o act i l j (by omega)).2
    exact ⟨p,j,k,rfl,fun a => no ((r.second i j).mpr (a.trans z.symm))⟩
  rw [gt j] at g
  have k : 2*p≤v := by unfold turn right at g;omega
  have a := (funded r q win o act i l j (by omega)).1
  have z := (funded r q win o act i l (show 0<2*p by omega) (by omega)).2
  exact (no ((q.third i j).mpr (z.trans a.symm))).elim

include r q s win o act bound in
/-- A pure primary right block identifies the linked secondary address
as the least actual C index in the same ordinary component. -/
theorem least_right (below : Below T (Same (C v)) (right v))
    (fail : ¬Q (Same (C v)) (right v)) :
    ∃ w, 0<w ∧ w≤v ∧ b=right w ∧ Same (C v) (C w) ∧
      ∀ u, 0<u → Same (C v) (C u) → w≤u := by
  obtain ⟨F,i,l,h,f⟩ := win.witness
  have gd := secondary_door s win
  have miss : ¬Q F b := fun g => f ((win.agreement _ i l h).mpr g)
  obtain ⟨w,a,j,e,_⟩ := missing r q win o act bound i l win.active gd le_rfl miss
  have lim := large o
  have fv : ¬(F (C v) ↔ F 1) :=
    fun z => f ((r.second i o).mpr (z.trans
      (funded r q win o act i l o (by omega)).2.symm))
  have minimum (u : ℕ) (p : 0<u) (k : Same (C v) (C u)) : w≤u := by
    by_contra! low
    have less : V (right u)<V b := by
      apply q.lower win.active gd ⟨u,p,.inr (.inl rfl)⟩
      rw [e,gr p,gr a]
      unfold right
      omega
    have pu := (r.second i p).mp (h _ (by unfold right;omega) (by unfold right;omega) less)
    exact fv ((labels i k).trans (pu.trans (funded r q win o act i l p (by omega)).2))
  refine ⟨w,a,j,e,?_,minimum⟩
  let S := Same (C v)
  have st : Stable S := stable _
  have one : ¬S 1 := fun z => fv (labels i z)
  have earlier : Earlier V Door b S := by
    intro c ac lt door
    by_contra bad
    obtain ⟨u,po,_,eq,k⟩ := missing r q win o act bound st below ac door lt.le bad
    have hl := minimum u po (Classical.byContradiction fun n => k (iff_of_false n one))
    rcases hl.eq_or_lt with rfl|g
    · rw [e,eq] at lt;omega
    have ll : V b < V c := by
      apply q.lower ac door gd
      rw [e,eq,gr a,gr po]
      unfold right
      omega
    exact lt.not_ge ll.le
  have z : ¬Q S b := fun x => fail ((agreement s win st below earlier).mpr x)
  obtain ⟨u,p,_,eq,k⟩ := missing r q win o act bound st below win.active gd le_rfl z
  have same : w=u := by have := e.symm.trans eq; unfold right at this;omega
  subst u
  by_contra no
  exact k (iff_of_false no one)

#print axioms correction
#print axioms secondary_door
#print axioms lift
#print axioms agreement
#print axioms transfer
#print axioms least_right
end CollatzConjecture.PairedPeel
