import Collatz.Community.Ledger.ShortcutBasics

/-!
# S46. Erasing the order from the affordable-contact test

The price parameter is the STRICT threshold on the right, instantiated
by 4608 * PowerTradedPrice.factor v * v. No rank or trit rule occurs
in the conclusion. All meetings are between ordinary shortcut orbits.
-/
namespace CollatzConjecture.PairedOrbitCover

abbrev A (p : ℕ) := 2^40*p-1
abbrev B (p : ℕ) := 2^63*p-5
abbrev C (p : ℕ) := 2^67*p-17
abbrev Stable (P : ℕ → Prop) := ∀ n, P n ↔ P (shortcutStep n)
def Same (x y : ℕ) := ∃ i j : ℕ, shortcutStep^[i] x = shortcutStep^[j] y
def Prefix (P : ℕ → Prop) (q : ℕ) :=
  ∀ p, 0<p → p<q → (P (B p) ↔ P (A p))

/-- A finite bound is enough. Its growth rate is irrelevant. -/
def FinitePrice := ∀ n, 0<n → ∃ l, ∀ P, Stable P → Prefix P l → (P n ↔ P 1)

/-- A separator is needed only when a prefix admits a first failure.
    The separator may be different from the original label. -/
def Pins := ∀ q, 0<q → ∀ P, Stable P → Prefix P q → ¬(P (B q) ↔ P (A q)) →
    ∃ S, Stable S ∧ Prefix S q ∧ ¬S (B q) ∧ ∀ n, 0<n → n<2^40*q → S n

def Right (t : ℕ → ℕ) := ∀ v, 0<v → ∀ P, Stable P → Prefix P (t v) →
    (P (C v) ↔ P (B v))

def Sharp := ∀ q, 0<q → ∀ P, Stable P → Prefix P q →
    ∀ n, 0<n → n<2^40*q → (P n ↔ P 1)

def Hit (x q : ℕ) := Same x 1 ∨ ∃ p, 0<p ∧ p<q ∧ Same x (B p)
def Covers (t : ℕ → ℕ) :=
    (∀ n, 0<n → Hit n (n/2^40+1)) ∧ (∀ v, 0<v → Hit (C v) (t v))

/-- At a retained site use n = m, P = Tree and t v = 4608 * factor v * v.
    The same index works for every failed right comparison. -/
def Ticket (t : ℕ → ℕ) := ∀ P, Stable P → P 1 → ∀ n, 0<n → ¬P n →
    ∃ p, 0<p ∧ 2^40*p ≤ n ∧ ¬P (B p) ∧
      ∀ v, 0<v → ¬(P (C v) ↔ P (B v)) → p<t v

variable {P S : ℕ → Prop} {q n x y : ℕ} {t : ℕ → ℕ}

private theorem prefix_more (a : Prefix P q) (e : P (B q) ↔ P (A q)) :
    Prefix P (q+1) := by
  intro p po l
  by_cases h : p=q
  · exact h.symm ▸ e
  exact a p po (by omega)

/-- Transport a distinction across the next left comparison. Pointwise
    equivalence cancels two simultaneous flips. -/
private theorem extend_one (pins : Pins) (pos : 0<q) (i : Stable P)
    (a : Prefix P q) (p : 0<n) (l : n<2^40*q) :
    ∃ R, Stable R ∧ Prefix R (q+1) ∧ (R n ↔ P n) ∧ (R 1 ↔ P 1) := by
  by_cases h : P (B q) ↔ P (A q)
  · exact ⟨P,i,prefix_more a h,Iff.rfl,Iff.rfl⟩
  obtain ⟨S,j,b,miss,low⟩ := pins q pos P i a h
  let R := fun x => (P x ↔ S x)
  have k : Stable R := fun x => iff_congr (i x) (j x)
  have old : Prefix R q := fun r u v => iff_congr (a r u v) (b r u v)
  have sa := low (A q) (by unfold A; omega) (by unfold A; omega)
  have now : R (B q) ↔ R (A q) := by
    unfold R
    constructor
    · intro e
      have m : ¬P (B q) := fun z => miss (e.mp z)
      exact iff_of_true (Classical.byContradiction fun na => h (iff_of_false m na)) sa
    · intro e
      have m : ¬P (B q) := fun z => h (iff_of_true z (e.mpr sa))
      exact iff_of_false m miss
  have keep (z : ℕ) (w : S z) : R z ↔ P z := ⟨fun e => e.mpr w,fun g => iff_of_true g w⟩
  exact ⟨R,k,prefix_more old now,keep n (low n p l),keep 1 (low 1 (by omega) (by omega))⟩

theorem sharpen (fin : FinitePrice) (pins : Pins) : Sharp := by
  intro q o P i a n p l
  obtain ⟨k,b⟩ := fin n p
  suffices ∀ r : ℕ, ∃ R, Stable R ∧ Prefix R (q+r) ∧ (R n ↔ P n) ∧ (R 1 ↔ P 1) by
    obtain ⟨R,j,f,g,h⟩ := this k
    exact g.symm.trans ((b R j (fun x u v => f x u (by omega))).trans h)
  intro r
  induction r with
  | zero => exact ⟨P,i,a,Iff.rfl,Iff.rfl⟩
  | succ r ih =>
    obtain ⟨R,j,b,g,h⟩ := ih
    obtain ⟨L,u,v,c,d⟩ := extend_one pins (by omega : 0<q+r) j b p (by omega)
    exact ⟨L,u,v,c.trans g,d.trans h⟩

private theorem stable_same (y : ℕ) : Stable (fun x => Same x y) := by
  intro x
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨i,j+1,by rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',
      e,Function.iterate_succ_apply']⟩
  rintro ⟨i,j,e⟩
  exact ⟨i+1,j,by rw [Function.iterate_succ_apply,e]⟩

private theorem stable_hit (q : ℕ) : Stable (fun n => Hit n q) := by
  intro x
  constructor
  · rintro (u|⟨p,a,b,h⟩)
    · exact .inl ((stable_same 1 x).mp u)
    exact .inr ⟨p,a,b,(stable_same (B p) x).mp h⟩
  rintro (u|⟨p,a,b,h⟩)
  · exact .inl ((stable_same 1 x).mpr u)
  exact .inr ⟨p,a,b,(stable_same (B p) x).mpr h⟩

private theorem same_self (x : ℕ) : Same x x := ⟨0,0,rfl⟩

private theorem hit_prefix (sharp : Sharp) (q : ℕ) : Prefix (fun n => Hit n q) q := by
  suffices ∀ k : ℕ, k ≤ q → Prefix (fun n => Hit n q) k from this q le_rfl
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro l
    have a := ih (by omega)
    apply prefix_more a
    by_cases z : 0<k
    · have v := sharp k z _ (stable_hit q) a (A k) (by unfold A; omega) (by unfold A; omega)
      exact iff_of_true (.inr ⟨k,z,l,same_self _⟩) (v.mpr (.inl (same_self _)))
    have : k=0 := by omega
    subst k
    exact Iff.rfl

theorem cover_of_sharp (sharp : Sharp) (right : Right t) (wide : ∀ v, 0<v → v<t v) :
    Covers t := by
  constructor
  · intro n h
    have e := sharp (n/2^40+1) (by omega) _ (stable_hit _) (hit_prefix sharp _) n h (by omega)
    exact e.mpr (.inl (same_self _))
  intro v p
  exact (right v p _ (stable_hit _) (hit_prefix sharp _)).mpr
    (.inr ⟨v,p,wide v p,same_self _⟩)

private theorem miss_hit (i : Stable P) (one : P 1) (h : ¬P n) (a : Hit n q) :
    ∃ p, 0<p ∧ p<q ∧ ¬P (B p) := by
  rcases a with ⟨_,_,e⟩|⟨p,o,l,_,_,e⟩
  · exact (h ((invariantLabel_of_meet i e).mpr one)).elim
  exact ⟨p,o,l,fun g => h ((invariantLabel_of_meet i e).mpr g)⟩

/-- The two ordinary hits may be different. Minimize ONCE among all
    missing B's and both bounds are inherited by that one index. -/
theorem ticket_of_cover (cover : Covers t) (wide : ∀ v, 0<v → v<t v) : Ticket t := by
  classical
  intro P i one n o h
  obtain ⟨k,p,l,b⟩ := miss_hit i one h (cover.1 n o)
  have ex : ∃ p, 0<p ∧ ¬P (B p) := ⟨k,p,b⟩
  obtain ⟨po,miss⟩ := Nat.find_spec ex
  have ub := Nat.find_min' ex (m:=k) ⟨p,b⟩
  refine ⟨Nat.find ex,po,by omega,miss,?_⟩
  intro v a d
  by_cases bv : P (B v)
  · have cv : ¬P (C v) := fun z => d (iff_of_true z bv)
    obtain ⟨r,u,l,f⟩ := miss_hit i one cv (cover.2 v a)
    exact lt_of_le_of_lt (Nat.find_min' ex (m:=r) ⟨u,f⟩) l
  exact lt_of_le_of_lt (Nat.find_min' ex (m:=v) ⟨a,bv⟩) (wide v a)

private theorem sharp_one (ticket : Ticket t) (i : Stable P) (one : P 1) (a : Prefix P q)
    (o : 0<n) (l : n<2^40*q) : P n := by
  classical
  by_contra h
  have ex : ∃ m, 0 < m ∧ ¬P m := ⟨n,o,h⟩
  obtain ⟨p,b⟩ := Nat.find_spec ex
  have u := Nat.find_min' ex (m:=n) ⟨o,h⟩
  obtain ⟨r,g,s,f,_⟩ := ticket P i one _ p b
  have z : ¬P (A r) := fun e => f ((a r g (by omega)).mpr e)
  have w := Nat.find_min' ex (m:=A r) ⟨by unfold A; omega,z⟩
  unfold A at w
  omega

theorem sharp_of_ticket (ticket : Ticket t) : Sharp := by
  intro q _ P i a n o l
  by_cases h : P 1
  · exact iff_of_true (sharp_one ticket i h a o l) h
  have j : Stable (fun x => ¬P x) := fun x => not_congr (i x)
  have b : Prefix (fun x => ¬P x) q := fun v p r => not_congr (a v p r)
  exact iff_of_false (sharp_one ticket j h b o l) h

theorem right_of_ticket (ticket : Ticket t) : Right t := by
  intro v p P i a
  by_contra d
  have o : 0<C v := by unfold C; omega
  have u : 0<B v := by unfold B; omega
  have aux (R : ℕ → Prop) (j : Stable R) (b : Prefix R (t v))
      (one : R 1) (diff : ¬(R (C v) ↔ R (B v))) : False := by
    have ex : ∃ n, 0<n ∧ ¬R n := by
      by_cases z : R (C v)
      · exact ⟨_,u,fun e => diff (iff_of_true z e)⟩
      exact ⟨_,o,z⟩
    obtain ⟨n,r,h⟩ := ex
    obtain ⟨k,po,_,f,g⟩ := ticket R j one n r h
    have l := g v p diff
    exact f ((b k po l).mpr (sharp_one ticket j one b
      (by unfold A; omega) (by unfold A; omega)))
  by_cases h : P 1
  · exact aux P i a h d
  apply aux (fun x => ¬P x) (fun x => not_congr (i x))
    (fun r z w => not_congr (a r z w)) h
  intro e
  apply d
  exact ⟨fun y => Classical.byContradiction fun z => e.mpr z y,
    fun y => Classical.byContradiction fun z => e.mp z y⟩

theorem sharp_iff_cover (wide : ∀ v, 0<v → v<t v) :
    (Sharp ∧ Right t) ↔ Covers t := by
  refine ⟨fun h => cover_of_sharp h.1 h.2 wide,fun h => ?_⟩
  have e := ticket_of_cover h wide
  exact ⟨sharp_of_ticket e,right_of_ticket e⟩

/-- The required finite-price bound may be arbitrarily large. -/
theorem cover_iff_pins (wide : ∀ v, 0<v → v<t v) :
    Covers t ↔ (FinitePrice ∧ Pins ∧ Right t) := by
  refine ⟨fun h => ?_,fun h => cover_of_sharp (sharpen h.1 h.2.1) h.2.2 wide⟩
  obtain ⟨s,r⟩ := (sharp_iff_cover wide).mpr h
  refine ⟨fun n p => ⟨n,fun P i a => s n p P i a n p (by omega)⟩,?_,r⟩
  intro q o P i a h
  have z := s q o P i a (A q) (by unfold A; omega) (by unfold A; omega)
  by_cases one : P 1
  · exact ⟨P,i,a,fun b => h (iff_of_true b (z.mpr one)),fun n p l => (s q o P i a n p l).mpr one⟩
  exact ⟨(fun y => ¬P y),(fun y => not_congr (i y)),
    (fun x u v => not_congr (a x u v)),fun b => h (iff_of_false b (fun e => one (z.mp e))),
    fun n p l y => one ((s q o P i a n p l).mp y)⟩

/-- After the cover, failure at q is precisely the appearance of a new
    ordinary orbit class. No directed rules or rank predicates occur. -/
theorem first_failure (sharp : Sharp) (o : 0<q) :
    (∃ P, Stable P ∧ Prefix P q ∧ ¬(P (B q) ↔ P (A q))) ↔ ¬Hit (B q) q := by
  constructor
  · rintro ⟨P,i,a,h⟩ reach
    have eq (p : ℕ) (u : 0<p) (l : p≤q) : P (A p) ↔ P 1 :=
      sharp q o P i a _ (by unfold A; omega) (by unfold A; omega)
    apply h
    apply Iff.trans _ (eq q o le_rfl).symm
    rcases reach with ⟨_,_,e⟩|⟨p,u,l,_,_,e⟩
    · exact invariantLabel_of_meet i e
    exact (invariantLabel_of_meet i e).trans ((a p u l).trans (eq p u (by omega)))
  intro no
  have a := hit_prefix sharp q
  refine ⟨_,stable_hit q,a,fun h => no (h.mpr ?_)⟩
  exact (sharp q o _ (stable_hit q) a (A q) (by unfold A; omega)
    (by unfold A; omega)).mpr (.inl (same_self _))

#print axioms first_failure
#print axioms sharpen
#print axioms cover_of_sharp
#print axioms ticket_of_cover
#print axioms sharp_of_ticket
#print axioms right_of_ticket
#print axioms sharp_iff_cover
#print axioms cover_iff_pins
end CollatzConjecture.PairedOrbitCover
