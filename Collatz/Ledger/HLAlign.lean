import Collatz.Ledger.HLScaleWords

/-!
# An intrinsic packet width

A width is aligned if all sufficiently large pauses are in the same
residue class. The threshold and phase may depend on the width.
Polarizing by an intrinsic common multiple permits every aligned
width to be used at the same minimum.
-/

namespace CollatzConjecture.HLAlign

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLScaleCut HLScaleWords

variable {x e f w : Seq} {k d B C L a b : ℕ}

/-- A convenient formulation with ordered pairs, using only their distance. -/
def Aligned (e : Seq) (k : ℕ) : Prop :=
  0<k ∧ ∃ B, ∀ i j, B < e i → B < e (i+j) → k ∣ j

def Common (e : Seq) (d : ℕ) : Prop :=
  0<d ∧ ∀ k, Aligned e k → k ∣ d

def TallPairs (e : Seq) (d : ℕ) : Prop :=
  0<d ∧ ∀ B, ∃ i, B < e i ∧ B < e (i+d)

theorem TallPairs.common (h : TallPairs e d) : Common e d := by
  refine ⟨h.1,?_⟩
  rintro k ⟨_,B,u⟩
  obtain ⟨i,v,w⟩ := h.2 B
  exact u i d v w

theorem Aligned.tail (h : Aligned e k) (n : ℕ) : Aligned (drop e n) k := by
  obtain ⟨p,B,v⟩ := h
  refine ⟨p,B,fun i j u t => v (n+i) j u ?_⟩
  rw [Nat.add_assoc]
  exact t

theorem Aligned.pre (h : Aligned (drop e n) k) : Aligned e k := by
  induction n with
  | zero => rwa [show drop e 0=e by funext j; simp [drop]] at h
  | succ n ih =>
    obtain ⟨p,B,v⟩ := h
    apply ih
    refine ⟨p,max B (e n),?_⟩
    intro i j u t
    simp only [drop] at u t v
    rcases i with _|i
    · simp at u
    rw [show n+(i+1)=n+1+i by omega] at u
    rw [show n+(i+1+j)=n+1+(i+j) by omega] at t
    exact v i j (by omega) (by omega)

def Dominated (f e : Seq) : Prop :=
  ∀ B, ∃ C, ∀ i, C<f i → B<e i

theorem Aligned.of_dom (h : Aligned e k) (v : Dominated f e) : Aligned f k := by
  obtain ⟨p,B,u⟩ := h
  obtain ⟨C,w⟩ := v B
  exact ⟨p,C,fun i j z t => u i j (w i z) (w (i+j) t)⟩

theorem Aligned.ends (p : 0<k) (h : ∀ i, B<e i → k ∣ i+1) : Aligned e k := by
  refine ⟨p,B,fun i j u t => ?_⟩
  have v := h (i+j) t
  rw [show i+j+1=i+1+j by omega] at v
  exact (Nat.dvd_add_right (h i u)).mp v

noncomputable def pick (L : ℕ) (e : Seq) : ℕ := by
  classical
  exact if h : ∃ d, Common e d then Nat.find h else L

theorem pick_pos (e : Seq) (l : 0<L) : 0<pick L e := by
  classical
  unfold pick
  split
  · rename_i h
    exact (Nat.find_spec h).1
  exact l

theorem pick_eq (L : ℕ) (h : ∀ k, Aligned e k ↔ Aligned f k) :
    pick L e = pick L f := by
  classical
  have eq : Common e=Common f := by
    funext n
    apply propext
    simp only [Common,h]
  unfold pick
  rw [eq]

theorem pick_mul (L : ℕ) (h : ∃ d, Common e d) (v : Aligned e k) :
    k ∣ pick L e := by
  classical
  unfold pick
  rw [dite_eq_left h]
  exact (Nat.find_spec h).2 k v

noncomputable def rule (L : ℕ) : Rule where
  width := pick L
  tail _ n := pick_eq _ (fun _ => ⟨fun v => v.pre,fun v => v.tail n⟩)

theorem width_eq (L : ℕ) (a : Dominated f e) (b : Dominated e f) :
    (rule L).width f=(rule L).width e :=
  pick_eq L (fun _ => ⟨fun v => v.of_dom b,fun v => v.of_dom a⟩)

#print axioms TallPairs.common
#print axioms pick_mul
#print axioms width_eq

theorem before_le (n : ℕ) (q : ∀ i, C < f i → k ∣ i+1)
    (j : ℕ) (t : j<k) : date (drop f (k*n)) j ≤ j*C := by
  induction j with
  | zero => simp [date]
  | succ j ih =>
    rw [date,Nat.succ_mul]
    refine Nat.add_le_add (ih (by omega)) ?_
    change f (k*n+j) ≤ C
    by_contra! h
    have r := q _ h
    rw [Nat.add_assoc] at r
    have d := (Nat.dvd_add_right (dvd_mul_right k n)).mp r
    exact (not_le_of_gt t) (Nat.le_of_dvd (by omega) d)

theorem entry_le (f : Seq) {j : ℕ} (v : j<k) : f j ≤ date f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [date]
    by_cases t : j=k
    · subst j
      omega
    exact (ih (by omega)).trans (Nat.le_add_right _ _)

/-- Even the alignment of the input follows from the output, since
the increase of the last gap cannot conceal long interior gaps. -/
theorem matched (p : 0<k) (v : Blocks e f a b k) (lt : b<a)
    (q : ∀ i, C < f i → k ∣ i+1) :
    Aligned e k ∧ Dominated f e ∧ Dominated e f := by
  rcases k with _|k
  · omega
  have t (i : ℕ) :
      (k*C+2*(k+1) < e i → k+1 ∣ i+1) ∧
      f i ≤ e i+C+2*(k+1) ∧ e i ≤ f i+k*C+2*(k+1) := by
    let n := i/(k+1)
    let j := i%(k+1)
    have d : i=(k+1)*n+j := by
      unfold n j
      rw [Nat.add_comm, Nat.mod_add_div]
    have m : j<k+1 := Nat.mod_lt i p
    have r := (v n).time
    rw [date,date] at r
    have w := (v n).last_le lt
    have l := before_le n q k (Nat.lt_succ_self k)
    have o := Nat.zero_le (date (drop e ((k+1)*n)) k)
    rw [d]
    by_cases g : j=k
    · rw [g]
      change (_ → k+1 ∣ (k+1)*n+k+1) ∧
        drop f ((k+1)*n) k ≤ drop e ((k+1)*n) k+C+2*(k+1) ∧
        drop e ((k+1)*n) k ≤ drop f ((k+1)*n) k+k*C+2*(k+1)
      exact ⟨fun _ => ⟨n+1, by rw [Nat.mul_succ,Nat.add_assoc]⟩,by omega,by omega⟩
    have z := entry_le (drop e ((k+1)*n)) (show j<k by omega)
    have y : drop f ((k+1)*n) j ≤ C := by
      by_contra! h
      have a := q ((k+1)*n+j) h
      rw [Nat.add_assoc] at a
      have b := (Nat.dvd_add_right (dvd_mul_right (k+1) n)).mp a
      have := Nat.le_of_dvd (by omega : 0<j+1) b
      omega
    change (k*C+2*(k+1) < drop e ((k+1)*n) j → _) ∧
      drop f ((k+1)*n) j ≤ drop e ((k+1)*n) j+C+2*(k+1) ∧
      drop e ((k+1)*n) j ≤ drop f ((k+1)*n) j+k*C+2*(k+1)
    exact ⟨by intro; omega,by omega,by omega⟩
  exact ⟨Aligned.ends p (fun i => (t i).1),
    fun B => ⟨B+C+2*(k+1), fun i m => by have := (t i).2.1; omega⟩,
    fun B => ⟨B+k*C+2*(k+1),fun i m => by have := (t i).2.2; omega⟩⟩

#print axioms matched

/-- Any positive fallback works. If a common multiple exists the width k
can be chosen after the witness, without a bound given beforehand. -/
theorem exclude_all (h : Extreme (rule L) e) (l : 0<L)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (un : ¬Bounded e)
    (p : ∀ i, 0<f i) (odd : b.Coprime 2) (lt : b<a) (enter : b ∣ a*x 0)
    (v : Blocks e f a b k) (w : 0<k) (q : ∀ i, C < f i → k ∣ i+1)
    (domain : (∃ d, Common e d) ∨ k ∣ L) : False := by
  classical
  obtain ⟨j,m,n⟩ := matched w v lt q
  refine no_blocks h hx u un p odd lt enter v (width_eq L m n) (pick_pos e l)
    ?_ ⟨C,q⟩
  change k ∣ pick L e
  by_cases t : ∃ d, Common e d
  · exact pick_mul L t j
  unfold pick
  rw [dite_eq_right t]
  exact domain.resolve_left t

theorem isolated (h : Extreme (rule L) e) (l : 0<L)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (un : ¬Bounded e)
    (p : ∀ i, 0<f i) (odd : b.Coprime 2) (lt : b<a) (enter : b ∣ a*x 0)
    (v : Blocks e f a b k) (w : 0<k) (q : ∀ i, C < f i → k ∣ i+1)
    (d : ℕ) : ¬TallPairs e d :=
  fun t => exclude_all h l hx u un p odd lt enter v w q (Or.inl ⟨d,t.common⟩)

/-- The statement for paired dictionaries with arbitrary unbounded pauses. -/
theorem arbitrary {ι : Type*} {A B : ι → Seq} {s : ℕ → ι}
    (h : Extreme (rule L) (word k A s w)) (l : 0<L)
    (hx : Marks x (word k A s w)) (u : HasUnboundedOrbit (x 0))
    (un : ¬Bounded w) (odd : b.Coprime 2) (lt : b<a) (enter : b ∣ a*x 0)
    (g : Good A B a b k C) (r : 0<k)
    (domain : (∃ d, Common (word k A s w) d) ∨ k ∣ L) : False := by
  refine exclude_all h l hx u (large un r) ?_ odd lt enter (g.blocks r) r
    (ends r (fun t j => ((g t).1 j).2)) domain
  intro i
  exact Nat.add_pos_left (((g (s (i/k))).1 ⟨i%k,Nat.mod_lt i r⟩).1) _

#print axioms exclude_all
#print axioms isolated
#print axioms arbitrary

end CollatzConjecture.HLAlign
