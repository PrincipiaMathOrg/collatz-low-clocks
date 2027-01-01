import Collatz.Ledger.HLAffineOpening

/-!
# A price at any admissible visitor opening

The two gap streams have no prescribed upper bound. The slopes
need not take finitely many values. The start price includes every
earlier letter of the true orbit.
-/

namespace CollatzConjecture.HLAffineOpening

open HLScopeFilter HLPriority HLGridBound HLScopeScore HLScopeLagScore

variable {e f x m y : Seq} {z : ℕ → ℤ} {i j k r s M q C : ℕ}

structure Track (x e f m : Seq) (z : ℕ → ℤ) (M C : ℕ) : Prop extends Shadow M f z where
  slope : ∀ i, 0 < m i
  clock : ∀ i, 2^f i*m (i+1)=2^e i*m i
  cap : ∀ i, z i ≤ (m i:ℤ)*(x i+C)
  later : Eventually z

theorem Track.times (a : Track x e f m z M C) (i j : ℕ) :
    (2:ℕ)^date (drop f i) j*m (i+j)*2^date e i=2^date e (i+j)*m i := by
  induction j with
  | zero => simp [date,mul_comm]
  | succ j ih =>
    rw [←Nat.add_assoc i j,date,date,pow_add,pow_add,drop,
      mul_assoc _ (2^f (i+j)),a.clock]
    linear_combination 2^e (i+j)*ih

theorem Track.cost (a : Track x e f m z M C) (hx : Marks x e)
    (hy : Marks y (drop f i)) (g : ∀ j, (M:ℤ)*y j=z (i+j)) :
    Cofinal (x 0) (y 0) (3^i*m i/(2^date e i*M):ℝ) C := by
  intro n
  have mp := a.positive
  have h := a.slope (i+n)
  refine ⟨date e (i+n),date (drop f i) n, (Nat.le_add_left n i).trans (hx.inc.id_le _),
    hy.inc.id_le n,m (i+n)/M,by positivity,?_,?_⟩
  · rw [pull,pull,count_date hx,count_date hy,pow_add 3 i n]
    have t : (2:ℝ)^date (drop f i) n*m (i+n)*2^date e i=2^date e (i+n)*m i := by
      exact_mod_cast a.times i n
    field_simp
    linear_combination t
  rw [hy.hit,hx.hit,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  have b := a.cap (i+n)
  rw [← g] at b
  exact_mod_cast b

theorem Track.compare (a : Track x e f m z M C)
    (hx : Marks x e) (h : HasUnboundedOrbit (x 0))
    (oq : Odd q) (d : M=2^r*(q*3^s)) (u : (q:ℤ) ∣ z 0) (l : s ≤ i) :
    ∃ y, Marks y (drop f i) ∧ (∀ j, (M:ℤ)*y j=z (i+j)) ∧ HasUnboundedOrbit (y 0) ∧
      shortcutLimitScore (y 0) ≤ (3^i*m i/(2^date e i*M):ℝ)*shortcutLimitScore (x 0) := by
  obtain ⟨y,hy,t⟩ := a.toShadow.opening oq d u a.later l
  refine ⟨y,hy,t,(a.cost hx hy t).transfer (HLScopeCommon.pos_shift hx 0) h
    (HLScopeCommon.pos_shift hy 0) (by positivity) (by positivity)⟩

#print axioms Track.times
#print axioms Track.cost
#print axioms Track.compare

open Function

theorem advance {y : ℕ} (hy : HasUnboundedOrbit y) (j : ℕ) :
    HasUnboundedOrbit (shortcutStep^[j] y) := by
  apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr
  intro hb
  exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp hy)
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint
      (show shortcutStep^[0] (shortcutStep^[j] y) = shortcutStep^[j] y from rfl)).mp hb)

theorem positive {y : ℕ} (hy : 0<y) (j : ℕ) : 0<shortcutStep^[j] y := by
  obtain ⟨i,t⟩ := exists_collatzIterate_eq_shortcutIterate j y
  exact t ▸ iterate_collatzStep_pos hy i

#print axioms advance
#print axioms positive

theorem Track.prefix {n t : ℕ} (a : Track x e f m z M C) (hx : Marks x e)
    (hp : 0<n) (hu : HasUnboundedOrbit n) (atx : x 0=shortcutStep^[t] n)
    (oq : Odd q) (d : M=2^r*(q*3^s)) (u : (q:ℤ) ∣ z 0) (l : s ≤ i) :
    ∃ y, Marks y (drop f i) ∧ (∀ j, (M:ℤ)*y j=z (i+j)) ∧ HasUnboundedOrbit (y 0) ∧
      ∀ k, shortcutLimitScore (shortcutStep^[k] (y 0)) ≤
      (3^(shortcutOddCount t n+i+shortcutOddCount k (y 0))*m i/
        (2^(t+date e i+k)*M):ℝ)*shortcutLimitScore n := by
  have v : HasUnboundedOrbit (x 0) := by rw [atx]; exact advance hu t
  obtain ⟨y,p,b,c,h⟩ := a.compare hx v oq d u l
  refine ⟨y,p,b,c,fun k => ?_⟩
  rw [atx,shortcutLimitScore_iterate_eq_gain_mul hp hu] at h
  rw [shortcutLimitScore_iterate_eq_gain_mul (HLScopeCommon.pos_shift p 0) c]
  apply (mul_le_mul_of_nonneg_left h (by positivity :
    (0:ℝ) ≤ 3^shortcutOddCount k (y 0)/2^k)).trans
  apply le_of_eq
  rw [pow_add 3,pow_add 3,pow_add 2,pow_add 2]
  ring

theorem Track.obstruction {n t : ℕ} (a : Track x e f m z M C) (hx : Marks x e)
    (hn : Least n) (atx : x 0=shortcutStep^[t] n)
    (oq : Odd q) (d : M=2^r*(q*3^s)) (u : (q:ℤ) ∣ z 0) (l : s ≤ i) :
    ∃ y, Marks y (drop f i) ∧ (∀ j, (M:ℤ)*y j=z (i+j)) ∧ HasUnboundedOrbit (y 0) ∧
      ∀ k, 2^(t+date e i+k)*M ≤ 3^(shortcutOddCount t n+i+shortcutOddCount k (y 0))*m i := by
  obtain ⟨y,h,p,b,c⟩ := a.prefix hx hn.pos hn.escapes atx oq d u l
  refine ⟨y,h,p,b,fun k => ?_⟩
  have t₀ := (hn.minimal _ (positive (HLScopeCommon.pos_shift h 0) k)
    (advance b k)).trans (c k)
  have mp := a.positive
  have r₀ := le_of_mul_le_mul_right (le_trans (one_mul _).le t₀) hn.score_pos
  rw [le_div_iff₀ (by positivity),one_mul] at r₀
  exact_mod_cast r₀

#print axioms Track.prefix
#print axioms Track.obstruction

open HLRestartMachine

theorem machine {Q : Type} [Finite Q] {T : Machine Q} {p : ℕ → Q}
    (h : Valid T k) (v : Run T p e f) (mp : 0<T.denom)
    (hx : Marks x e) (hu : HasUnboundedOrbit (x 0)) :
    ∃ C, Track x e f (fun i => T.slope (p i)) (raw T p x) T.denom C := by
  obtain ⟨B,b⟩ := (Set.finite_range (fun u => (T.shift u).natAbs)).bddAbove
  refine ⟨B,⟨⟨mp,fun i => ((h _).2 _ (v i)).2.1,h.identity v hx⟩,
    fun i => (h _).1,fun i => (((h _).2 _ (v i)).2.2.1).trans (Nat.mul_comm _ _),?_,h.eventual p hx hu⟩⟩
  intro i
  have u : (T.shift (p i)).natAbs ≤ B := b ⟨p i,rfl⟩
  have m : (B:ℤ) ≤ (T.slope (p i):ℤ)*B :=
    by exact_mod_cast Nat.le_mul_of_pos_left B (h (p i)).1
  unfold raw
  rw [mul_add]
  omega

#print axioms machine

end CollatzConjecture.HLAffineOpening
