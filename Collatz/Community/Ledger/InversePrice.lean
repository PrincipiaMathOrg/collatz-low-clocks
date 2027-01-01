import Collatz.Reduction
import Collatz.Ledger.OddUnitParents

/-!
# An inverse price test with one bounded companion

We work at actual odd inputs prime to three. All requirements for a
window of size B use integers through 22*B. The second parent uses at
most six halvings and is checked at the actual target.
-/

namespace CollatzConjecture.InversePrice
open Function Finset
set_option maxHeartbeats 1200000

def Eligible (x : ℕ) : Prop := 1 < x ∧ Odd x ∧ ¬3 ∣ x

def Edge (x y : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ 3*x+1 = 2^k * y

def Short (x y : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ k ≤ 6 ∧ 3*x+1 = 2^k * y

def Arrives (x y : ℕ) : Prop := ∃ i, collatzStep^[i] x = y

def Fails (x : ℕ) : Prop := ¬Arrives x 1

structure Pay (B : ℕ) (V : ℕ → ℝ) : Prop where
  lower : ∀ z, Eligible z → z ≤ 22*B → 1/(z:ℝ) ≤ V z
  pair : ∀ x y z, Eligible x → Eligible y → Eligible z → x ≤ B → y ≤ B →
    x ≠ z → Edge x y → Short z y → V x + V z ≤ V y + 3/(64*(y:ℝ))

structure Window (N B : ℕ) (V : ℕ → ℝ) (a : ℝ) : Prop extends Pay B V where
  size : N ≤ B
  early : ∀ x, Eligible x → x ≤ N → a < V x
  last : ∀ x y, Eligible x → Eligible y → x ≤ B → B < y → Edge x y → V x ≤ a

private theorem splitOdd (x : ℕ) (hx : 0 < x) :
    ∃ k y : ℕ, Odd y ∧ x = 2^k * y := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases o : Odd x
    · exact ⟨0,x,o,by simp⟩
    have h := Nat.even_iff.mp (Nat.not_odd_iff_even.mp o)
    obtain ⟨k,y,hy,e⟩ := ih (x/2) (by omega) (by omega)
    refine ⟨k+1,y,hy,?_⟩
    rw [pow_succ', mul_assoc, ← e]
    omega

private theorem trans {x y z} (h : Arrives x y) (k : Arrives y z) : Arrives x z := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  exact ⟨j+i, by rw [iterate_add_apply,hi,hj]⟩

private theorem move {x y} (hx : Odd x) (h : Edge x y) : Arrives x y := by
  obtain ⟨k,_,e⟩ := h
  exact ⟨k+1,iterate_collatzStep_of_odd_affine (Nat.not_even_iff_odd.mpr hx) e⟩

private theorem advance {x : ℕ} (hx : Odd x) (bad : Fails x) :
    ∃ y : ℕ, Eligible y ∧ Edge x y ∧ Fails y := by
  obtain ⟨k,y,hy,e⟩ := splitOdd (3*x+1) (by omega)
  have hk : 0 < k := by
    by_contra! h
    rw [show k=0 by omega, pow_zero, one_mul] at e
    have := Nat.odd_iff.mp hx
    have := Nat.odd_iff.mp hy
    omega
  have edge : Edge x y := ⟨k,hk,e⟩
  have fail : Fails y := fun h => bad (trans (move hx edge) h)
  have ne : y ≠ 1 := fun h => fail ⟨0,h⟩
  have unit : ¬3 ∣ y := by
    intro h
    have q : 3 ∣ 2^k*y := dvd_mul_of_dvd_right h _
    rw [← e] at q
    omega
  have := hy.pos
  exact ⟨y,⟨by omega,hy,unit⟩,edge,fail⟩

theorem companion {x y : ℕ} (hy : Eligible y) :
    ∃ z : ℕ, Eligible z ∧ x ≠ z ∧ Short z y ∧ 3*z < 64*y := by
  obtain ⟨i,j,u,v,hi,hij,hj,huv,ou,ov,mu,mv,eu,ev⟩ :=
    exists_two_odd_unit_parents hy.2.1 hy.2.2
  have take (z k : ℕ) (hk : 0 < k) (hk' : k ≤ 6) (o : Odd z)
      (m : ¬3 ∣ z) (e : 3*z+1 = 2^k*y) (ne : x ≠ z) :
      Eligible z ∧ x ≠ z ∧ Short z y ∧ 3*z < 64*y := by
    have l := Nat.mul_le_mul_right y
      (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    have r := Nat.mul_le_mul_right y
      (Nat.pow_le_pow_right (by decide : 0 < 2) hk')
    have y3 := Nat.odd_iff.mp hy.2.1
    have := hy.1
    norm_num at l r
    exact ⟨⟨by omega,o,m⟩,ne,⟨k,hk,hk',e⟩,by omega⟩
  by_cases h : x = u
  · exact ⟨v,take v j (by omega) hj ov mv ev (by omega)⟩
  · exact ⟨u,take u i hi (by omega) ou mu eu h⟩

theorem rise {B : ℕ} {V : ℕ → ℝ} (h : Pay B V) {x y : ℕ} (hx : Eligible x)
    (hy : Eligible y) (lx : x ≤ B) (ly : y ≤ B) (e : Edge x y) : V x < V y := by
  obtain ⟨z,hz,ne,sh,lt⟩ := companion (x:=x) hy
  have sz := hz.1
  have sy := hy.1
  have hp : 3/(64*(y:ℝ)) < 1/(z:ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast lt
  exact lt_of_not_ge fun bad => by
    have pay := h.pair x y z hx hy hz lx ly ne e sh
    have floor := h.lower z hz (by omega)
    linarith only [floor,hp,pay,bad]

theorem window {N B : ℕ} {V : ℕ → ℝ} {a : ℝ} (w : Window N B V a) :
    ∀ x, Eligible x → x ≤ N → Arrives x 1 := by
  classical
  intro z hz hle
  by_contra bad
  let A := (range (B+1)).filter (fun x => Eligible x ∧ Fails x)
  have mem : z ∈ A := mem_filter.mpr
    ⟨mem_range.mpr (by have := w.size; omega),hz,bad⟩
  obtain ⟨x,hx,mx⟩ := Finset.exists_max_image A V ⟨z,mem⟩
  have hx' := mem_filter.mp hx
  have lx : x ≤ B := Nat.le_of_lt_succ (mem_range.mp hx'.1)
  obtain ⟨y,hy,e,fail⟩ := advance hx'.2.1.2.1 hx'.2.2
  by_cases l : y ≤ B
  · have my : y ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega),hy,fail⟩
    exact (not_lt_of_ge (mx y my)) (rise w.toPay hx'.2.1 hy lx l e)
  · have up := w.last x y hx'.2.1 hy lx (by omega) e
    exact (not_lt_of_ge ((mx z mem).trans up)) (w.early z hz hle)

/-- One family of finite windows suffices for both official statements. -/
theorem sufficient (h : ∀ N, ∃ B V a, Window N B V a) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply open_steps_of_collatz
  intro n hn
  obtain ⟨k,x,hx,e⟩ := splitOdd n hn
  have r : Arrives n x := ⟨k, by rw [e,iterate_collatzStep_two_pow_mul]⟩
  apply trans r
  by_contra bad
  obtain ⟨y,hy,_,fail⟩ := advance hx bad
  obtain ⟨B,V,a,w⟩ := h y
  exact fail (window w y hy le_rfl)

private theorem distinct_contact (hc : NoNontrivialCycle) {x z y a : ℕ}
    (hx : Eligible x) (hz : Eligible z) (hy : Eligible y)
    (e : Edge x y) (f : Edge z y) (ne : x ≠ z) :
    Arrives a x → Arrives a z → False := by
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  obtain ⟨k,_,hk⟩ := e
  obtain ⟨l,_,hl⟩ := f
  have death (s t : ℕ) (hst : s < t)
      (hs : collatzStep^[s] a = y) (ht : collatzStep^[t] a = y) : False := by
    have per : collatzStep^[t-s] y = y := by
      rw [← hs, ← iterate_add_apply, Nat.sub_add_cancel hst.le, ht, hs]
    have := Nat.odd_iff.mp hy.2.1
    have gt := hy.1
    rcases hc y (t-s) hy.2.1.pos (by omega) per with o|o|o <;> omega
  have ei : collatzStep^[k+1+i] a = y := by
    rw [iterate_add_apply,hi,iterate_collatzStep_of_odd_affine
      (Nat.not_even_iff_odd.mpr hx.2.1) hk]
  have ej : collatzStep^[l+1+j] a = y := by
    rw [iterate_add_apply,hj,iterate_collatzStep_of_odd_affine
      (Nat.not_even_iff_odd.mpr hz.2.1) hl]
  have d : k+1+i = l+1+j :=
    le_antisymm (le_of_not_gt fun h => death _ _ h ej ei)
      (le_of_not_gt fun h => death _ _ h ei ej)
  rcases lt_trichotomy i j with lt|eq|gt
  · have ev := collatzIterate_even_of_odd_affine_before_return hx.2.1 hk
      (j-i) (by omega) (by omega)
    rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel lt.le, hj] at ev
    exact (Nat.not_even_iff_odd.mpr hz.2.1) ev
  · exact ne (by rw [← hi, ← hj,eq])
  · have ev := collatzIterate_even_of_odd_affine_before_return hz.2.1 hl
      (i-j) (by omega) (by omega)
    rw [← hj, ← iterate_add_apply, Nat.sub_add_cancel gt.le, hi] at ev
    exact (Nat.not_even_iff_odd.mpr hx.2.1) ev

noncomputable def visitors (B x : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 B).filter (fun a => Arrives a x)

private theorem element {B x a} :
    a ∈ visitors B x ↔ 1 ≤ a ∧ a ≤ B ∧ Arrives a x := by
  classical
  simp only [visitors, mem_filter, mem_Icc, and_assoc]

private theorem pos_count {B x : ℕ} (hx : Eligible x) (lx : x ≤ B) :
    1 ≤ (visitors B x).card :=
  card_pos.mpr ⟨x,element.mpr ⟨Nat.le_of_lt hx.1,lx,0,rfl⟩⟩

private theorem count_pair (hc : NoNontrivialCycle) (B : ℕ) {x z y : ℕ}
    (hx : Eligible x) (hz : Eligible z) (hy : Eligible y)
    (e : Edge x y) (f : Edge z y) (ne : x ≠ z) :
    (visitors B x).card + (visitors B z).card ≤ (visitors B y).card := by
  have dis : Disjoint (visitors B x) (visitors B z) := by
    refine disjoint_left.mpr ?_
    intro a u v
    exact distinct_contact hc hx hz hy e f ne (element.mp u).2.2 (element.mp v).2.2
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro a h
  rcases mem_union.mp h with p|p
  · obtain ⟨lo,hi,r⟩ := element.mp p
    exact element.mpr ⟨lo,hi,trans r (move hx.2.1 e)⟩
  · obtain ⟨lo,hi,r⟩ := element.mp p
    exact element.mpr ⟨lo,hi,trans r (move hz.2.1 f)⟩

private theorem box (hd : NoDivergentOrbit) (N : ℕ) :
    ∃ B, N ≤ B ∧ ∀ a, 1 ≤ a → a ≤ N → ∀ i, collatzStep^[i] a ≤ B := by
  induction N with
  | zero => exact ⟨0,le_rfl,fun _ u v => False.elim (by omega)⟩
  | succ N ih =>
    obtain ⟨B,le,h⟩ := ih
    obtain ⟨D,g⟩ := hd (N+1) (by omega)
    refine ⟨max B D, ?_, ?_⟩
    · have l : N+1 ≤ D := g 0
      omega
    intro a p q i
    rcases eq_or_lt_of_le q with eq|lt
    · subst a
      exact le_trans (g i) (le_max_right _ _)
    · exact le_trans (h a p (by omega) i) (le_max_left _ _)

/-- The finite test admits a certificate whenever the official assertions hold. -/
theorem necessary (hc : NoNontrivialCycle) (hd : NoDivergentOrbit) (N : ℕ) :
    ∃ B V a, Window N B V a := by
  obtain ⟨B,lB,bd⟩ := box hd N
  let A := 22*B
  let count := fun x => (visitors A x).card + (A+1)*(visitors N x).card
  let V : ℕ → ℝ := fun x => (count x : ℝ)
  refine ⟨B,V,(A:ℝ),⟨⟨?_,?_⟩,lB,?_,?_⟩⟩
  · intro z hz lz
    have lo : 1 ≤ count z := le_trans (pos_count hz lz) (Nat.le_add_right _ _)
    have p := hz.1
    have u : 1/(z:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by
      rw [one_mul]
      exact_mod_cast (Nat.le_of_lt p))
    exact u.trans (by dsimp only [V]; exact_mod_cast lo)
  · intro x y z hx hy hz _ _ ne e f
    obtain ⟨k,l,_,r⟩ := f
    have f' : Edge z y := ⟨k,l,r⟩
    have u := count_pair hc A hx hz hy e f' ne
    have v := Nat.mul_le_mul_left (A+1) (count_pair hc N hx hz hy e f' ne)
    have both : count x + count z ≤ count y := by
      dsimp only [count]
      rw [Nat.mul_add] at v
      omega
    have p : V x + V z ≤ V y := by
      dsimp only [V]
      exact_mod_cast both
    exact p.trans (le_add_of_nonneg_right (by positivity))
  · intro x hx lx
    have early := pos_count hx lx
    have p : A < count x := by
      have r := Nat.mul_le_mul_left (A+1) early
      dsimp only [count]
      omega
    dsimp only [V]
    exact_mod_cast p
  · intro x y hx _ _ yl e
    have nil : visitors N x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a p
      obtain ⟨lo,hi,r⟩ := element.mp p
      obtain ⟨j,eq⟩ := trans r (move hx.2.1 e)
      exact (not_le_of_gt yl) (eq ▸ bd a lo hi j)
    have sub : visitors A x ⊆ Icc 1 A := fun a h =>
      mem_Icc.mpr ⟨(element.mp h).1,(element.mp h).2.1⟩
    have bound := card_le_card sub
    rw [Nat.card_Icc] at bound
    have p : count x ≤ A := by
      dsimp only [count]
      rw [nil,card_empty,mul_zero,add_zero]
      omega
    dsimp only [V]
    exact_mod_cast p

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ N, ∃ B V a, Window N B V a :=
  ⟨fun h => necessary h.1 h.2, sufficient⟩

end CollatzConjecture.InversePrice
#print axioms CollatzConjecture.InversePrice.companion
#print axioms CollatzConjecture.InversePrice.rise
#print axioms CollatzConjecture.InversePrice.window
#print axioms CollatzConjecture.InversePrice.sufficient
#print axioms CollatzConjecture.InversePrice.necessary
#print axioms CollatzConjecture.InversePrice.open_steps_iff
