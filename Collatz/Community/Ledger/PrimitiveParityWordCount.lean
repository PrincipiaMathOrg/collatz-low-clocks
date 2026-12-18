import Collatz.Community.Ledger.PrimitiveOneRunCycle

/-!
# A common-denominator count for primitive generalized Collatz cycles

The affine replay uses the actual parity at each step of the generalized
shortcut map. The unnormalized denominator is `2^A - 3^L`. Swapping the
first two unequal bits retains the required factor of five in at least
one reduced denominator. Short periods inject into shorter binary words.
A divisor fiber and a finite orbit selection give the final count.

This module follows the finite argument in Principia note n-801edb3ba2.
-/

namespace CollatzConjecture.PrimitiveParityWords
open Function
open PrimitiveOneRunCycle (T)

set_option maxHeartbeats 2000000

def weight : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + weight w

def numerator : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 3 ^ weight w else 0) + 2 * numerator w

def delta (A L : ℕ) : ℕ := 2 ^ A - 3 ^ L

def mass (b : Bool) (d x : ℕ) : ℕ := if b then 3*x+d else x

def Itinerary (d : ℕ) : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1, x => (x % 2 == 1) :: Itinerary d n (T d x)

def Evaluates (d : ℕ) (w : List Bool) (x y : ℕ) : Prop :=
  2 ^ w.length * y = 3 ^ weight w * x + d * numerator w

theorem weight_append (u w : List Bool) :
    weight (u ++ w) = weight u + weight w := by
  induction u with
  | nil => simp [weight]
  | cons b u ih => simp only [List.cons_append, weight, ih, Nat.add_assoc]

theorem numerator_lower {w : List Bool} (h : 0 < weight w) :
    3 ^ (weight w - 1) ≤ numerator w := by
  induction w with
  | nil => simp [weight] at h
  | cons b w ih =>
      cases b
      · simp [weight] at h ⊢
        have bound := ih h
        simp [numerator]
        omega
      · simp [weight, numerator] <;> omega

private theorem odd_pow_three (n : ℕ) : (3:ℕ)^n % 2 = 1 := by
  simpa [Nat.odd_iff] using
    (show Odd ((3:ℕ)^n) from (show Odd (3:ℕ) by decide).pow)

theorem delta_odd {A L : ℕ} (hA : 0 < A) (h : 3^L < 2^A) :
    delta A L % 2 = 1 := by
  have hs : delta A L + 3^L = 2^A := Nat.sub_add_cancel h.le
  have he : (2:ℕ)^A % 2 = 0 := by
    rw [show A = (A-1)+1 by omega, pow_succ]
    omega
  have ho := odd_pow_three L
  omega

private theorem evaluate_cons_iff {d : ℕ} (odd : d%2=1) {b : Bool}
    {w : List Bool} {x y : ℕ} :
    Evaluates d (b::w) x y ↔ ((x%2==1) = b ∧ Evaluates d w (T d x) y) := by
  have balance : Evaluates d (b::w) x y ↔
      2*(2^w.length*y) = 3^weight w * mass b d x + 2*(d*numerator w) := by
    cases b <;> simp [Evaluates, weight, numerator, mass, pow_succ, pow_add] <;>
      constructor <;> intro h <;> linear_combination h
  rw [balance]
  have expansion (he : (mass b d x)%2=0) : mass b d x = 2*T d x := by
    have par : x%2=(if b then 1 else 0) := by
      cases b <;> simp [mass] at he ⊢ <;> omega
    have hs : T d x = mass b d x / 2 := by
      cases b <;> simp [T, mass, par]
    rw [hs]
    omega
  constructor
  · intro h
    have evenProd : (3^weight w * mass b d x)%2=0 := by omega
    rw [Nat.mul_mod, odd_pow_three, one_mul, Nat.mod_mod] at evenProd
    have par : x%2=(if b then 1 else 0) := by
      cases b <;> simp [mass] at evenProd ⊢ <;> omega
    have hm := expansion evenProd
    constructor
    · cases b <;> simp [par]
    · change 2^w.length*y = 3^weight w * T d x + d*numerator w
      rw [hm] at h
      have hh : 2*(2^w.length*y) = 2*(3^weight w * T d x+d*numerator w) := by
        calc
          _ = 3^weight w * (2*T d x)+2*(d*numerator w) := h
          _ = _ := by ring
      omega
  · rintro ⟨hp, h⟩
    have par : x%2=(if b then 1 else 0) := by
      cases b <;> simp at hp ⊢ <;> omega
    have he : (mass b d x)%2=0 := by cases b <;> simp [mass] at par ⊢ <;> omega
    rw [expansion he]
    unfold Evaluates at h
    calc
      _ = 2*(3^weight w * T d x + d*numerator w) := by rw [h]
      _ = _ := by ring

theorem evaluates_iff {d : ℕ} (odd : d%2=1) (w : List Bool) (x y : ℕ) :
    Evaluates d w x y ↔ (T d)^[w.length] x = y ∧ Itinerary d w.length x = w := by
  induction w generalizing x y with
  | nil => simp [Evaluates, weight, numerator, Itinerary, eq_comm]
  | cons b w ih =>
      rw [evaluate_cons_iff odd, ih, List.length_cons, iterate_succ_apply, Itinerary]
      simp only [List.cons.injEq]
      tauto

theorem itinerary_length (d n x : ℕ) : (Itinerary d n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [Itinerary, ih]

theorem itinerary_add (d p q x : ℕ) :
    Itinerary d (p+q) x = Itinerary d p x ++ Itinerary d q ((T d)^[p] x) := by
  induction p generalizing x with
  | zero => simp [Itinerary]
  | succ p ih =>
      simp only [Nat.succ_add, Itinerary, List.cons_append, iterate_succ_apply, ih]

theorem itinerary_weight_shift {d A x : ℕ} (period : (T d)^[A] x = x) (j : ℕ) :
    weight (Itinerary d A ((T d)^[j] x)) = weight (Itinerary d A x) := by
  have h : Itinerary d (A+j) x = Itinerary d (j+A) x := by rw [Nat.add_comm]
  rw [itinerary_add, itinerary_add, period] at h
  have hw := congrArg weight h
  simp only [weight_append] at hw
  omega

theorem evaluates_root (w : List Bool) (hg : 3 ^ weight w < 2 ^ w.length) :
    Evaluates (delta w.length (weight w)) w (numerator w) (numerator w) := by
  have hs : delta w.length (weight w) + 3^weight w = 2^w.length :=
    Nat.sub_add_cancel hg.le
  unfold Evaluates
  calc
    _ = (delta w.length (weight w) + 3^weight w)*numerator w := by rw [hs]
    _ = _ := by ring

theorem root_itinerary (w : List Bool) (hg : 3 ^ weight w < 2 ^ w.length)
    (hl : 0 < w.length) :
    (T (delta w.length (weight w)))^[w.length] (numerator w) = numerator w ∧
    Itinerary (delta w.length (weight w)) w.length (numerator w) = w :=
  (evaluates_iff (delta_odd hl hg) w _ _).mp (evaluates_root w hg)

theorem period_orbit_height {A L x : ℕ} (hA : 0 < A) (hL : 0 < L) (hg : 3^L < 2^A)
    (period : (T (delta A L))^[A] x = x)
    (hw : weight (Itinerary (delta A L) A x) = L) (j : ℕ) :
    3^(L-1) ≤ (T (delta A L))^[j] x := by
  let d := delta A L
  let y := (T d)^[j] x
  let w := Itinerary d A y
  have ln : w.length = A := itinerary_length d A y
  have wt : weight w = L := (itinerary_weight_shift period j).trans hw
  have dy : (T d)^[A] y = y := by
    dsimp [y]
    rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, period]
  have hh := (evaluates_iff (delta_odd hA hg) w y y).mpr
    ⟨by simpa [ln] using dy, by rw [ln]⟩
  have hs : d+3^L = 2^A := Nat.sub_add_cancel hg.le
  unfold Evaluates at hh
  rw [ln, wt, ← hs, add_mul] at hh
  change d*y + 3^L*y = 3^L*y + d*numerator w at hh
  have he : d*y = d*numerator w := by omega
  have dp : 0 < d := Nat.sub_pos_of_lt hg
  have yEq : y = numerator w := Nat.eq_of_mul_eq_mul_left dp he
  have hlow := numerator_lower (show 0 < weight w by omega)
  rw [wt, ← yEq] at hlow
  exact hlow

theorem swap_prefix (w : List Bool) :
    numerator (false::true::w) = numerator (true::false::w) + 3^weight w := by
  simp [numerator, weight]
  ring

end CollatzConjecture.PrimitiveParityWords

namespace CollatzConjecture.PrimitiveParityWords

open Function
open PrimitiveOneRunCycle (T)

private theorem scale_step (g d x : ℕ) (hg : g%2=1) (hd : d%2=1) :
    T (g*d) (g*x) = g*T d x := by
  have px : (g*x)%2=x%2 := by rw [Nat.mul_mod, hg, one_mul, Nat.mod_mod]
  have half (y : ℕ) (hy : y%2=0) : (g*y)/2 = g*(y/2) := by
    have eq : g*y = 2*(g*(y/2)) := by
      calc
        g*y = g*(2*(y/2)) := congrArg (fun n : ℕ => g*n) (by omega)
        _ = _ := by ring
    omega
  unfold T
  rw [px]
  split
  · exact half _ (by assumption)
  · rename_i hx
    rw [show 3*(g*x)+g*d=g*(3*x+d) by ring]
    exact half _ (by omega)

theorem scale_iterate (g d x : ℕ) (hg : g%2=1) (hd : d%2=1) (j : ℕ) :
    (T (g*d))^[j] (g*x) = g*(T d)^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply', iterate_succ_apply', ih, scale_step _ _ _ hg hd]

def reducedDen (D x : ℕ) : ℕ := D / Nat.gcd x D
def reducedStart (D x : ℕ) : ℕ := x / Nat.gcd x D

theorem reduction_data {D x v : ℕ} (dp : 0 < D) (odd : Odd D)
    (dv : 5^v ∣ D) (np : ¬5 ∣ x) :
    let g := Nat.gcd x D
    let d := reducedDen D x
    let m := reducedStart D x
    0 < g ∧ 0 < d ∧ d ∣ D ∧ 5^v ∣ d ∧ Nat.Coprime m d ∧
    g*d = D ∧ g*m = x ∧ ∀ j, (T D)^[j] x = g*(T d)^[j] m := by
  dsimp only
  let g := Nat.gcd x D
  let d := reducedDen D x
  let m := reducedStart D x
  change 0 < g ∧ 0 < d ∧ d ∣ D ∧ 5^v ∣ d ∧ Nat.Coprime m d ∧
    g*d = D ∧ g*m = x ∧ ∀ j, (T D)^[j] x = g*(T d)^[j] m
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ dp
  have gd : g*d=D := Nat.mul_div_cancel' (Nat.gcd_dvd_right x D)
  have gm : g*m=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x D)
  have dd : d ∣ D := ⟨g, by rw [mul_comm,gd]⟩
  have dpos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro dz
    rw [dz,mul_zero] at gd
    exact dp.ne' gd.symm
  have odds : Odd g ∧ Odd d := by
    rw [← Nat.odd_mul,gd]
    exact odd
  have c5 : Nat.Coprime 5 g :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 (fun h => np (h.trans (Nat.gcd_dvd_left x D)))
  have pd : 5^v ∣ d := (c5.pow_left v).dvd_of_dvd_mul_left (by rwa [gd])
  refine ⟨gp,dpos,dd,pd,Nat.coprime_div_gcd_div_gcd gp,gd,gm,?_⟩
  intro j
  calc
    (T D)^[j] x = (T (g*d))^[j] (g*m) := by rw [gd,gm]
    _ = _ := scale_iterate g d m (Nat.odd_iff.mp odds.1) (Nat.odd_iff.mp odds.2) j

private def prepend (b : Bool) : List Bool ↪ List Bool :=
  ⟨List.cons b, fun _ _ h => (List.cons.inj h).2⟩

@[simp] private theorem prepend_apply (b : Bool) (w : List Bool) :
    prepend b w = b::w := rfl

private def words : ℕ → ℕ → Finset (List Bool)
  | 0, k => if k=0 then {[]} else ∅
  | n+1, 0 => (words n 0).map (prepend false)
  | n+1, k+1 => (words n (k+1)).map (prepend false) ∪ (words n k).map (prepend true)

private theorem disjoint_prepend (s t : Finset (List Bool)) :
    Disjoint (s.map (prepend false)) (t.map (prepend true)) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp h1
  obtain ⟨v,_,h⟩ := Finset.mem_map.mp h2
  cases h

private theorem words_card (n k : ℕ) : (words n k).card = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [words]
  | succ n ih =>
    cases k with
    | zero => simp [words, ih]
    | succ k =>
      rw [words,Finset.card_union_of_disjoint (disjoint_prepend _ _)]
      simp [ih, Nat.choose_succ_succ, Nat.add_comm]

private theorem mem_words (w : List Bool) (n k : ℕ) :
    w ∈ words n k ↔ w.length = n ∧ weight w = k := by
  induction n generalizing w k with
  | zero =>
    cases w <;> cases k <;> simp [words,weight]
  | succ n ih =>
    cases w with
    | nil =>
      cases k <;> simp [words]
    | cons b w =>
      cases b <;> cases k <;>
        simp [words,ih,weight,Nat.add_comm] <;> omega

private def pickWord (w : List Bool) : List Bool :=
  if 5 ∣ numerator (true::false::w) then false::true::w else true::false::w

private theorem pickWord_data (w : List Bool) :
    (pickWord w).length = w.length+2 ∧ weight (pickWord w) = weight w+1 ∧
    ¬5 ∣ numerator (pickWord w) := by
  unfold pickWord
  split
  · rename_i h
    refine ⟨by simp only [List.length_cons],by simp [weight,Nat.add_comm],?_⟩
    intro h'
    have hm := Nat.mod_eq_zero_of_dvd h
    have hm' := Nat.mod_eq_zero_of_dvd h'
    have swap := swap_prefix w
    have hd : 5 ∣ 3^weight w := Nat.dvd_of_mod_eq_zero (by omega)
    have hc : Nat.Coprime 5 (3^weight w) := (by decide : Nat.Coprime 5 3).pow_right _
    have hg : 5 ∣ Nat.gcd 5 (3^weight w) := Nat.dvd_gcd (dvd_refl _) hd
    rw [hc.gcd_eq_one] at hg
    exact (by decide : ¬5 ∣ (1:ℕ)) hg
  · rename_i h
    exact ⟨by simp only [List.length_cons],by simp [weight,Nat.add_comm],h⟩

private theorem pickWord_injective : Injective pickWord := by
  have drop (w) : (pickWord w).drop 2 = w := by unfold pickWord; split <;> rfl
  intro u v h
  simpa only [drop] using congrArg (List.drop 2) h

private def code : List Bool → ℕ
  | [] => 1
  | b::w => 2*code w+(if b then 1 else 0)

private theorem code_pos (w : List Bool) : 0 < code w := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp [code] <;> omega

private theorem code_lt_pow (w : List Bool) : code w < 2^(w.length+1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.length_cons,pow_succ]
    cases b <;> simp [code] <;> omega

private theorem code_injective : Injective code := by
  intro u
  induction u with
  | nil =>
    intro v eq
    cases v with
    | nil => rfl
    | cons b v =>
      have hp := code_pos v
      cases b <;> simp [code] at eq <;> omega
  | cons b u ih =>
    intro v eq
    cases v with
    | nil =>
      have hp := code_pos u
      cases b <;> simp [code] at eq <;> omega
    | cons a v =>
      cases b <;> cases a <;> simp [code] at eq
      · congr
        exact ih (by omega)
      · omega
      · omega
      · congr
        exact ih (by omega)

private theorem itinerary_take (d n k x : ℕ) (h : k≤n) :
    (Itinerary d n x).take k = Itinerary d k x := by
  induction k generalizing n x with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => simp [Itinerary,ih n _ (by omega : k≤n)]

private theorem equal_itinerary_of_equal_period_word {d p x y : ℕ}
    (hp : 0 < p) (hx : (T d)^[p] x = x) (hy : (T d)^[p] y = y)
    (eqw : Itinerary d p x = Itinerary d p y) (n : ℕ) :
    Itinerary d n x = Itinerary d n y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases le : n ≤ p
    · simpa only [itinerary_take d p n x le,itinerary_take d p n y le] using congrArg (List.take n) eqw
    · rw [show n=p+(n-p) by omega, itinerary_add, itinerary_add, hx,hy, eqw, ih _ (by omega)]

private theorem short_period_le_half {f : ℕ → ℕ} {A x : ℕ} (hA : 0 < A)
    (per : IsPeriodicPt f A x) (notFull : minimalPeriod f x ≠ A) :
    minimalPeriod f x ≤ A/2 := by
  have pm := per.minimalPeriod_pos hA
  have pl := per.minimalPeriod_le hA
  obtain ⟨q,hq⟩ := per.minimalPeriod_dvd
  have two : 2 ≤ q := by
    by_contra! h
    have qone : q=1 := by
      by_contra neq
      have qzero : q=0 := by omega
      rw [qzero,mul_zero] at hq
      omega
    rw [qone,mul_one] at hq
    exact notFull hq.symm
  have mulle := Nat.mul_le_mul_left (minimalPeriod f x) two
  rw [← hq,mul_comm _ 2] at mulle
  omega

end CollatzConjecture.PrimitiveParityWords

namespace CollatzConjecture.PrimitiveParityWords

open Function
open PrimitiveOneRunCycle (T)

private def PeriodOrbit (f : ℕ → ℕ) (A x : ℕ) : Finset ℕ :=
  (Finset.range A).image (fun i => f^[i] x)

private theorem mem_orbit_of_meet {f : ℕ → ℕ} {A x y i j : ℕ} (hA : 0 < A)
    (px : IsPeriodicPt f A x) (py : IsPeriodicPt f A y)
    (meet : f^[i] x = f^[j] y) : y ∈ PeriodOrbit f A x := by
  let k := A - (j%A)
  have gap : k+j%A = A := by
    have hc := Nat.mod_lt j hA
    dsimp [k]
    omega
  have eq : f^[k+i] x = y := by
    rw [iterate_add_apply, meet, ← py.iterate_mod_apply j, ← iterate_add_apply, gap]
    exact py
  exact Finset.mem_image.mpr
    ⟨(k+i)%A,Finset.mem_range.mpr (Nat.mod_lt _ hA),(px.iterate_mod_apply _).trans eq⟩

private theorem separated_subset (f : ℕ → ℕ) (A : ℕ) (hp : 0 < A)
    (J : ℕ) (X : Finset ℕ) (periods : ∀ x∈X, IsPeriodicPt f A x)
    (big : A*J < X.card) :
    ∃ Y ⊆ X, Y.card=J+1 ∧
      ∀ x∈Y, ∀ y∈Y, x≠y → ∀ i j, f^[i] x ≠ f^[j] y := by
  induction J generalizing X with
  | zero =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by simpa using big)
    refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp, ?_⟩
    simp
  | succ J ih =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    let U := X \ PeriodOrbit f A x
    have us : U ⊆ X := Finset.sdiff_subset
    have hk : X.card ≤ U.card + (PeriodOrbit f A x).card :=
      Finset.card_le_card_sdiff_add_card
    have hc : (PeriodOrbit f A x).card ≤ A := by
      simpa only [PeriodOrbit,Finset.card_range] using
        (Finset.card_image_le (s:=Finset.range A) (f:=fun i => f^[i] x))
    rw [Nat.mul_succ] at big
    obtain ⟨Y,ys,ycard,sep⟩ := ih U (fun a ha => periods a (us ha)) (by omega)
    have hxO : x ∈ PeriodOrbit f A x :=
      Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hp,rfl⟩
    have xn : x ∉ Y := fun H => (Finset.mem_sdiff.mp (ys H)).2 hxO
    refine ⟨insert x Y,Finset.insert_subset_iff.mpr ⟨hx,ys.trans us⟩,?_,?_⟩
    · rw [Finset.card_insert_of_notMem xn,ycard]
    have away (y : ℕ) (hy : y∈Y) (i j) : f^[i] x ≠ f^[j] y := by
      intro meet
      exact (Finset.mem_sdiff.mp (ys hy)).2
        (mem_orbit_of_meet hp (periods x hx) (periods y (us (ys hy))) meet)
    intro a ha b hb ne i j
    rcases Finset.mem_insert.mp ha with ax | aY
    · subst a
      rcases Finset.mem_insert.mp hb with bx | bY
      · subst b
        exact (ne rfl).elim
      · exact away b bY i j
    · rcases Finset.mem_insert.mp hb with bx | bY
      · subst b
        intro e
        exact away a aY j i e.symm
      · exact sep a aY b bY ne i j

private theorem count_full_roots {A L : ℕ} (hL : 0 < L) (hLA : L < A)
    (growth : 3^L < 2^A) :
    ∃ roots : Finset ℕ,
      (A-2).choose (L-1) ≤ roots.card + 2^(A/2+1) ∧
      ∀ x∈roots, ¬5 ∣ x ∧ minimalPeriod (T (delta A L)) x = A ∧
        weight (Itinerary (delta A L) A x) = L := by
  classical
  let D := delta A L
  let choices := (words (A-2) (L-1)).image pickWord
  have ccard : choices.card = (A-2).choose (L-1) := by
    rw [Finset.card_image_of_injective _ pickWord_injective,words_card]
  have valid (w : List Bool) (hw : w∈choices) :
      w.length=A ∧ weight w=L ∧ ¬5 ∣ numerator w := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨lu,wu⟩ := (mem_words ..).mp hu
    obtain ⟨lw,ww,nw⟩ := pickWord_data u
    exact ⟨by omega,by omega,nw⟩
  have dynamics (w : List Bool) (hw : w∈choices) :
      IsPeriodicPt (T D) A (numerator w) ∧ Itinerary D A (numerator w) = w := by
    obtain ⟨lw,ww,_⟩ := valid w hw
    have grow : 3^weight w < 2^w.length := by rw [lw,ww]; exact growth
    have h := root_itinerary w grow (by omega)
    rw [lw,ww] at h
    exact h
  let full := choices.filter (fun w => minimalPeriod (T D) (numerator w) = A)
  let short := choices.filter (fun w => minimalPeriod (T D) (numerator w) ≠ A)
  let encode (w : List Bool) :=
    code (Itinerary D (minimalPeriod (T D) (numerator w)) (numerator w))
  have encBound : Set.MapsTo encode ↑short ↑(Finset.range (2^(A/2+1))) := by
    intro w hw
    have hs := Finset.mem_filter.mp (show w∈short from hw)
    have pd := short_period_le_half (by omega : 0 < A) (dynamics w hs.1).1 hs.2
    apply Finset.mem_range.mpr
    unfold encode
    apply (code_lt_pow _).trans_le
    rw [itinerary_length]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have encInj : Set.InjOn encode ↑short := by
    intro u hu w hw eq
    have huc := (Finset.mem_filter.mp (show u∈short from hu)).1
    have hwc := (Finset.mem_filter.mp (show w∈short from hw)).1
    let p := minimalPeriod (T D) (numerator u)
    let q := minimalPeriod (T D) (numerator w)
    have eqWords : Itinerary D p (numerator u) = Itinerary D q (numerator w) :=
      code_injective eq
    have eqLengths := congrArg List.length eqWords
    simp only [itinerary_length] at eqLengths
    rw [← eqLengths] at eqWords
    have perU : (T D)^[p] (numerator u) = numerator u := iterate_minimalPeriod
    have perW : (T D)^[p] (numerator w) = numerator w := by rw [eqLengths]; exact iterate_minimalPeriod
    have pp : 0 < p := (dynamics u huc).1.minimalPeriod_pos (by omega)
    have eqA := equal_itinerary_of_equal_period_word pp perU perW eqWords A
    exact (dynamics u huc).2.symm.trans (eqA.trans (dynamics w hwc).2)
  have little : short.card ≤ 2^(A/2+1) := by
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn encode encBound encInj
  have splitCount : full.card + short.card = choices.card :=
    Finset.card_filter_add_card_filter_not (fun w => minimalPeriod (T D) (numerator w) = A)
  have numInj : Set.InjOn numerator ↑full := by
    intro u hu w hw eq
    have uc := (Finset.mem_filter.mp (show u∈full from hu)).1
    have wc := (Finset.mem_filter.mp (show w∈full from hw)).1
    simpa only [(dynamics u uc).2,(dynamics w wc).2] using congrArg (Itinerary D A) eq
  refine ⟨full.image numerator,?_,?_⟩
  · rw [Finset.card_image_of_injOn numInj]
    omega
  · intro x hx
    obtain ⟨w,wm,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨wc,per⟩ := Finset.mem_filter.mp wm
    obtain ⟨_,hw,notDvd⟩ := valid w wc
    refine ⟨notDvd,per,?_⟩
    rw [(dynamics w wc).2,hw]

end CollatzConjecture.PrimitiveParityWords

namespace CollatzConjecture.PrimitiveParityWords

open Function
open PrimitiveOneRunCycle (T)

theorem common_denominator_count {A L v J : ℕ}
    (hL : 0 < L) (hLA : L < A) (hv : 0 < v) (growth : 3^L < 2^A)
    (vdiv : 5^v ∣ delta A L)
    (count : 2^(A/2+1) + A*(delta A L).divisors.card*J < (A-2).choose (L-1)) :
    ∃ d, 0 < d ∧ d ∣ delta A L ∧ 5^v ∣ d ∧
      ∃ starts : Finset ℕ, starts.card=J+1 ∧
        (∀ x∈starts, 0 < x ∧ Nat.Coprime x d ∧ minimalPeriod (T d) x = A ∧
          ∀ j, d * 3^(L-1) ≤ delta A L * (T d)^[j] x) ∧
        (∀ x∈starts, ∀ y∈starts, x≠y → ∀ i j, (T d)^[i] x ≠ (T d)^[j] y) := by
  classical
  let D := delta A L
  have hA : 0 < A := by omega
  have DP : 0 < D := Nat.sub_pos_of_lt growth
  have DO : Odd D := Nat.odd_iff.mpr (delta_odd hA growth)
  obtain ⟨roots,nroots,rootProp⟩ := count_full_roots hL hLA growth
  have toDivisors (x) (hx : x∈roots) : reducedDen D x ∈ D.divisors := by
    have h := reduction_data DP DO vdiv (rootProp x hx).1
    exact Nat.mem_divisors.mpr ⟨h.2.2.1,DP.ne'⟩
  have size : D.divisors.card * (A*J) < roots.card := by
    have hc : 2^(A/2+1) + D.divisors.card*(A*J) < (A-2).choose (L-1) := by
      simpa only [D,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using count
    omega
  obtain ⟨d,dd,big⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to toDivisors size
  let X := roots.filter (fun x => reducedDen D x = d)
  have per (x) (hx : x∈roots) : IsPeriodicPt (T D) A x := by
    rw [← (rootProp x hx).2.1]
    exact isPeriodicPt_minimalPeriod _ _
  have XP (x) (hx : x∈X) : IsPeriodicPt (T D) A x := per x (Finset.mem_filter.mp hx).1
  obtain ⟨Y,ySub,yCount,noMeet⟩ := separated_subset (T D) A hA J X XP big
  have data (x) (hx : x∈Y) :
      0 < Nat.gcd x D ∧ 0 < d ∧ d ∣ D ∧ 5^v ∣ d ∧
      Nat.Coprime (reducedStart D x) d ∧ Nat.gcd x D*d=D ∧
      Nat.gcd x D*reducedStart D x=x ∧
      ∀ j, (T D)^[j] x=Nat.gcd x D*(T d)^[j] (reducedStart D x) := by
    obtain ⟨hr, eqd⟩ := Finset.mem_filter.mp (ySub hx)
    simpa only [eqd] using (reduction_data DP DO vdiv (rootProp x hr).1)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
  obtain ⟨_,dp,dv,five,_,_,_,_⟩ := data x hx
  have eqG (u) (hu : u∈Y) (w) (hw : w∈Y) : Nat.gcd u D = Nat.gcd w D := by
    obtain ⟨_,_,_,_,_,eu,_,_⟩ := data u hu
    obtain ⟨_,_,_,_,_,ew,_,_⟩ := data w hw
    exact Nat.eq_of_mul_eq_mul_right dp (eu.trans ew.symm)
  have normInj : Set.InjOn (reducedStart D) ↑Y := by
    intro u hu w hw h
    obtain ⟨_,_,_,_,_,_,eu,_⟩ := data u hu
    obtain ⟨_,_,_,_,_,_,ew,_⟩ := data w hw
    rw [eqG u hu w hw,h,ew] at eu
    exact eu.symm
  refine ⟨d,dp,dv,five,Y.image (reducedStart D),?_,?_,?_⟩
  · simpa only [Finset.card_image_of_injOn normInj] using yCount
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨gp,_,_,_,cp,gd,gm,sc⟩ := data x hx
    let m := reducedStart D x
    have xr := (Finset.mem_filter.mp (ySub hx)).1
    obtain ⟨_,mp,wt⟩ := rootProp x xr
    have samePer : minimalPeriod (T D) x = minimalPeriod (T d) m := by
      apply minimalPeriod_eq_minimalPeriod_iff.mpr
      intro n
      change ((T D)^[n] x = x) ↔ ((T d)^[n] m = m)
      rw [sc n]
      constructor
      · intro e
        exact Nat.eq_of_mul_eq_mul_left gp (e.trans gm.symm)
      · intro e
        rw [e,gm]
    have paid (j) : d*3^(L-1) ≤ D*(T d)^[j] m := by
      have bound := period_orbit_height hA hL growth (per x xr) wt j
      calc
        _ ≤ d*(T D)^[j] x := Nat.mul_le_mul_left d bound
        _ = d * (Nat.gcd x D * (T d)^[j] m) := congrArg (d * ·) (sc j)
        _ = (Nat.gcd x D*d)*(T d)^[j] m := by ring
        _ = _ := by rw [gd]
    have p0 := paid 0
    change d*3^(L-1) ≤ D*m at p0
    have b0 : 0 < d*3^(L-1) := by positivity
    have mpos : 0 < m := by
      by_contra! h
      rw [show m=0 by omega,mul_zero] at p0
      omega
    exact ⟨mpos,cp,samePer.symm.trans mp,paid⟩
  · intro u hu w hw different i j equal
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hw
    have ab : a≠b := fun h => different (congrArg (reducedStart D) h)
    obtain ⟨_,_,_,_,_,_,_,asc⟩ := data a ha
    obtain ⟨_,_,_,_,_,_,_,bsc⟩ := data b hb
    apply noMeet a ha b hb ab i j
    rw [asc i,bsc j,eqG a ha b hb,equal]

#print axioms common_denominator_count

end CollatzConjecture.PrimitiveParityWords
