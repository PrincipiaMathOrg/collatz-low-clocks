import Collatz.Community.Ledger.ThreeLow224RankWindow

/-! Exact least representatives for all low heights at the even-index cover
margin. The dyadic lifts preserve the literal height and both ordinary clocks. -/
namespace CollatzConjecture.ThreeEvenCoverHeightRepresentatives

open Function
open TriplingNineStackedThree (weight)

def C : ℕ := 196609 * (2097152000 * 152 * weight 5)

def ExactHeight (h n : ℕ) : Prop := 2^h ∣ n ∧ ¬ 2^(h+1) ∣ n

def LeastAtHeight (a d h k : ℕ) : Prop :=
  ExactHeight h (a+d*k) ∧ ∀ j < k, ¬ ExactHeight h (a+d*j)

/-- The common strict slope-and-endpoint test at the representative. -/
def Margin (b : ℕ) : Prop :=
  C*(shortcutStep^[1024] b + shortcutSlope 1024 b) < 2^1024 ∧
  C*(shortcutStep^[1024] (9*b-1) + 9*shortcutSlope 1024 (9*b-1)) < 2^1024

/-- Both actual endpoints are positive and strictly below the even-cover price. -/
def PaidAt (b : ℕ) : Prop :=
  0 < shortcutStep^[1024] b ∧ C*shortcutStep^[1024] b < b ∧
  0 < shortcutStep^[1024] (9*b-1) ∧ C*shortcutStep^[1024] (9*b-1) < b

private theorem exact_iff_mod (h x : ℕ) :
    ExactHeight h x ↔ x % 2^(h+1) = 2^h := by
  unfold ExactHeight
  rw [pow_succ]
  have hp : 0 < (2:ℕ)^h := Nat.two_pow_pos _
  constructor
  · rintro ⟨⟨y,hy⟩,notDvd⟩
    have nd : ¬ 2∣y := by
      intro hy2
      apply notDvd
      rw [hy]
      exact (Nat.mul_dvd_mul_iff_left hp).mpr hy2
    have ymod : y%2=1 := by
      rw [Nat.dvd_iff_mod_eq_zero] at nd
      have hb : y%2<2 := Nat.mod_lt _ (by decide)
      omega
    rw [hy, Nat.mul_mod_mul_left, ymod, mul_one]
  · intro hmod
    have eqn : x = 2^h*(1+2*(x/(2^h*2))) := by
      calc
        x = x%(2^h*2)+(2^h*2)*(x/(2^h*2)) := (Nat.mod_add_div _ _).symm
        _ = _ := by rw [hmod]; ring
    refine ⟨⟨_,eqn⟩,?_⟩
    intro bad
    rw [eqn] at bad
    obtain ⟨k,e⟩ := (Nat.mul_dvd_mul_iff_left hp).mp bad
    omega

private theorem scaled_exact_iff (g h x : ℕ) :
    ExactHeight (g+h) (2^g*x) ↔ x%2^(h+1)=2^h := by
  unfold ExactHeight
  rw [show g+h+1=g+(h+1) by omega,
    pow_add 2 g h, pow_add 2 g (h+1)]
  simp only [Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos g)]
  exact exact_iff_mod h x

private theorem least_scaled (g h a d k : ℕ) (odd : Odd d)
    (small : k < 2^(h+1)) (rep : (a+d*k)%2^(h+1)=2^h) :
    ExactHeight (g+h) (2^g*(a+d*k)) ∧
      ∀ j < k, ¬ ExactHeight (g+h) (2^g*(a+d*j)) := by
  refine ⟨(scaled_exact_iff g h _).mpr rep, ?_⟩
  intro j hj alt
  have jm := (scaled_exact_iff g h _).mp alt
  have both : a+d*j ≡ a+d*k [MOD 2^(h+1)] := jm.trans rep.symm
  have raw := Nat.ModEq.add_left_cancel' a both
  have cop : Nat.Coprime (2^(h+1)) d :=
    (Nat.coprime_two_left.mpr odd).pow_left _
  have eq := Nat.ModEq.cancel_left_of_coprime cop raw
  change j % 2^(h+1) = k % 2^(h+1) at eq
  rw [Nat.mod_eq_of_lt (hj.trans small), Nat.mod_eq_of_lt small] at eq
  omega

private theorem lift_mod (h a d k t : ℕ) (hH : h+1 ≤ 1024)
    (rep : (a+d*k)%2^(h+1) = 2^h) :
    (a+d*(k+2^1024*t))%2^(h+1)=2^h := by
  have div : 2^(h+1) ∣ d*(2^1024*t) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hH) t) d
  have hm := (Nat.modEq_zero_iff_dvd.mpr div).add_left (a+d*k)
  rw [add_zero] at hm
  have e : a+d*(k+2^1024*t)=a+d*k+d*(2^1024*t) := by ring
  rw [e]
  exact Eq.trans hm rep

private theorem iterate_positive (i x : ℕ) (xp : 0 < x) : 0 < shortcutStep^[i] x := by
  have slope : 0 < shortcutSlope i x := by
    rw [shortcutSlope_eq_three_pow]
    positivity
  have low := (Nat.mul_pos slope xp).trans_le (shortcutSlope_mul_le_shortcutIterate i x)
  by_contra! h
  have hz : shortcutStep^[i] x = 0 := by omega
  rw [hz, mul_zero] at low
  omega

private theorem lift_paid {b q : ℕ} (bp : 0<b) (qp : 0<q) (marg : Margin b) :
    PaidAt (b+2^1024*q) := by
  let B := b+2^1024*q
  have hp : 0 < B := by dsimp [B]; omega
  have baseUpper : 9*b-1+1=9*b := by omega
  have upperForm : 9*B-1 = (9*b-1)+2^1024*(9*q) := by
    have e : 9*B=(9*b-1)+1+2^1024*(9*q) := by dsimp [B]; rw [baseUpper]; ring
    omega
  have lb : shortcutStep^[1024] B =
      shortcutStep^[1024] b+shortcutSlope 1024 b*q :=
    shortcutIterate_add_pow 1024 b q
  have ub : shortcutStep^[1024] (9*B-1) =
      shortcutStep^[1024] (9*b-1)+shortcutSlope 1024 (9*b-1)*(9*q) := by
    rw [upperForm, shortcutIterate_add_pow]
  have pay {a s : ℕ} (h : C*(a+s)<2^1024) : C*(a+s*q)<B := by
    calc
      _ ≤ C*((a+s)*q) := by
        apply Nat.mul_le_mul_left
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ qp) _
      _ = (C*(a+s))*q := by ring
      _ < 2^1024*q := Nat.mul_lt_mul_of_pos_right h qp
      _ ≤ B := Nat.le_add_left _ _
  exact ⟨iterate_positive _ _ hp, by rw [lb]; exact pay marg.1,
    iterate_positive _ _ (by omega), by rw [ub, show shortcutSlope 1024 (9*b-1)*(9*q)=
      (9*shortcutSlope 1024 (9*b-1))*q by ring]; exact pay marg.2⟩

private theorem lifted (g h a d b stride k : ℕ) (hp : 0 < b+stride*k)
    (sp : 0 < stride) (hl : h+1≤1024)
    (rep : (a+d*k)%2^(h+1)=2^h) (marg : Margin (b+stride*k)) (t : ℕ) (tp : 0<t) :
    ExactHeight (g+h) (2^g*(a+d*(k+2^1024*t))) ∧ PaidAt (b+stride*(k+2^1024*t)) := by
  refine ⟨(scaled_exact_iff g h _).mpr (lift_mod h a d k t hl rep),?_⟩
  rw [show b+stride*(k+2^1024*t)=(b+stride*k)+2^1024*(stride*t) by ring]
  exact lift_paid hp (Nat.mul_pos sp tp) marg

/-- Least index for each row 224 height, starting at height 3. -/
def index224 : Fin 16 → ℕ := ![0, 3, 5, 9, 1, 17, 49, 241, 369, 625, 113, 1137, 3185, 15473, 23665, 40049]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
set_option exponentiation.threshold 5000 in
private theorem table224 : ∀ j : Fin 16,
    index224 j < 2^(j.val+1) ∧
    (7+9*index224 j) % 2^(j.val+1) = 2^j.val ∧
    Margin (244+288*index224 j) := by
  unfold Margin
  decide +kernel

theorem row224 (j : Fin 16) :
    LeastAtHeight 56 72 (3+j.val) (index224 j) ∧
    Margin (244+288*index224 j) ∧
    ∀ t : ℕ, 0<t →
      ExactHeight (3+j.val) (56+72*(index224 j+2^1024*t)) ∧
      PaidAt (244+288*(index224 j+2^1024*t)) := by
  obtain ⟨hk,rep,marg⟩ := table224 j
  have hleast := least_scaled 3 j.val 7 9 (index224 j) (by decide) hk rep
  have e (k : ℕ) : (2:ℕ)^3*(7+9*k)=56+72*k := by norm_num; ring
  refine ⟨?_,marg,?_⟩
  · simpa only [LeastAtHeight,e] using hleast
  · intro t tp
    have hh : j.val+1≤1024 := by have := j.isLt; omega
    have hit := lifted 3 j.val 7 9 244 288 (index224 j)
      (by omega) (by decide) hh rep marg t tp
    simpa only [e] using hit

/-- Least index for each row 303 height, starting at height 4. -/
def index303 : Fin 19 → ℕ := ![0, 3, 1, 5, 13, 29, 125, 61, 445, 701, 189, 3261, 5309, 9405, 17597, 1213, 99517, 33981, 165053]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
set_option exponentiation.threshold 5000 in
private theorem table303 : ∀ j : Fin 19,
    index303 j < 2^(j.val+1) ∧
    (17+27*index303 j) % 2^(j.val+1) = 2^j.val ∧
    Margin (91+144*index303 j) := by
  unfold Margin
  decide +kernel

theorem row303 (j : Fin 19) :
    LeastAtHeight 272 432 (4+j.val) (index303 j) ∧
    Margin (91+144*index303 j) ∧
    ∀ t : ℕ, 0<t →
      ExactHeight (4+j.val) (272+432*(index303 j+2^1024*t)) ∧
      PaidAt (91+144*(index303 j+2^1024*t)) := by
  obtain ⟨hk,rep,marg⟩ := table303 j
  have hleast := least_scaled 4 j.val 17 27 (index303 j) (by decide) hk rep
  have e (k : ℕ) : (2:ℕ)^4*(17+27*k)=272+432*k := by norm_num; ring
  refine ⟨?_,marg,?_⟩
  · simpa only [LeastAtHeight,e] using hleast
  · intro t tp
    have hh : j.val+1≤1024 := by have := j.isLt; omega
    have hit := lifted 4 j.val 17 27 91 144 (index303 j)
      (by omega) (by decide) hh rep marg t tp
    simpa only [e] using hit

/-- Least index for each row 314 height, starting at height 1. -/
def index314 : Fin 21 → ℕ := ![0, 3, 5, 1, 9, 57, 89, 153, 281, 537, 1049, 25, 2073, 6169, 14361, 63513, 96281, 30745, 423961, 161817, 686105]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
set_option exponentiation.threshold 5000 in
private theorem table314 : ∀ j : Fin 21,
    index314 j < 2^(j.val+1) ∧
    (23+81*index314 j) % 2^(j.val+1) = 2^j.val ∧
    Margin (82+288*index314 j) := by
  unfold Margin
  decide +kernel

theorem row314 (j : Fin 21) :
    LeastAtHeight 46 162 (1+j.val) (index314 j) ∧
    Margin (82+288*index314 j) ∧
    ∀ t : ℕ, 0<t →
      ExactHeight (1+j.val) (46+162*(index314 j+2^1024*t)) ∧
      PaidAt (82+288*(index314 j+2^1024*t)) := by
  obtain ⟨hk,rep,marg⟩ := table314 j
  have hleast := least_scaled 1 j.val 23 81 (index314 j) (by decide) hk rep
  have e (k : ℕ) : (2:ℕ)^1*(23+81*k)=46+162*k := by norm_num; ring
  refine ⟨?_,marg,?_⟩
  · simpa only [LeastAtHeight,e] using hleast
  · intro t tp
    have hh : j.val+1≤1024 := by have := j.isLt; omega
    have hit := lifted 1 j.val 23 81 82 288 (index314 j)
      (by omega) (by decide) hh rep marg t tp
    simpa only [e] using hit

set_option maxHeartbeats 2000000 in
/-- The old companion and seed tests in row 314 lie only at exact height two. -/
theorem row314_old_height_two {k : ℕ}
    (old : 2^61 ∣ 56+216*k ∨
      ∃ g w : ℕ, 3*(82+288*k)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) :
    ExactHeight 2 (46+162*k) := by
  apply (exact_iff_mod 2 _).mpr
  change (46+162*k)%8=4
  rcases old with comp | ⟨g,w,seed,_⟩
  · have h : 32 ∣ 56+216*k := (show (2:ℕ)^5 ∣ 2^61 from Nat.pow_dvd_pow 2 (by decide)).trans comp
    obtain ⟨q,hq⟩ := h
    clear comp
    omega
  · have divis : 256 ∣ 4^(g+11)*w :=
      dvd_mul_of_dvd_left (show (4:ℕ)^4 ∣ 4^(g+11) from Nat.pow_dvd_pow 4 (by omega)) _
    obtain ⟨q,hq⟩ := divis
    rw [hq] at seed
    clear hq
    omega

set_option maxHeartbeats 2000000 in
private theorem not_old314_mod128 (z : ℕ) :
    ¬ (2^61 ∣ 56+216*(3+128*z) ∨
      ∃ g w : ℕ, 3*(82+288*(3+128*z))=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) := by
  rintro (comp | ⟨g,w,seed,_⟩)
  · obtain ⟨q,hq⟩ := (show (2:ℕ)^7 ∣ 2^61 from Nat.pow_dvd_pow 2 (by decide)).trans comp
    clear comp
    omega
  · have div : 1024 ∣ 4^(g+11)*w := dvd_mul_of_dvd_left
      (show (4:ℕ)^5 ∣ 4^(g+11) from Nat.pow_dvd_pow 4 (by omega)) _
    obtain ⟨q,hq⟩ := div
    rw [hq] at seed
    clear hq
    omega

set_option maxHeartbeats 2000000 in
/-- Even the selected height-two progression misses both old row 314 predicates. -/
theorem row314_representative_not_old (j : Fin 21) (t : ℕ) :
    let k := index314 j + 2^1024*t
    ¬ (2^61 ∣ 56+216*k ∨
      ∃ g w : ℕ, 3*(82+288*k)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) := by
  let k := index314 j + 2^1024*t
  change ¬ (2^61 ∣ 56+216*k ∨
      ∃ g w : ℕ, 3*(82+288*k)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)
  intro old
  have old2 := row314_old_height_two old
  have ht := (table314 j).2.1
  have jl : j.val+1≤1024 := by have := j.isLt; omega
  have hh := (scaled_exact_iff 1 j.val _).mpr (lift_mod _ _ _ _ t jl ht)
  have e : 2^1*(23+81*k)=46+162*k := by norm_num; ring
  change ExactHeight (1+j.val) (2^1*(23+81*k)) at hh
  rw [e] at hh
  have kj : j.val=1 := by
    rcases lt_trichotomy (1+j.val) 2 with lt | eq | gt
    · exact False.elim (hh.2 ((Nat.pow_dvd_pow 2 (by omega)).trans old2.1))
    · omega
    · exact False.elim (old2.2 ((Nat.pow_dvd_pow 2 (by omega)).trans hh.1))
  have r : index314 j = 3 := by
    have eq : j=(1:Fin 21) := Fin.ext kj
    rw [eq]
    decide
  have factor : 128 ∣ (2:ℕ)^1024*t := dvd_mul_of_dvd_left
    (show (2:ℕ)^7 ∣ 2^1024 from Nat.pow_dvd_pow 2 (by decide)) _
  obtain ⟨u,hu⟩ := factor
  have kform : k=3+128*u := by dsimp [k]; rw [r,hu]
  rw [kform] at old
  exact not_old314_mod128 u old

end CollatzConjecture.ThreeEvenCoverHeightRepresentatives

#print axioms CollatzConjecture.ThreeEvenCoverHeightRepresentatives.row224
#print axioms CollatzConjecture.ThreeEvenCoverHeightRepresentatives.row303
#print axioms CollatzConjecture.ThreeEvenCoverHeightRepresentatives.row314
#print axioms CollatzConjecture.ThreeEvenCoverHeightRepresentatives.row314_representative_not_old
