import Collatz.Community.Ledger.ThreeRow314EvenShellJump
import Collatz.Community.Ledger.DeepTowerBinaryBudget
import Collatz.Community.Ledger.ThreeRow314ShellForm
import Collatz.Community.Ledger.NativeBottom1024
import Mathlib.Data.Nat.ModEq

/-!
# Finite binary comparisons and positive descent on even row-314 shells

The row hypothesis uses the original Three rank. Its remaining comparison is
between `4*u - 1` and `8*u - 1`, where `8*u = 3^(t+1)*n + 1`. The numerical
bound `47*u < B` holds for every eligible height and shell. When P 1 is true,
one-way binary implications with parameters strictly below B/2 give both
labels. Deriving those binary implications from the row's original callbacks
remains a separate hypothesis.

At the secondary dyadic clock K ≥ 4V+5 both labels can instead be paid
from the original rank itself. The result holds from V ≥ 46 for every even
height, and from V ≥ 24 for heights at least 16. The two clocks can be
realized simultaneously on arbitrarily large parents. A signed witness with
the same three exact equations enters different cycles.
-/

namespace CollatzConjecture.ThreeRow314EvenBinaryPrice

open Function ThreeRow314EvenFarShell ThreeRow314EvenShellJump

/-- The height equation gives both the individual cofactor bound and the
multiple-of-nine bound needed for the full finite certificate. -/
private theorem height_bounds (t k n : ℕ) (ht : 8 ≤ t) (h : 46+162*k = 2^(2*t)*n) :
    (3^(t+1)*n) % 9 = 0 ∧ 1048576*(3^(t+1)*n) < 177147*(82+288*k) ∧
    ∀ u : ℕ, 8*u = 3^(t+1)*n+1 → 47*u < 82+288*k := by
  obtain ⟨s,rfl⟩ : ∃ s, t = s+8 := ⟨t-8, by omega⟩
  let a := 3^s*n
  let d := 4^s*n
  have had : a ≤ d := Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by decide) s)
  have ea : 3^(s+8+1)*n = 19683*a := by dsimp [a]; ring
  have ed : 2^(2*(s+8))*n = 65536*d := by
    rw [pow_mul, show (2:ℕ)^2 = 4 by decide]
    dsimp [d]; ring
  rw [ea]
  rw [ed] at h
  refine ⟨by omega, by omega, ?_⟩
  intro u hu
  omega

/-- At the literal Below hypothesis of the even shell, the row comparison is
exactly one binary comparison with the indicated, strictly bounded parameter. -/
theorem shell_iff_binary {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (t k n V w : ℕ) (ht : 8 ≤ t) (h : 46+162*k = 2^(2*t)*n)
    (hV : 24 ≤ V) (hs : 3^(t+1)*n+1 = 2^V*w) (w1 : 1 ≤ w)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82+288*k)) :
    ∃ u : ℕ, 0 < u ∧ 8*u = 3^(t+1)*n+1 ∧ 47*u < 82+288*k ∧
      ((P (82+288*k) ↔ P (9*(82+288*k)-1)) ↔ (P (4*u-1) ↔ P (8*u-1))) := by
  obtain ⟨v,hv⟩ : ∃ v, V = v+3 := ⟨V-3, by omega⟩
  let u := 2^v*w
  have eu : 0 < u := Nat.mul_pos (Nat.pow_pos (by decide)) w1
  have e8 : 8*u = 2^V*w := by rw [hv]; dsimp [u]; ring
  have e4 : 4*u = 2^(V-1)*w := by rw [hv, show v+3-1 = v+2 by omega]; dsimp [u]; ring
  have budget := e8.trans hs.symm
  refine ⟨u, eu, budget, (height_bounds t k n ht h).2.2 u budget, ?_⟩
  have lo : P (4*u-1) ↔ P (3^(V-1)*w-1) := by
    rw [e4]; exact esc_iff hp (V-1) w w1
  have hi : P (8*u-1) ↔ P (3^V*w-1) := by
    rw [e8]; exact esc_iff hp V w w1
  exact (q314_even_shell_iff hp t k n V w ht h hV hs w1 below).trans (iff_congr lo.symm hi.symm)

/-- A positive invariant label at 1 and directed binary comparisons at
parameters 2*v < B suffice at every eligible shell of the original Three row. -/
theorem row_of_smaller_binary {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (t k n V w : ℕ) (ht : 8 ≤ t) (h : 46+162*k = 2^(2*t)*n)
    (hV : 24 ≤ V) (hs : 3^(t+1)*n+1 = 2^V*w) (w1 : 1 ≤ w)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82+288*k))
    (h1 : P 1)
    (binary : ∀ v : ℕ, 0 < v → 2*v < 82+288*k → P (4*v-1) → P (8*v-1)) :
    P (82+288*k) ↔ P (9*(82+288*k)-1) := by
  obtain ⟨u, hu, e8, _, compare⟩ := shell_iff_binary hp t k n V w ht h hV hs w1 below
  obtain ⟨divnine, height, _⟩ := height_bounds t k n ht h
  have paid (v : ℕ) (hv : 0 < v) (price : 177147*v ≤ 524288*(3^(t+1)*n)) :
      P (4*v-1) → P (8*v-1) := binary v hv (by omega)
  have all := DeepTowerBinaryBudget.label_below_nine_multiple hp (3^(t+1)*n) divnine h1 paid
  have lo : P (4*u-1) := all _ (by omega) (by omega)
  have hi : P (8*u-1) := all _ (by omega) (by omega)
  exact compare.mpr ⟨fun _ => hi, fun _ => lo⟩

/-- The first admissible height already exhibits a near-half shell on which
`48*u < B` fails. All values here are exact natural numbers. -/
theorem forty_eight_fails :
    ∃ t k n V w u : ℕ, 8 ≤ t ∧ 46+162*k = 2^(2*t)*n ∧ 24 ≤ V ∧
      3^(t+1)*n+1 = 2^V*w ∧ 1 ≤ w ∧ 3^(V-1)*w % 4 = 1 ∧
      8*u = 3^(t+1)*n+1 ∧ 82+288*k < 48*u := by
  refine ⟨8, 133002229785, 328771381, 25, 192857, 808900886528, ?_⟩
  decide +kernel

/-- A bound verified at one pair of clocks propagates. Raising V by one and
j by two multiplies the two sides by 27 and 32. An additional unit of j
multiplies them by 3 and 4. -/
private theorem secondary_factor_from (V₀ C V j : ℕ) (hV : V₀ ≤ V) (hj : 2*V+2 ≤ j)
    (base : 1024*3^(3*V₀+2) ≤ C*4^(2*V₀+2)*2^V₀) :
    1024*3^(j+V) ≤ C*4^j*2^V := by
  obtain ⟨r,hr⟩ : ∃ r, V=V₀+r := ⟨V-V₀,by omega⟩
  obtain ⟨z,hz⟩ : ∃ z, j=2*V+2+z := ⟨j-(2*V+2),by omega⟩
  have scale : (27:ℕ)^r*3^z ≤ 32^r*4^z :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) r) (Nat.pow_le_pow_left (by decide) z)
  calc 1024*3^(j+V) = (1024*3^(3*V₀+2))*(27^r*3^z) := by
         rw [show j+V=(3*V₀+2)+3*r+z by omega,Nat.pow_add,Nat.pow_add,Nat.pow_mul]
         ring
       _ ≤ (C*4^(2*V₀+2)*2^V₀)*(32^r*4^z) := Nat.mul_le_mul base scale
       _ = C*4^j*2^V := by
         have four : 4^j = 4^(2*V₀+2)*(16^r*4^z) := by
           rw [show j=(2*V₀+2)+2*r+z by omega,Nat.pow_add 4 ((2*V₀+2)+2*r) z,
             Nat.pow_add 4 (2*V₀+2) (2*r), Nat.pow_mul 4 2 r,show (4:ℕ)^2=16 by decide,Nat.mul_assoc]
         have two : 2^V = 2^V₀*2^r := by rw [hr,Nat.pow_add]
         rw [four,two,show (32:ℕ)^r = 16^r*2^r by rw [← Nat.mul_pow]]
         ring

/-- Exact ordinary reduction and coefficient bound for the upper arm of both
row normal forms. Here K = 2j+1+e is the number of available halvings. -/
private theorem upper_window_arithmetic (V w K j e a : ℕ) (hV : 0<V)
    (hc : 3^(V-1)*w=1+2^K*a) (hK : K=2*j+1+e) :
    3^V*w-1 = 2*(1+4^j*(3*2^e*a)) ∧
    (2*4^j)*(3^j*(3*2^e*a)) ≤ 3^(j+V)*w := by
  have expK : 2^K=2*4^j*2^e := by rw [hK,Nat.pow_add,Nat.pow_add,Nat.pow_mul]; ring
  have tower : 3^V*w=3*(3^(V-1)*w) := by
    rw [show V=V-1+1 by omega] at ⊢
    simp only [Nat.add_sub_cancel,Nat.pow_succ]
    ring
  constructor
  · rw [tower,hc,expK]
    have eq : 3*(1+2*4^j*2^e*a)=2*(1+4^j*(3*2^e*a))+1 := by ring
    omega
  · calc (2*4^j)*(3^j*(3*2^e*a)) = (3^j*3)*(2^K*a) := by rw [expK]; ring
         _ ≤ (3^j*3)*(3^(V-1)*w) := Nat.mul_le_mul_left _ (by omega)
         _ = 3^(j+V)*w := by rw [Nat.pow_add,Nat.mul_assoc (3^j) (3^V) w,tower]; ring

private theorem upper_window_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (V w K j e a : ℕ) (hV : 0<V) (hc : 3^(V-1)*w=1+2^K*a) (hK : K=2*j+1+e) :
    P (3^V*w-1) ↔ P (1+3^j*(3*2^e*a)) := by
  rw [(upper_window_arithmetic V w K j e a hV hc hK).1]
  have half := hp (2*(1+4^j*(3*2^e*a)))
  rw [ThreeRow314EvenFarShell.step_half] at half
  exact half.trans (ThreeRow314EvenFarShell.ladder_iff hp j (3*2^e*a))

/-- At the indicated variable second clock both reduced labels fall below
the original Three rank's native factor 1024. -/
private theorem secondary_fee (t k n V w K j e a : ℕ) (ht : 8 ≤ t)
    (hrow : 46+162*k = 2^(2*t)*n) (hV : 24 ≤ V) (hw : 0 < w)
    (hs : 3^(t+1)*n+1 = 2^V*w) (hc : 3^(V-1)*w = 1+2^K*a)
    (hK : K=2*j+1+e) (hj : 2*V+2 ≤ j) :
    1024*(1+3^(j+1)*2^e*a) < 82+288*k := by
  have ⟨_, ub, _⟩ := height_bounds t k n ht hrow
  have size : 2^24 ≤ 2^V*w :=
    (Nat.pow_le_pow_right (by decide) hV).trans (Nat.le_mul_of_pos_right _ hw)
  have parent : 1024+5*(2^V*w) < 82+288*k := by omega
  have work := (upper_window_arithmetic V w K j e a (by omega) hc hK).2
  rw [show 3^j*(3*2^e*a)=3^(j+1)*2^e*a by rw [Nat.pow_succ]; ring] at work
  have price : (2*4^j)*(1024*(3^(j+1)*2^e*a)) ≤ (2*4^j)*(5*(2^V*w)) := by
    calc (2*4^j)*(1024*(3^(j+1)*2^e*a)) = 1024*((2*4^j)*(3^(j+1)*2^e*a)) := by ring
         _ ≤ 1024*(3^(j+V)*w) := Nat.mul_le_mul_left _ work
         _ = (1024*3^(j+V))*w := by ring
         _ ≤ (10*4^j*2^V)*w := Nat.mul_le_mul_right _ (secondary_factor_from 24 10 V j hV hj (by decide +kernel))
         _ = (2*4^j)*(5*(2^V*w)) := by ring
  have small := Nat.le_of_mul_le_mul_left price (by positivity : 0<2*4^j)
  omega

/-- On every even row height, a second window with K ≥ 4V+5 pays both
endpoints from the original Below. The two shortcut clocks grow with K. -/
private theorem high_row_of_long_second_window {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (t k n V w K a : ℕ) (ht : 8 ≤ t) (hrow : 46+162*k = 2^(2*t)*n)
    (hV : 24 ≤ V) (hs : 3^(t+1)*n+1 = 2^V*w) (hw : 0 < w)
    (hc : 3^(V-1)*w = 1+2^K*a) (ha : 0<a) (hlong : 4*V+5 ≤ K)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82+288*k)) :
    P (82+288*k) ↔ P (9*(82+288*k)-1) := by
  let j := (K-1)/2
  let e := (K-1)%2
  have hK : K=2*j+1+e := by dsimp [j,e]; omega
  have hj : 2*V+2≤j := by dsimp [j]; omega
  let U := 1+3^(j+1)*2^e*a
  have hfee : 1024*U < 82+288*k := secondary_fee t k n V w K j e a ht hrow hV hw hs hc hK hj
  have haU : a ≤ U := by
    have he : 0 < 3^(j+1)*2^e := by positivity
    have hh := Nat.le_mul_of_pos_left a he
    dsimp [U]
    omega
  have both (x : ℕ) (hx : 0<x) (hxU : x ≤ U) : P x ↔ P 1 := by
    apply NativeBottom1024.native_interval hp below hx
    rw [ThreeOriginalPrices.rank_bottom _ (show TriplingNineStackedThree.Bottom (82+288*k) by
      unfold TriplingNineStackedThree.Bottom; omega)]
    omega
  have halve (l x : ℕ) : P (2^l*x) ↔ P x := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [show 2^(l+1)*x=2*(2^l*x) by ring]
      exact ((hp _).trans (by rw [step_half])).trans ih
  have lo : P (3^(V-1)*w-1) ↔ P 1 := by
    rw [hc,show 1+2^K*a-1=2^K*a by omega]
    exact (halve K a).trans (both a ha haU)
  have hh := upper_window_label hp V w K j e a (by omega) hc hK
  have hu : 1+3^j*(3*2^e*a)=U := by dsimp [U]; rw [Nat.pow_succ]; ring
  rw [hu] at hh
  have hi := hh.trans (both U (by dsimp [U]; omega) le_rfl)
  exact (q314_even_shell_iff hp t k n V w ht hrow hV hs hw below).mpr (lo.trans hi.symm)

/-- The two raw shell labels enter the original rank's native interval on every
even height once the primary and secondary dyadic runs are long enough. -/
private theorem raw_long_second_window_labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (t k n V w K a : ℕ) (hrow : 46+162*k = 2^(2*t)*n)
    (hV : 46 ≤ V) (hs : 3^(t+1)*n+1 = 2^V*w) (hw : 0<w)
    (hc : 3^(V-1)*w = 1+2^K*a) (hlong : 4*V+5 ≤ K)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82+288*k)) :
    (P (1+2^(V-2)*w) ↔ P 1) ∧ (P (3^V*w-1) ↔ P 1) := by
  have row : 46+162*k = 4^t*n := by simpa only [Nat.pow_mul] using hrow
  have height := Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by decide : 3≤4) t)
  have stack : 3^(t+1)*n = 3*(3^t*n) := by ring
  have size : 2^46 ≤ 2^V*w :=
    (Nat.pow_le_pow_right (by decide) hV).trans (Nat.le_mul_of_pos_right _ hw)
  have paid (x : ℕ) (price : 2048*x ≤ 2^V*w) : P (1+x) ↔ P 1 := by
    apply NativeBottom1024.native_interval hp below (by omega)
    rw [ThreeOriginalPrices.rank_bottom _ (show TriplingNineStackedThree.Bottom (82+288*k) by
      unfold TriplingNineStackedThree.Bottom; omega)]
    omega
  let r := (V-2)/2
  let d := (V-2)%2
  have hr : 22 ≤ r := by dsimp [r]; omega
  have hd : V-2 = 2*r+d := by dsimp [r,d]; omega
  have expL : 2^(V-2) = 4^r*2^d := by rw [hd,Nat.pow_add,Nat.pow_mul]
  have expV : 2^V = 4*(4^r*2^d) := by
    have eq : 2^V = 2^(V-2)*2^2 := by rw [← Nat.pow_add]; congr 1; omega
    rw [eq, expL]; ring
  have lowgap := (ThreeOriginalPrices.gap 512 22 r (by decide +kernel) hr).le
  have lowfee : 2048*(3^r*(2^d*w)) ≤ 2^V*w := by
    rw [expV]
    calc 2048*(3^r*(2^d*w)) = (512*3^r)*(4*(2^d*w)) := by ring
         _ ≤ 4^r*(4*(2^d*w)) := Nat.mul_le_mul_right _ lowgap
         _ = 4*(4^r*2^d)*w := by ring
  have low : P (1+2^(V-2)*w) ↔ P 1 := by
    rw [expL, Nat.mul_assoc]
    exact (ThreeRow314EvenFarShell.ladder_iff hp r (2^d*w)).trans (paid _ lowfee)
  let j := (K-1)/2
  let e := (K-1)%2
  have hK : K=2*j+1+e := by dsimp [j,e]; omega
  have hj : 2*V+2 ≤ j := by dsimp [j]; omega
  let x := 3^j*(3*2^e*a)
  have work := (upper_window_arithmetic V w K j e a (by omega) hc hK).2
  have price : 4^j*(2048*x) ≤ 4^j*(2^V*w) := by
    calc 4^j*(2048*x) = 1024*((2*4^j)*x) := by ring
         _ ≤ 1024*(3^(j+V)*w) := Nat.mul_le_mul_left _ work
         _ = (1024*3^(j+V))*w := by ring
         _ ≤ (4^j*2^V)*w := Nat.mul_le_mul_right _ (by simpa only [one_mul] using secondary_factor_from 46 1 V j hV hj (by decide +kernel))
         _ = 4^j*(2^V*w) := Nat.mul_assoc _ _ _
  have highfee := Nat.le_of_mul_le_mul_left price (by positivity : 0<4^j)
  exact ⟨low,(upper_window_label hp V w K j e a (by omega) hc hK).trans (paid x highfee)⟩

/-- The original row callback follows at all even heights, including the seven
positive even heights below 16. The displayed dyadic factors need not be exact. -/
private theorem row_of_raw_long_second_window {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (t k n V w K a : ℕ) (hrow : 46+162*k = 2^(2*t)*n)
    (hV : 46 ≤ V) (hs : 3^(t+1)*n+1 = 2^V*w) (hw : 0<w)
    (hc : 3^(V-1)*w = 1+2^K*a) (hlong : 4*V+5 ≤ K)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82+288*k)) :
    P (82+288*k) ↔ P (9*(82+288*k)-1) := by
  have ⟨lo,hi⟩ := raw_long_second_window_labels hp t k n V w K a hrow hV hs hw hc hlong below
  have row : 46+162*k=4^t*n := by simpa only [Nat.pow_mul] using hrow
  exact (ThreeRow314ShellForm.q314_even_shell_form hp k n t V w row hs hw (by omega)).mpr
    (lo.trans hi.symm)


/-- An input-dependent second dyadic window pays the even row at the original
Three rank. All even heights work at V ≥ 46. At height 2t ≥ 16, V ≥ 24 suffices. -/
theorem row_of_long_second_window {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (t k n V w K a : ℕ) (hrow : 46+162*k=2^(2*t)*n) (hs : 3^(t+1)*n+1=2^V*w)
    (hw : 0<w) (hc : 3^(V-1)*w=1+2^K*a) (ha : 0<a) (hlong : 4*V+5 ≤ K)
    (range : (8≤t ∧ 24≤V) ∨ 46≤V)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82+288*k)) :
    P (82+288*k) ↔ P (9*(82+288*k)-1) := by
  rcases range with ⟨ht,hV⟩ | hV
  · exact high_row_of_long_second_window hp t k n V w K a ht hrow hV hs hw hc ha hlong below
  · exact row_of_raw_long_second_window hp t k n V w K a hrow hV hs hw hc hlong below

/-- Two progressions with coprime positive steps meet beyond both starting terms. -/
private theorem meet_progressions {A B : ℕ} (h : A.Coprime B) (hA : 0<A) (hB : 0<B)
    (l r : ℕ) : ∃ i j : ℕ, l+A*i=r+B*j := by
  obtain ⟨z,zl,zr⟩ := Nat.chineseRemainder h l r
  let x := z + A*B*(l+r)
  have hx : l+r ≤ x := by
    have := Nat.le_mul_of_pos_left (l+r) (Nat.mul_pos hA hB)
    dsimp [x]; omega
  have zx : z≤x := by dsimp [x]; omega
  have za : z ≡ x [MOD A] :=
    (Nat.modEq_iff_exists_eq_add zx).mpr ⟨B*(l+r),by dsimp [x]; ring⟩
  have zb : z ≡ x [MOD B] :=
    (Nat.modEq_iff_exists_eq_add zx).mpr ⟨A*(l+r),by dsimp [x]; ring⟩
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_exists_eq_add (show l≤x by omega)).mp (zl.symm.trans za)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add (show r≤x by omega)).mp (zr.symm.trans zb)
  exact ⟨i,j,hi.symm.trans hj⟩

/-- At every permitted height and shell depth, the exact secondary clock K has
arbitrarily large row indices. In particular the family exists for K≥4V+5. -/
theorem row314_clocks_cofinal (t V K M : ℕ) (ht : 1≤t) (_hV : 1≤V) (hK : 1≤K) :
    ∃ k n w a : ℕ, M≤k ∧ 0<n ∧ 0<w ∧ 0<a ∧ w%2=1 ∧ a%2=1 ∧
      46+162*k=2^(2*t)*n ∧ 3^(t+1)*n+1=2^V*w ∧ 3^(V-1)*w=1+2^K*a := by
  let A : ℕ := 2^(2*t-1)
  let B : ℕ := 3^(t+1)
  let C : ℕ := 3^(V-1)
  let D : ℕ := 2^V
  let H : ℕ := 2^(K+1)
  have a81 : A.Coprime 81 := (show Nat.Coprime 2 81 by decide).pow_left _
  have ch : C.Coprime H := ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have joint : (81*B).Coprime (D*H) := by
    have oddB : (81*B).Coprime 2 := (show Nat.Coprime 81 2 by decide).mul_left
      ((show Nat.Coprime 3 2 by decide).pow_left _)
    exact (oddB.pow_right _).mul_right (oddB.pow_right _)
  obtain ⟨n₀,k₀,hn⟩ := meet_progressions a81 (by dsimp [A]; positivity) (by decide) 0 (23+81*M)
  obtain ⟨w₀,j₀,hw⟩ := meet_progressions ch (by dsimp [C]; positivity) (by dsimp [H]; positivity)
    0 (1+2^K)
  obtain ⟨r,s,hr⟩ := meet_progressions joint (by dsimp [B]; positivity)
    (by dsimp [D,H]; positivity) (B*n₀+1) (D*w₀)
  simp only [zero_add] at hn hw
  have n₀pos : 0<n₀ := Nat.pos_of_mul_pos_left (by rw [hn]; positivity)
  have w₀pos : 0<w₀ := Nat.pos_of_mul_pos_left (by rw [hw]; positivity)
  let n := n₀+81*r
  let w := w₀+H*s
  let a := 1+2*(j₀+C*s)
  have hA : 2^(2*t)=2*A := by
    have e : 2*t=(2*t-1)+1 := by omega
    calc
      (2:ℕ)^(2*t) = 2^(2*t-1+1) := congrArg (2^·) e
      _ = 2*A := by dsimp [A]; rw [pow_succ]; ring
  have hH : H=2*2^K := by dsimp [H]; rw [pow_succ]; ring
  have clockEq : C*w=1+2^K*a := by
    dsimp [w,a]
    rw [Nat.mul_add,hw,hH]; ring
  have wodd : Odd (C*w) := by
    rw [clockEq]
    obtain ⟨j,rfl⟩ : ∃ j, K=j+1 := ⟨K-1,by omega⟩
    refine ⟨2^j*a,?_⟩
    rw [pow_succ]; ring
  refine ⟨M+k₀+A*r,n,w,a,by omega,by dsimp [n]; omega,by dsimp [w]; omega,
    by dsimp [a]; omega,Nat.odd_iff.mp (Nat.odd_mul.mp wodd).2,by dsimp [a]; omega,?_,?_,clockEq⟩
  · rw [hA]; dsimp [n]
    calc
      46+162*(M+k₀+A*r) = 2*(23+81*M+81*k₀)+162*(A*r) := by ring
      _ = 2*A*(n₀+81*r) := by rw [←hn]; ring
  · change B*(n₀+81*r)+1 = D*(w₀+H*s)
    linear_combination hr

/-- The shortcut map on the signed integers, used for the negative control. -/
def signedShortcut (x : ℤ) : ℤ :=
  if x % 2 = 0 then x/2 else (3*x+1)/2

private abbrev Five (x : ℤ) := x = -5 ∨ x = -7 ∨ x = -10

private abbrev Other (x : ℤ) := x = -1 ∨ x = -17 ∨ x = -25 ∨ x = -37 ∨ x = -55 ∨ x = -82 ∨ x = -41 ∨ x = -61 ∨ x = -91 ∨ x = -136 ∨ x = -68 ∨ x = -34

private theorem five_next (x : ℤ) (h : Five x) : Five (signedShortcut x) := by
  rcases h with h|h|h <;> subst x <;> decide

private theorem other_next (x : ℤ) (h : Other x) : Other (signedShortcut x) := by
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> decide

private def Mark (x : ℤ) := ∃ i : ℕ, Five (signedShortcut^[i] x)

private theorem mark_step (x : ℤ) : Mark x ↔ Mark (signedShortcut x) := by
  constructor
  · rintro ⟨i,h⟩
    cases i with
    | zero => exact ⟨0, five_next x h⟩
    | succ i => exact ⟨i,by simpa only [Function.iterate_succ_apply] using h⟩
  · rintro ⟨i,h⟩
    exact ⟨i+1,by simpa only [Function.iterate_succ_apply] using h⟩

private theorem mark_time (i : ℕ) (x : ℤ) : Mark x ↔ Mark (signedShortcut^[i] x) := by
  induction i generalizing x with
  | zero => exact Iff.rfl
  | succ i ih => rw [Function.iterate_succ_apply]; exact (mark_step x).trans (ih _)

private theorem not_marked (x : ℤ) (h : Other x) : ¬Mark x := by
  rintro ⟨i,hi⟩
  have other (k : ℕ) : Other (signedShortcut^[k] x) := by
    induction k with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply']; exact other_next _ ih
  have o := other i
  unfold Five at hi
  unfold Other at o
  omega

set_option maxRecDepth 12000 in
/-- At the first allowed height and V = 24, K = 101, the identical row and
clock equations have negative solutions. Both comparisons distinguish signed
cycles even when the absolute sizes of both reduced labels fit the budget. -/
theorem negative_long_window :
    ∃ k n w a : ℤ, n<0 ∧ w<0 ∧ a<0 ∧ w%2=1 ∧ a%2=1 ∧
      46+162*k=2^16*n ∧ 3^9*n+1=2^24*w ∧ 3^23*w=1+2^101*a ∧
      1024*|a| < |82+288*k| ∧ 1024*|1+3^51*a| < |82+288*k| ∧
      ∃ P : ℤ → Prop, (∀ x, P x ↔ P (signedShortcut x)) ∧
        (¬ P (82+288*k) ∧ P (9*(82+288*k)-1)) ∧
        (¬ P (3^23*w-1) ∧ P (3^24*w-1)) := by
  let k : ℤ := -235379822452758918872770551760953573312487
  let n : ℤ := -581840991780806653707715292133704816843
  let w : ℤ := -682614817692137799556789403859836573
  let a : ℤ := -25347492771423311
  have ref5 : Mark (-5) := ⟨0,Or.inl rfl⟩
  have exclude1 : ¬ Mark (-1) := not_marked _ (Or.inl rfl)
  have exclude17 : ¬ Mark (-17) := not_marked _ (Or.inr (Or.inl rfl))
  refine ⟨k,n,w,a,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,Mark,mark_step,?_,?_⟩
  · have f : signedShortcut^[564] (82+288*k) = -1 := by decide +kernel
    have g : signedShortcut^[839] (9*(82+288*k)-1) = -5 := by decide +kernel
    exact ⟨fun q => exclude1 (f ▸ (mark_time _ _).mp q), (mark_time _ _).mpr (g.symm ▸ ref5)⟩
  · have f : signedShortcut^[378] (3^23*w-1) = -17 := by decide +kernel
    have g : signedShortcut^[795] (3^24*w-1) = -5 := by decide +kernel
    exact ⟨fun q => exclude17 (f ▸ (mark_time _ _).mp q), (mark_time _ _).mpr (g.symm ▸ ref5)⟩

#print axioms row_of_long_second_window
#print axioms row314_clocks_cofinal
#print axioms negative_long_window
#print axioms shell_iff_binary
#print axioms forty_eight_fails
#print axioms row_of_smaller_binary

end CollatzConjecture.ThreeRow314EvenBinaryPrice
