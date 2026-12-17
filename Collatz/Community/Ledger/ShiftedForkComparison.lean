import Collatz.Community.Ledger.FirstVisitThird
import Collatz.Community.Ledger.InverseForkAtPhase

/-!
C4's two companions and C9's visit bounds apply to the same clock.
Use the shifted coordinate x+1 to absorb the +2 in the larger companion.
The inverse words, odd run and meeting dates have no length bounds.
-/
namespace CollatzConjecture.ShiftedForkComparison
open Function Q5InversePrefix InverseForkAtPhase CommonContinuation FirstVisitThird
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The odd branch preserves x+1 up to scaling, the even branch adds slack. -/
theorem offset_bound (w : List Bool) : mul3 w ≤ offset w + 2^w.length := by
  induction w with
  | nil => simp [mul3,offset]
  | cons b w ih =>
    have : 0 < (2:ℕ)^w.length := by positivity
    cases b <;> simp only [mul3,offset,List.length_cons,pow_succ] <;> omega

/-- Multiply the unshifted bound by x+1 and use n ≤ x. -/
theorem shifted {n h : ℕ} (hn : 3*2^69 ≤ n) (hi : SimpleInside n h)
    (hno : ¬MeetsSmaller n) :
    3*2^h*(shortcutStep^[h] n+1) < 4*3^shortcutOddCount h n*(n+1) := by
  have hp := top_price hn hno hi
  rw [price,div_lt_iff₀ (gain_pos _ _),gain_formula,←mul_div_assoc,
    lt_div_iff₀ (by positivity)] at hp
  have hd : 3*2^h*shortcutStep^[h] n < 4*3^shortcutOddCount h n*n := by
    have he : (3:ℝ)*2^h*(shortcutStep^[h] n:ℝ) < 4*3^shortcutOddCount h n*n := by
      linarith only [hp]
    exact_mod_cast he
  have hx := ((self (show 0<n by omega)).future h).floor hno
  have hs : (3:ℕ)*2^h < 4*3^shortcutOddCount h n :=
    Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left _ hx).trans_lt hd)
  rw [mul_add,mul_one,mul_add (4*_) n,mul_one]
  exact Nat.add_lt_add hd hs

/-- At a linked value y, compare the gain of any affine inverse word
with the shifted size ratio B/A. This handles an empty word as well. -/
theorem linked_word {n h y A B : ℕ} (w : List Bool)
    (hn : 3*2^69 ≤ n) (hi : SimpleInside n h)
    (hy : Linked n y) (hb : 0<B)
    (hr : A*(y+1) ≤ B*(shortcutStep^[h] n+1)) (hw : Fits w y)
    (hg : 4*B*2^w.length*3^shortcutOddCount h n ≤ 3*A*2^h*mul3 w) :
    MeetsSmaller n := by
  by_contra hno
  obtain ⟨m,hm,ht,he⟩ := realize w y hy.1 hw
  have hnm := (hy.join (show Linked y m from ⟨hm,0,w.length,ht.symm⟩)).floor hno
  have hshift : mul3 w*(m+1) ≤ 2^w.length*(y+1) := by
    rw [mul_add,mul_one,mul_add (2^w.length),mul_one,←he]
    have := offset_bound w
    omega
  have hm' := (Nat.mul_le_mul_left (mul3 w) (Nat.succ_le_succ hnm)).trans hshift
  have hc : 3*A*2^h*mul3 w*(n+1) < 3*A*2^h*mul3 w*(n+1) := by
    calc
      _ = (3*A*2^h)*(mul3 w*(n+1)) := by ring
      _ ≤ (3*A*2^h)*(2^w.length*(y+1)) := Nat.mul_le_mul_left _ hm'
      _ = (3*2^h*2^w.length)*(A*(y+1)) := by ring
      _ ≤ (3*2^h*2^w.length)*(B*(shortcutStep^[h] n+1)) := Nat.mul_le_mul_left _ hr
      _ = (B*2^w.length)*(3*2^h*(shortcutStep^[h] n+1)) := by ring
      _ < (B*2^w.length)*(4*3^shortcutOddCount h n*(n+1)) :=
        Nat.mul_lt_mul_of_pos_left (shifted hn hi hno) (by positivity)
      _ = (4*B*2^w.length*3^shortcutOddCount h n)*(n+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hg
  exact (lt_irrefl _ hc)

theorem direct {n h : ℕ} (w : List Bool) (hn : 3*2^69 ≤ n) (hi : SimpleInside n h)
    (hw : Fits w (shortcutStep^[h] n))
    (hg : 4*2^w.length*3^shortcutOddCount h n ≤ 3*2^h*mul3 w) :
    MeetsSmaller n := by
  apply linked_word (A:=1) (B:=1) w hn hi ((self (by omega : 0<n)).future h)
    (by norm_num) le_rfl hw
  simpa only [mul_one] using hg

/-- For either exit after the current run, a different inverse word can pay.
Neither the following parity nor the length of the run has to be given. -/
theorem either_word {n h x v : ℕ} (u w : List Bool)
    (hn : 3*2^69 ≤ n) (hi : SimpleInside n h)
    (hx : shortcutStep^[h] n = x) (hv : x=2*v+1)
    (hu : Fits u v) (hw : Fits w (3*x+2))
    (hp : 2*2^u.length*3^shortcutOddCount h n ≤ 3*2^h*mul3 u)
    (hq : 4*2^w.length*3^shortcutOddCount h n ≤ 2^h*mul3 w) :
    MeetsSmaller n := by
  have hl : Linked n x := hx ▸ (self (show 0<n by omega)).future h
  by_cases hf : v=0
  · by_contra hno
    have := hl.floor hno
    omega
  rcases alternative x v hv with ⟨i,hi'⟩|⟨b,hb⟩
  · have hlv : Linked n v := hl.join ⟨by omega,i+1,i,hi'.symm⟩
    apply linked_word (A:=2) (B:=1) u hn hi hlv (by norm_num) _ hu
    · linarith only [hp]
    · rw [hx]; omega
  · have hly : Linked n (3*x+2) := hl.join ⟨by omega,b+2,b+2,(fork_run x b hb).symm⟩
    apply linked_word (A:=1) (B:=3) w hn hi hly (by norm_num) _ hw
    · linarith only [hq]
    · rw [hx]; omega

/-- At low gain the current value is below twice the original start.
Under nonmerger it has to be odd. Its next even step must be followed by
an odd one, regardless of how many intervening odd letters there are. -/
theorem low_exit {n h : ℕ} (hn : 3*2^69 ≤ n) (hi : SimpleInside n h)
    (hno : ¬MeetsSmaller n) (hg : 2*3^shortcutOddCount h n ≤ 3*2^h) :
    let x := shortcutStep^[h] n
    ¬Even x ∧ x<2*n ∧ ∃ b : ℕ, Exit x b := by
  let x := shortcutStep^[h] n
  have hl : Linked n x := (self (show 0<n by omega)).future h
  have hx := hl.floor hno
  have hx2 : x < 2*n := by
    have hp := top_price hn hno hi
    rw [price,div_lt_iff₀ (gain_pos _ _),gain_formula,←mul_div_assoc,
      lt_div_iff₀ (by positivity)] at hp
    have hd : 3*2^h*x < 4*3^shortcutOddCount h n*n := by
      have he : (3:ℝ)*2^h*(shortcutStep^[h] n:ℝ) < 4*3^shortcutOddCount h n*n := by
        linarith only [hp]
      exact_mod_cast he
    have hv := Nat.mul_le_mul_right (2*n) hg
    have hu : 3*2^h*x < 3*2^h*(2*n) := by linarith only [hd,hv]
    exact Nat.lt_of_mul_lt_mul_left hu
  have ho : ¬Even x := by
    intro he
    have ht : n ≤ shortcutStep x := (hl.future 1).floor hno
    rw [shortcutStep,ite_eq_left he] at ht
    omega
  change ¬Even x ∧ x<2*n ∧ ∃ b : ℕ, Exit x b
  refine ⟨ho,hx2,?_⟩
  have he : x=2*(x/2)+1 := by rw [Nat.even_iff] at ho; omega
  rcases alternative x (x/2) he with ⟨i,hit⟩|alt
  · have hv : Linked n (x/2) := hl.join ⟨by omega,i+1,i,hit.symm⟩
    have := hv.floor hno
    omega
  · exact alt

/-- A further gain restriction forces a single residue at all positive dates. -/
theorem low_residue {n h : ℕ} (hn : 3*2^69 ≤ n) (hi : SimpleInside n h)
    (hno : ¬MeetsSmaller n) (hp : 0<h)
    (hg : 8*3^shortcutOddCount h n ≤ 9*2^h) : shortcutStep^[h] n % 6 = 1 := by
  have ho := (low_exit hn hi hno (by omega)).1
  rw [Nat.even_iff] at ho
  have hnodd : ¬Even n := fun e => hno (meetsSmaller_of_even (by omega) e)
  have hu : shortcutStep^[h] n % 3 ≠ 0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact VisitShellCompression.unit_after_odd hnodd i
  have hh : shortcutStep^[h] n % 3 ≠ 2 := by
    intro ha
    apply hno
    apply FirstVisitThird.ternary (a:=1) (b:=0) hn hi (by norm_num)
    · simp only [pow_zero,pow_one,one_mul]; omega
    · simp only [add_zero,pow_one]; linarith only [hg]
  omega

theorem paired_halves {n i : ℕ} (hu : shortcutStep^[i] n % 3 = 2) (d : ℕ)
    (he : ∀ j < 2*d, Even (shortcutStep^[i+j] n)) :
    shortcutStep^[i+2*d] n % 3 = 2 := by
  induction d with
  | zero => simpa using hu
  | succ d ih =>
    have hb := ih (fun j hj => he j (by omega))
    have hv := he (2*d) (by omega)
    have hw := he (2*d+1) (by omega)
    rw [←Nat.add_assoc] at hw
    have e1 : shortcutStep^[i+2*d+1] n = shortcutStep^[i+2*d] n / 2 := by
      rw [iterate_succ_apply',shortcutStep,ite_eq_left hv]
    have e2 : shortcutStep^[i+2*(d+1)] n = shortcutStep^[i+2*d+1] n / 2 := by
      rw [show i+2*(d+1) = i+2*d+1+1 by omega,iterate_succ_apply',shortcutStep,ite_eq_left hw]
    rw [Nat.even_iff] at hv hw
    omega

/-- A parity-only obstruction at any positive date ending in one odd
and an even number of halvings. No bound on the tail length is needed. -/
theorem even_tail {n i d : ℕ} (hn : 3*2^69 ≤ n)
    (hi : SimpleInside n (i+1+2*d)) (ho : ¬Even (shortcutStep^[i] n))
    (he : ∀ j < 2*d, Even (shortcutStep^[i+1+j] n))
    (hg : 8*3^shortcutOddCount (i+1+2*d) n ≤ 9*2^(i+1+2*d)) :
    MeetsSmaller n := by
  by_contra hno
  have hf := low_residue hn hi hno (by omega) hg
  have hx : shortcutStep^[i+1] n % 3 = 2 := by
    rw [iterate_succ_apply',shortcutStep,ite_eq_right ho]
    rw [Nat.even_iff] at ho
    omega
  have := paired_halves hx d he
  omega

#print axioms shifted
#print axioms linked_word
#print axioms direct
#print axioms either_word
#print axioms low_exit
#print axioms low_residue
#print axioms even_tail
end CollatzConjecture.ShiftedForkComparison
