import Collatz.Community.Ledger.CompositeProtectedResidualScope

/-!
Two shortcut paths with unequal initial clocks. A signed affine comparison
is updated using only the source parity. The two odd multipliers need not
stay in the same order. Acceptance is preserved by every binary lift.

Credit to the earlier all-odd, half-companion and phase constructions.
Here the comparison can survive an arbitrary sequence of reversals after
the first single even step. No external computation is an assumption.
-/
namespace CollatzConjecture.SignedAffinePairMerger
open Function ProtectedRunReturnAlgebra BalancedAlternatingDonors
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure State where
  a : ℤ
  b : ℤ
  d : ℤ
  deriving DecidableEq

def Link (s : State) (x y : ℕ) : Prop :=
  s.a % 2 = 1 ∧ s.b % 2 = 1 ∧ s.a * (x : ℤ) = s.b * (y : ℤ) + s.d

def move (s : State) (e : ℤ) : State :=
  let f := (e - s.d) % 2
  let u := 1 + 2*e
  let v := 1 + 2*f
  ⟨v*s.a, u*s.b, (u*v*s.d + v*s.a*e - u*s.b*f)/2⟩

def run : ℕ → ℕ → State → State
  | 0, _, s => s
  | j+1, x, s => run j (shortcutStep x) (move s ((x : ℤ) % 2))

def accepted (s : State) : Bool := decide (s.a = s.b ∧ s.d = 0)

theorem bit_forced {s : State} {x y : ℕ} (h : Link s x y) :
    (((x : ℤ) % 2) - s.d) % 2 = (y : ℤ) % 2 := by
  obtain ⟨ha,hb,he⟩ := h
  have h1 := congrArg (fun z : ℤ => z % 2) he
  change (s.a*(x:ℤ))%2 = (s.b*(y:ℤ)+s.d)%2 at h1
  rw [Int.mul_emod,ha,one_mul,Int.emod_emod,Int.add_emod,
    Int.mul_emod,hb,one_mul,Int.emod_emod] at h1
  omega

private theorem shortcut_bit (x : ℕ) :
    2 * (shortcutStep x : ℤ) =
      (1+2*((x : ℤ)%2)) * (x : ℤ) + ((x : ℤ)%2) := by
  have ht := two_mul_step x
  by_cases h : Even x
  · rw [ite_eq_left h] at ht
    rw [Nat.even_iff] at h
    rw [show (x:ℤ)%2=0 by omega]
    omega
  · rw [ite_eq_right h] at ht
    rw [Nat.even_iff] at h
    rw [show (x:ℤ)%2=1 by omega]
    omega

theorem move_link {s : State} {x y : ℕ} (h : Link s x y) :
    Link (move s ((x : ℤ)%2)) (shortcutStep x) (shortcutStep y) := by
  have hf := bit_forced h
  obtain ⟨ha,hb,he⟩ := h
  unfold Link move
  dsimp only
  rw [hf]
  refine ⟨?_,?_,?_⟩
  · rw [Int.mul_emod,ha]
    omega
  · rw [Int.mul_emod,hb]
    omega
  · let e := (x : ℤ)%2
    let f := (y : ℤ)%2
    let u := 1+2*e
    let v := 1+2*f
    have hx : 2 * (shortcutStep x : ℤ) = u*(x:ℤ)+e := shortcut_bit x
    have hy : 2 * (shortcutStep y : ℤ) = v*(y:ℤ)+f := shortcut_bit y
    have h2 : 2*(v*s.a*(shortcutStep x : ℤ) - u*s.b*(shortcutStep y : ℤ)) =
        u*v*s.d + v*s.a*e - u*s.b*f := by
      linear_combination v*s.a*hx - u*s.b*hy + u*v*he
    change v*s.a*(shortcutStep x : ℤ) = u*s.b*(shortcutStep y : ℤ) +
      (u*v*s.d + v*s.a*e - u*s.b*f)/2
    omega

theorem run_link (j : ℕ) {s : State} {x y : ℕ} (h : Link s x y) :
    Link (run j x s) (shortcutStep^[j] x) (shortcutStep^[j] y) := by
  induction j generalizing s x y with
  | zero => exact h
  | succ j ih =>
    rw [run,iterate_succ_apply,iterate_succ_apply]
    exact ih (move_link h)

theorem run_meeting (j x y : ℕ) (s : State) (h : Link s x y)
    (hc : accepted (run j x s) = true) :
    shortcutStep^[j] x = shortcutStep^[j] y := by
  obtain ⟨ha,_,he⟩ := run_link j h
  simp only [accepted,decide_eq_true_eq] at hc
  rw [hc.2,add_zero,← hc.1] at he
  exact_mod_cast (mul_left_cancel₀ (show (run j x s).a ≠ 0 by omega) he)

/-- Neither an equal starting clock nor an equal final ordinary clock is needed. -/
theorem signed_merger (n m p q j : ℕ) (s : State) (hp : 0 < m) (hs : m < n)
    (h : Link s (shortcutStep^[p] n) (shortcutStep^[q] m))
    (hc : accepted (run j (shortcutStep^[p] n) s) = true) : MeetsSmaller n := by
  have he := run_meeting j _ _ _ h hc
  rw [← iterate_add_apply,← iterate_add_apply] at he
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (j+p) n
  obtain ⟨k,hk⟩ := exists_collatzIterate_eq_shortcutIterate (j+q) m
  exact ⟨m,i,k,hp,hs,hi.trans (he.trans hk.symm)⟩

/-- Every lift gives the same source parity word, hence the same pair state. -/
theorem run_lift (j x t : ℕ) (s : State) :
    run j (x + 2^j*t) s = run j x s := by
  induction j generalizing x t s with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ,show x+2^j*2*t=x+2*(2^j*t) by ring]
    have he : Even (x+2*(2^j*t)) ↔ Even x := by simp only [Nat.even_iff]; omega
    have hr : ((↑(x+2*(2^j*t)) : ℤ)%2) = (x:ℤ)%2 := by omega
    have hx : shortcutStep (x+2*(2^j*t)) =
        shortcutStep x + 2^j*((if Even x then 1 else 3)*t) := by
      simp only [shortcutStep,he]
      split_ifs <;> ring_nf <;> omega
    rw [run,run,hr,hx,ih]

def initial (b : ℕ) : State := ⟨1,3^b,3^b-1⟩

theorem initial_link (a b u : ℕ) (hu : 0 < u) :
    Link (initial b) (3^(a+b)*u-1) (3^a*u-1) := by
  have h1 : 0 < 3^(a+b)*u := by positivity
  have h2 : 0 < 3^a*u := by positivity
  have ho : Odd ((3:ℤ)^b) := (show Odd (3:ℤ) by decide).pow
  obtain ⟨l,hl⟩ := ho
  refine ⟨by rfl,show (3:ℤ)^b % 2 = 1 by omega,?_⟩
  rw [Nat.cast_sub h1,Nat.cast_sub h2]
  simp only [initial,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,pow_add]
  ring

/-- A single signed comparison covers all run lengths and all later clocks. -/
theorem rise_merger (a b u j : ℕ) (hb : 0 < b) (hu : 1 < u)
    (hc : accepted (run j (3^(a+b)*u-1) (initial b)) = true) :
    MeetsSmaller (2^(a+b)*u-1) := by
  have hu0 : 0 < u := by omega
  have hs : 2^a*u < 2^(a+b)*u := by
    exact Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide) (show a<a+b by omega)) hu0
  have hp : u ≤ 2^a*u := Nat.le_mul_of_pos_left u (by positivity)
  apply signed_merger _ (2^a*u-1) (a+b) a j (initial b) (by omega) (by omega)
  · rw [all_odd_prefix _ _ hu0, all_odd_prefix _ _ hu0]
    exact initial_link a b u hu0
  · rw [all_odd_prefix _ _ hu0]
    exact hc

def pass (b l r : ℕ) : Bool :=
  accepted (run (l+3) (3^46*(8*r+3)-1) (initial b))

theorem protected_class (a b l r : ℕ) (ht : a+b=46) (hb : 0 < b)
    (hc : pass b l r = true) (t : ℕ) :
    MeetsSmaller (2^46*(8*(r+2^l*t)+3)-1) := by
  have he : 3^46*(8*(r+2^l*t)+3)-1 =
      3^46*(8*r+3)-1 + 2^(l+3)*(3^46*t) := by
    rw [pow_add]
    have h : 0 < 3^46*(8*r+3) := by positivity
    have h' : 3^46*(8*(r+2^l*t)+3)=3^46*(8*r+3)+2^l*2^3*(3^46*t) := by ring
    omega
  have hrun : accepted (run (l+3) (3^46*(8*(r+2^l*t)+3)-1) (initial b)) = true := by
    rw [he,run_lift]
    exact hc
  rw [← ht] at hrun ⊢
  exact rise_merger a b _ _ hb (by omega) hrun

theorem protected_eight (t : ℕ) : MeetsSmaller (2^46*(8*(8+32*t)+3)-1) :=
  protected_class 45 1 5 8 rfl (by decide) (by decide) t

/-- The protected q = 17 (mod 27) sector survives every built-in shortcut. -/
theorem sector_candidate (q : ℕ) (hq : q%27=17) :
    MixedShortcutCandidate (2^46*(8*q+3)-1) := by
  let n := 2^46*(8*q+3)-1
  have ha : n%27=18 := by unfold n; omega
  have hb : n%4096=4095 := by unfold n; omega
  have h16 : n%16=15 := by rw [← Nat.mod_mod_of_dvd n (by decide : 16∣4096),hb]
  have h64 : n%64=63 := by rw [← Nat.mod_mod_of_dvd n (by decide : 64∣4096),hb]
  have h9 : n%9=0 := by rw [← Nat.mod_mod_of_dvd n (by decide : 9∣27),ha]
  have exclude (v r : ℕ) (hv : 27 ∣ v) (hr : r%27 ≠ 18) : n%v ≠ r := by
    intro hit
    apply hr
    rw [← hit,Nat.mod_mod_of_dvd n hv,ha]
  change MixedShortcutCandidate n
  refine ⟨?_,?_,?_⟩
  · exact ⟨Or.inr (Or.inr h16), Or.inl h9, exclude _ _ (by decide) (by decide),
      exclude _ _ (by decide) (by decide),exclude _ _ (by decide) (by decide),
      exclude _ _ (by decide) (by decide)⟩
  · rw [hb]
    exact CompositeProtectedResidualScope.no_short_descent_allodd 12
  · intro c hmem hit
    have htest : additionalShortcutMergers.all (fun z => decide
        ((27 ∣ z.modulus ∧ z.residue%27 ≠ 18) ∨ (16 ∣ z.modulus ∧ z.residue%16 ≠ 15)
         ∨ (64 ∣ z.modulus ∧ z.residue%64 ≠ 63))) = true := by decide +kernel
    have h := of_decide_eq_true (List.all_eq_true.mp htest c hmem)
    rcases h with h|h|h
    · have hh := Nat.mod_mod_of_dvd n h.1
      rw [hit,ha] at hh
      exact h.2 hh
    · have hh := Nat.mod_mod_of_dvd n h.1
      rw [hit] at hh
      exact h.2 (hh.trans h16)
    · have hh := Nat.mod_mod_of_dvd n h.1
      rw [hit] at hh
      exact h.2 (hh.trans h64)

theorem sector_closed (a b l r t : ℕ) (ht : a+b=46) (hb : 0 < b)
    (hc : pass b l r = true) (h : (r+2^l*t)%27=17) :
    let n := 2^46*(8*(r+2^l*t)+3)-1
    MixedShortcutCandidate n ∧ MeetsSmaller n :=
  ⟨sector_candidate _ h,protected_class a b l r ht hb hc t⟩

theorem sector_584 (j : ℕ) :
    let n := 2^46*(8*(584+864*j)+3)-1
    MixedShortcutCandidate n ∧ MeetsSmaller n := by
  refine ⟨sector_candidate _ (by omega),?_⟩
  rw [show 584+864*j=8+32*(18+27*j) by omega]
  exact protected_eight _

/-- The first short classes and sample larger clock differences. -/
def shortClasses : List (ℕ × ℕ × ℕ) :=
  [(1,5,8),(1,6,48),(1,7,20),(1,7,96),(1,8,128),(1,8,214),(1,8,244),
   (1,9,52),(1,9,64),(1,9,292),(1,9,406),(1,10,22),(1,10,436),(1,10,502),
   (1,10,704),(1,10,892),(1,10,932),(1,10,1022),(1,11,124),(1,11,678),
   (1,11,758),(1,11,792),(1,11,919),(1,11,938),(1,11,1278),(1,11,1472),
   (3,11,1496),(1,11,1646),(1,11,1700),(1,11,1716),(1,11,1814),(1,11,2020),
   (5,15,1366),(7,19,414168)]

private theorem short_pass :
    shortClasses.all (fun z => decide (0<z.1 ∧ z.1≤46) && pass z.1 z.2.1 z.2.2) = true := by
  decide +kernel

theorem short_closed (b l r t : ℕ) (h : (b,l,r) ∈ shortClasses) :
    MeetsSmaller (2^46*(8*(r+2^l*t)+3)-1) := by
  have hf := List.all_eq_true.mp short_pass _ h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hf
  have hh : 0<b ∧ b≤46 := hf.1
  exact protected_class (46-b) b l r (by omega) hh.1 hf.2 t

#print axioms sector_candidate
#print axioms sector_closed
#print axioms sector_584
#print axioms short_closed

#print axioms bit_forced
#print axioms move_link
#print axioms run_meeting
#print axioms signed_merger
#print axioms run_lift
#print axioms rise_merger
#print axioms protected_class
#print axioms protected_eight
end CollatzConjecture.SignedAffinePairMerger
