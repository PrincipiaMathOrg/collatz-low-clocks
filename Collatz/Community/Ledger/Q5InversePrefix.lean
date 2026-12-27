import Collatz.Community.Ledger.Q5ResidualFamilyClosures

/-!
Backward words start at the meeting point. Each true letter takes an odd
predecessor, and each false letter doubles the current integer. A single
congruence proves every intermediate division is exact. No orbit data.
The affine word identity is classical. We use the original source price.
-/
namespace CollatzConjecture.Q5InversePrefix
open Function ProtectedRunReturnAlgebra Q5TwoRunClosure
set_option autoImplicit false
set_option maxHeartbeats 4000000

def mul3 : List Bool → ℕ
  | [] => 1
  | true :: w => 3 * mul3 w
  | false :: w => mul3 w

def offset : List Bool → ℕ
  | [] => 0
  | true :: w => 2^w.length + 3 * offset w
  | false :: w => offset w

def Fits (w : List Bool) (x : ℕ) : Prop :=
  2^w.length * x ≡ offset w [MOD mul3 w]

theorem realize (w : List Bool) (x : ℕ) (hx : 0 < x) (h : Fits w x) :
    ∃ m : ℕ, 0 < m ∧ shortcutStep^[w.length] m = x ∧
      mul3 w * m + offset w = 2^w.length * x := by
  induction w generalizing x with
  | nil => exact ⟨x,hx,rfl,by simp [mul3,offset]⟩
  | cons b w ih =>
    cases b
    · simp only [Fits,List.length_cons,pow_succ,offset,mul3,mul_assoc] at h
      obtain ⟨m,hm,ht,he⟩ := ih (2*x) (by omega) h
      refine ⟨m,hm,?_,?_⟩
      · rw [List.length_cons,iterate_succ_apply',ht]
        simp [shortcutStep, show Even (2*x) by rw [Nat.even_iff]; omega]
      · simpa only [mul3,offset,List.length_cons,pow_succ,mul_assoc] using he
    · let A := (2:ℕ)^w.length
      have h0 : A*(2*x) ≡ A+3*offset w [MOD 3*mul3 w] := by
        simpa only [Fits,List.length_cons,pow_succ,offset,mul3,mul_assoc,A] using h
      have h1 : A*(2*x) ≡ A*1 [MOD 3] := by
        apply (h0.of_dvd (dvd_mul_right 3 (mul3 w))).trans
        unfold Nat.ModEq
        simp
      have hcop : Nat.Coprime 3 A := (show Nat.Coprime 3 2 by decide).pow_right _
      have h2 : 2*x ≡ 1 [MOD 3] := Nat.ModEq.cancel_left_of_coprime hcop h1
      unfold Nat.ModEq at h2
      let y := 2*x/3
      have hy : 3*y+1=2*x := by dsimp [y]; omega
      have hyp : 0 < y := by omega
      have hodd : ¬Even y := by rw [Nat.even_iff]; omega
      have hstep : shortcutStep y=x := by
        have ht := two_mul_step y
        rw [ite_eq_right hodd] at ht
        omega
      have hg : Fits w y := by
        rw [← hy,show A*(3*y+1)=A+3*(A*y) by ring] at h0
        exact Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ) ≠ 0)
          (Nat.ModEq.add_left_cancel' A h0)
      obtain ⟨m,hm,ht,he⟩ := ih y hyp hg
      refine ⟨m,hm,?_,?_⟩
      · rw [List.length_cons,iterate_succ_apply',ht,hstep]
      · simp only [mul3,offset,List.length_cons,pow_succ]
        change 3 * mul3 w * m + (A + 3 * offset w) = A * 2 * x
        change mul3 w * m + offset w = A*y at he
        linear_combination 3*he + A*hy

theorem positive_offset (w : List Bool) (h : 1 < mul3 w) : 0 < offset w := by
  induction w with
  | nil => simp [mul3] at h
  | cons b w ih =>
    cases b
    · exact ih h
    · rw [offset]
      positivity

/-- Exact comparison with the original source, even for an enlarged target. -/
theorem cheaper (w : List Bool) (n x : ℕ) (hx : 0 < x) (h : Fits w x)
    (hk : 1 < mul3 w) (hc : 2^w.length*x ≤ mul3 w*n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ shortcutStep^[w.length] m = x := by
  obtain ⟨m,hm,ht,he⟩ := realize w x hx h
  have ho := positive_offset w hk
  exact ⟨m,hm,lt_of_mul_lt_mul_left (show mul3 w*m < mul3 w*n by omega)
    (Nat.zero_le _),ht⟩

/-- One test for every number of odd runs, measured before the sibling lift. -/
theorem sibling_word (w : List Bool) (n N : ℕ) (hn : ¬Even n) (hle : N ≤ n)
    (hc : 2^w.length*(8*N+2) ≤ mul3 w*N)
    (h : Fits w (8*n+2)) : MeetsSmaller n := by
  have ht : 0 < (2:ℕ)^w.length := by positivity
  have hN : 0 < N := by
    by_contra! he
    rw [show N=0 by omega] at hc
    simp at hc
  have h8 : 8*2^w.length < mul3 w := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le N)
    nlinarith only [hc,ht]
  have hprice : 2^w.length*(8*n+2) ≤ mul3 w*n := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
    nlinarith only [hc, Nat.mul_le_mul_right d (Nat.le_of_lt h8)]
  obtain ⟨m,hm,hs,htm⟩ := cheaper w n (8*n+2) (by omega) h (by omega) hprice
  apply meetsSmaller_of_next_shortcut n m (4+w.length) hm hs
  rw [iterate_add_apply,htm,sibling_next n hn]

theorem translate (w : List Bool) (r t : ℕ) (h : Fits w (8*r+2)) :
    Fits w (8*(r+mul3 w*t)+2) := by
  have he : 8*(r+mul3 w*t)+2 ≡ 8*r+2 [MOD mul3 w] := by
    rw [show 8*(r+mul3 w*t)+2=8*r+2+8*t*mul3 w by ring]
    simp [Nat.ModEq]
  exact (he.mul_left _).trans h

/-- These first affordable lengths cover every arrangement of the even steps. -/
def budget (e : ℕ) : ℕ := if e=0 then 6 else if e=1 then 7 else
  if e=2 then 9 else if e=3 then 11 else if e=4 then 12 else 14

theorem whole_family (w : List Bool) (e r t : ℕ) (he : e ≤ 5)
    (hk : mul3 w = 3^(budget e)) (hl : w.length = budget e + e)
    (hr : Fits w (8*r+2)) (ho : ¬Even (r+mul3 w*t))
    (hn : 19 ≤ r+mul3 w*t) : MeetsSmaller (r+mul3 w*t) := by
  apply sibling_word w _ 19 ho hn _ (translate w r t hr)
  rw [hl,hk]
  interval_cases e <;> decide

/-- A separated three-run client with no upper bound on the cofactor. -/
theorem separated (t : ℕ) : MeetsSmaller (894+19683*(2*t+1)) := by
  let w := [true,true,true,false,true,true,true,false,true,true,true]
  exact whole_family w 2 894 (2*t+1) (by decide) (by decide) (by decide)
    (by unfold Fits; decide)
    (by rw [show mul3 w = 19683 by decide,Nat.even_iff]; omega)
    (by rw [show mul3 w = 19683 by decide]; omega)

theorem protected_separated (t : ℕ) :
    MeetsSmaller (protectedSource (16115+39366*t)) := by
  have hr : protectedSource (16115+39366*t) % 39366 = 20577 := by
    unfold protectedSource
    omega
  let n := protectedSource (16115+39366*t)
  have he : 894+19683*(2*(n/39366)+1)=n := by unfold n; omega
  exact (congrArg MeetsSmaller he).mp (separated (n/39366))

def odds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => if Even (shortcutStep^[h] n) then odds n h else odds n h + 1

theorem via_target (n m h j : ℕ) (hp : 0 < m) (hs : m < n)
    (ht : shortcutStep^[j] m = shortcutStep^[h] n) : MeetsSmaller n := by
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate h n
  obtain ⟨k,hk⟩ := exists_collatzIterate_eq_shortcutIterate j m
  exact ⟨m,i,k,hp,hs,hi.trans (ht.symm.trans hk.symm)⟩

theorem phase_bound (n h : ℕ) (hn : 2048 ≤ n) (hno : ¬MeetsSmaller n) :
    0 < shortcutStep^[h] n ∧
    2^h * 2048^(odds n h) * shortcutStep^[h] n ≤ 6145^(odds n h)*n := by
  induction h with
  | zero => simp [odds]; omega
  | succ h ih =>
    let x := shortcutStep^[h] n
    have hnx : n ≤ x := by
      by_contra! hs
      exact hno (via_target n x h 0 ih.1 hs rfl)
    have ht := two_mul_step x
    change 0 < x ∧ 2^h * 2048^(odds n h)*x ≤ 6145^(odds n h)*n at ih
    rw [iterate_succ_apply',odds,pow_succ]
    by_cases he : Even x
    · rw [ite_eq_left he] at ht ⊢
      refine ⟨by change 0 < shortcutStep x; omega,?_⟩
      calc
        _ = 2^h * 2048^(odds n h) * (2*shortcutStep x) := by unfold x; ring
        _ ≤ _ := by rw [ht]; exact ih.2
    · rw [ite_eq_right he] at ht ⊢
      refine ⟨by change 0 < shortcutStep x; omega,?_⟩
      have hp : 2048*(2*shortcutStep x) ≤ 6145*x := by omega
      rw [pow_succ,pow_succ (6145:ℕ)]
      calc
        _ = 2^h * 2048^(odds n h) * (2048*(2*shortcutStep x)) := by unfold x; ring
        _ ≤ 2^h * 2048^(odds n h) * (6145*x) := Nat.mul_le_mul_left _ hp
        _ = 6145*(2^h * 2048^(odds n h) * x) := by ring
        _ ≤ 6145*(6145^(odds n h)*n) := Nat.mul_le_mul_left _ ih.2
        _ = _ := by ring

/-- A residue known at ANY later clock suffices. The source n remains the
comparison height. The clock and number of inverse letters are unbounded. -/
theorem phase (w : List Bool) (n h r : ℕ) (hn : 2048 ≤ n)
    (hk : 1 < mul3 w) (hr : Fits w r)
    (hx : shortcutStep^[h] n ≡ r [MOD mul3 w])
    (hb : 2^w.length * 6145^(odds n h) ≤ mul3 w * (2^h * 2048^(odds n h))) :
    MeetsSmaller n := by
  by_contra hno
  obtain ⟨hp,hp'⟩ := phase_bound n h hn hno
  have hc : 2^w.length * shortcutStep^[h] n ≤ mul3 w * n := by
    apply le_of_mul_le_mul_left _ (show 0 < 2^h * 2048^(odds n h) by positivity)
    calc
      _ = 2^w.length * (2^h * 2048^(odds n h) * shortcutStep^[h] n) := by ring
      _ ≤ 2^w.length * (6145^(odds n h)*n) := Nat.mul_le_mul_left _ hp'
      _ = (2^w.length * 6145^(odds n h))*n := by ring
      _ ≤ _ := by convert Nat.mul_le_mul_right n hb using 1; ring
  obtain ⟨m,hm,hs,ht⟩ := cheaper w n _ hp ((hx.mul_left _).trans hr) hk hc
  exact hno (via_target n m h w.length hm hs ht)

#print axioms realize
#print axioms sibling_word
#print axioms whole_family
#print axioms protected_separated
#print axioms phase
end CollatzConjecture.Q5InversePrefix
