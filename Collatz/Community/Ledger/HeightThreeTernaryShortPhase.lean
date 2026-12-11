import Collatz.Community.Ledger.HeightThreeTernaryTrade

/-! A short, cofinal phase of the new purchase. A bounded cofactor needs
at most nine clocks after the exact common negative centre, so an elementary
positive growth estimate certifies that the old finite test missed it. -/
namespace CollatzConjecture.HeightThreeTernaryShortPhase

open Function HeightThreeTernaryTrade EvenCoverActualParent TriplingNineStackedThree
open SeparateWalletCriterion (passes)
open HeightThreeNormalForm (receipt meet)
open private minimum run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private expand from Collatz.Community.Ledger.HeightThreeNormalForm
open private restored_parent from Collatz.Community.Ledger.HeightThreeTernaryTrade

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem upper (x k : ℕ) : 2^k*(shortcutStep^[k] x+1) ≤ 3^k*(x+1) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have one : 2*(shortcutStep x+1) ≤ 3*(x+1) := by
      simp only [shortcutStep,Nat.even_iff]
      split <;> omega
    rw [iterate_succ_apply]
    calc
      _ = 2*(2^k*(shortcutStep^[k] (shortcutStep x)+1)) := by rw [pow_succ];ring
      _ ≤ 2*(3^k*(shortcutStep x+1)) := Nat.mul_le_mul_left _ (ih (shortcutStep x))
      _ = 3^k*(2*(shortcutStep x+1)) := by ring
      _ ≤ 3^k*(3*(x+1)) := Nat.mul_le_mul_left _ one
      _ = _ := by rw [pow_succ];ring

private theorem later_order {x r : ℕ} (pos : 0 < x) (cl : r ≤ 9) :
    shortcutStep^[r] (x-1) < shortcutStep^[r] (3^10*x-1) := by
  have lo : 3^10*x ≤ 2^r*(shortcutStep^[r] (3^10*x-1)+1) := by
    have m := minimum (3^10*x-1) r
    have hh : 0 < (2:ℕ)^r := by positivity
    have side : 1 ≤ (3:ℕ)^10*x := Nat.mul_pos (by positivity) pos
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have up := upper (x-1) r
  rw [Nat.sub_add_cancel pos] at up
  have mid : (3:ℕ)^r*x < 3^10*x :=
    Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega)) pos
  have t := up.trans_lt (mid.trans_le lo)
  exact (Nat.lt_of_add_lt_add_right (Nat.lt_of_mul_lt_mul_left t))

private theorem levels {a v k : ℕ} (vpos : 0 < v) (hk : k ≤ a) :
    shortcutStep^[51+k] (parent a 3 v)=2^(a-k)*3^(39+k)*v-1 ∧
    shortcutStep^[51+k] (9*parent a 3 v-1)=2^(a-k)*3^(29+k)*v-1 := by
  obtain ⟨lo,up⟩ := snapshot (a:=a) (n:=3) vpos
  have carry (c : ℕ) : shortcutStep^[k] (3^c*scale a 3 v-1)=2^(a-k)*3^(c+3+k)*v-1 := by
    let z := 2^(a-k)*3^(c+3)*v
    have zpos : 0 < z := by unfold z; positivity
    have before : 3^c*scale a 3 v=2^k*z := by
      unfold scale z
      rw [show (2:ℕ)^a=2^k*2^(a-k) by rw [←pow_add,Nat.add_sub_of_le hk],pow_add (3:ℕ) c 3]
      ring
    have finish : 3^k*z=2^(a-k)*3^(c+3+k)*v := by
      unfold z
      rw [pow_add (3:ℕ) (c+3) k]
      ring
    rw [before,run _ _ zpos,finish]
  rw [show 51+k=k+51 by omega,iterate_add_apply,iterate_add_apply,lo,up]
  exact ⟨carry 36,carry 26⟩

private theorem scale_large {a : ℕ} (large : 717 ≤ a) :
    (2:ℕ)^(60+a)*3^3 ≤ 3^(a+29) := by
  have fixed : (2:ℕ)^(60+717)*3^3 ≤ 3^(717+29) := by decide +kernel
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le large
  calc
    _ = ((2:ℕ)^(60+717)*3^3)*2^d := by rw [←Nat.add_assoc,pow_add]; ring
    _ ≤ (3:ℕ)^(717+29)*3^d := Nat.mul_le_mul fixed (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [←pow_add]; congr 1; omega

theorem missed {a v : ℕ} (large : 717 ≤ a) (vpos : 0 < v) (vmax : v ≤ 37) :
    SeparateWalletCriterion.passes (parent a 3 v)=false := by
  let B := parent a 3 v
  let A := 51+a
  let H := max 768 B.log2
  have shift := restored_parent (a:=a) (n:=3) vpos
  change B+908=2^A*3^3*v at shift
  have amp : (2:ℕ)^60 ≤ 2^A := Nat.pow_le_pow_right (by decide) (by dsimp [A];omega)
  have pl : (2:ℕ)^60 ≤ 2^A*3^3*v :=
    amp.trans ((Nat.le_mul_of_pos_right _ (by decide : 0 < (3:ℕ)^3)).trans (Nat.le_mul_of_pos_right _ vpos))
  have positive : 0 < B := by omega
  have high : 2*2^51 < B := by omega
  have size : B < 2^(A+10) := by
    have vsize : (3:ℕ)^3*v ≤ 2^10 := by omega
    have bound := Nat.mul_le_mul_left (2^A) vsize
    rw [←Nat.mul_assoc,←pow_add] at bound
    omega
  have Hbound : H ≤ A+9 := max_le (by dsimp [A];omega) (by
    have e := (Nat.log2_lt positive.ne').mpr size
    omega)
  let M := 3^(a+29)*v
  have mp : 0 < M := by unfold M;positivity
  have late1 : 2^9*B ≤ M-1 := by
    have bigger : 2^9*(B+908) ≤ M := by
      rw [shift]
      have h := Nat.mul_le_mul_right v (scale_large large)
      unfold M
      calc
        _ = (2^(60+a)*3^3)*v := by
          have hp : (2:ℕ)^(60+a)=2^9*2^(51+a) := by rw [←pow_add]; congr 1; omega
          rw [hp]
          dsimp [A]
          ring
        _ ≤ _ := h
    rw [Nat.mul_add] at bigger
    omega
  obtain ⟨eqL,eqU⟩ := levels (a:=a) (k:=a) vpos le_rfl
  have atL : shortcutStep^[A] B=3^10*M-1 := by
    dsimp only [A,B,M]
    have degree : (3:ℕ)^(39+a)=3^10*3^(a+29) := by
      rw [←pow_add]
      congr 1
      omega
    rw [eqL,Nat.sub_self,pow_zero,one_mul,degree,Nat.mul_assoc]
  have atU : shortcutStep^[A] (9*B-1)=M-1 := by
    simpa only [A,B,M,Nat.sub_self,pow_zero,one_mul,Nat.add_comm 29 a] using eqU
  have tail_bottom (r : ℕ) (hr : r ≤ 9) : B ≤ shortcutStep^[r] (M-1) := by
    have floor := minimum (M-1) r
    have mul := Nat.mul_le_mul_right (shortcutStep^[r] (M-1))
      (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hr)
    have big := late1.trans (floor.trans mul)
    exact Nat.le_of_mul_le_mul_left big (by decide)
  have mid (k : ℕ) (hk : k ≤ a) :
      shortcutStep^[51+k] (9*B-1) < shortcutStep^[51+k] B := by
    obtain ⟨p,q⟩ := levels (a:=a) vpos hk
    rw [show shortcutStep^[51+k] B=2^(a-k)*3^(39+k)*v-1 from p,
      show shortcutStep^[51+k] (9*B-1)=2^(a-k)*3^(29+k)*v-1 from q]
    have g := Nat.pow_lt_pow_right (by decide : (1:ℕ)<3) (by omega : 29+k < 39+k)
    have mul := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left g (Nat.two_pow_pos (a-k))) vpos
    have minu : 0 < 2^(a-k)*3^(29+k)*v := by positivity
    omega
  have lower (j : ℕ) (hj : j ≤ H) : B ≤ 2^51*shortcutStep^[j] B := by
    by_cases early : j ≤ 51
    · exact (minimum B j).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) early))
    by_cases before : j ≤ A
    · let r := j-51
      have hr : r ≤ a := by dsimp [r,A] at *; omega
      have eqj : j=51+r := by dsimp [r];omega
      obtain ⟨step,_⟩ := levels (a:=a) vpos hr
      obtain ⟨start,_⟩ := levels (a:=a) (k:=0) vpos (Nat.zero_le _)
      have h₁ : shortcutStep^[51] B=2^a*3^39*v-1 := by simpa [B] using start
      have h₂ : shortcutStep^[j] B=2^(a-r)*3^(39+r)*v-1 := by rw [eqj]; exact step
      have amp : (2:ℕ)^a*3^39*v ≤ 2^(a-r)*3^(39+r)*v := by
        have h := Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) r
        rw [show (2:ℕ)^a=2^(a-r)*2^r by rw [←pow_add,Nat.sub_add_cancel hr],
          pow_add (3:ℕ) 39 r]
        calc
          _ = (2^(a-r)*3^39*v)*2^r := by ring
          _ ≤ (2^(a-r)*3^39*v)*3^r := Nat.mul_le_mul_left _ h
          _ = _ := by ring
      exact (minimum B 51).trans (Nat.mul_le_mul_left _ (by rw [h₁,h₂];omega))
    · let r := j-A
      have rr : r ≤ 9 := by dsimp [r];omega
      have eqj : j=r+A := by dsimp [r];omega
      rw [eqj,iterate_add_apply,atL]
      have h := (tail_bottom r rr).trans (later_order mp rr).le
      exact h.trans (Nat.le_mul_of_pos_left _ (by decide : 0<(2:ℕ)^51))
  have bot : Bottom B := by
    obtain ⟨i,hi⟩ := physical (a:=a) vpos (by decide : 2 ≤ 3)
    exact Or.inl (by change B=HeightThreeNormalForm.source i at hi; rw [hi]; unfold HeightThreeNormalForm.source; omega)
  cases legacy : passes B with
  | false => rfl
  | true =>
    exfalso
    rcases (expand B bot).mp legacy with ⟨⟨j,jh,pos,price⟩,_⟩ | ⟨j,jh,touch⟩
    · obtain ⟨i,hi⟩ := physical (a:=a) vpos (by decide : 2 ≤ 3)
      have w : W B=81000*B := by change B=HeightThreeNormalForm.source i at hi; rw [hi,HeightThreeNormalForm.price]
      rw [w] at price
      have below := Nat.mul_le_mul_left 81000 (lower j jh)
      have costLy := Nat.mul_lt_mul_of_pos_right
        (by decide +kernel : 81000*2^51 < cost) pos
      rw [←Nat.mul_assoc] at below
      exact (not_lt_of_ge price) (below.trans_lt costLy)
    · have h := lower j jh
      have x : 2 < shortcutStep^[j] B := by omega
      rcases touch with eq|⟨one,_⟩|⟨two,_⟩
      · by_cases before : j ≤ 51
        · have e : 51=(51-j)+j := by omega
          have join : shortcutStep^[51] B=shortcutStep^[51] (9*B-1) := by
            rw [e,iterate_add_apply,iterate_add_apply,eq]
          exact (ne_of_gt (mid 0 (Nat.zero_le _))) join
        · by_cases middle : j ≤ A
          · have e : j=51+(j-51) := by omega
            rw [e] at eq
            exact (ne_of_gt (mid _ (by dsimp [A] at middle;omega))) eq
          · let r := j-A
            have e : j=r+A := by dsimp [r]; omega
            have left : shortcutStep^[j] B=shortcutStep^[r] (3^10*M-1) := by
              rw [e,iterate_add_apply,atL]
            have right : shortcutStep^[j] (9*B-1)=shortcutStep^[r] (M-1) := by
              rw [e,iterate_add_apply,atU]
            have met := left.symm.trans (eq.trans right)
            exact (ne_of_gt (later_order mp (by omega : r≤9))) met
      · omega
      · omega

/-- A genuinely new cofinal subfamily of the reduced criterion, with
all small cofactors and at the original order of both actual sources. -/
theorem removed {a v : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (large : 717 ≤ a) (vpos : 0 < v) (vmax : v ≤ 37)
    (below : TriplingAgreementBelowWith W P (parent a 3 v)) :
    passes (parent a 3 v)=false ∧ (P (parent a 3 v) ↔ P (9*parent a 3 v-1)) :=
  ⟨missed large vpos vmax,family inv vpos (by decide) below⟩

#print axioms removed
end CollatzConjecture.HeightThreeTernaryShortPhase
