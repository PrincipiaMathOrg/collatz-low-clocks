import Collatz.Ledger.PowerInteriorScale

/-!
# The family occurs among actual surviving trajectories

CRT provides arbitrarily large starts with any required power of
three and an odd terminal value. The large orbit stays strictly
above its initial value right through the meeting if t is positive.
-/
namespace CollatzConjecture.PowerInterior
open private shortcutIterate_shortExit_halve from Collatz.Ledger.GapTwoRationalRestart
set_option maxHeartbeats 4500000
set_option maxRecDepth 65000

variable {h D N r y a t s i j : ℕ}

theorem solve {n m : ℕ} (p : Nat.Coprime n m) (b : ℕ) : ∃ u, n*u ≡ b [MOD m] := by
  obtain ⟨v,g,f⟩:= Nat.chineseRemainder p 0 b
  obtain ⟨u,e⟩:= Nat.modEq_zero_iff_dvd.mp g
  exact ⟨u,e ▸ f⟩

theorem clocks (h D j L : ℕ) :
    ∃ r, L<r ∧ 3^(h+1)*r ≡ 1+2^D [MOD 2^(D+1)] ∧ 2^h*r ≡ 1 [MOD 3^j] := by
  obtain ⟨v,f⟩:= solve (coprime (D+1) (h+1)).symm (1+2^D)
  obtain ⟨w,g⟩:= solve (coprime h j) 1
  obtain ⟨u,b,c⟩:= Nat.chineseRemainder (coprime (D+1) j) v w
  let m := 2^(D+1)*3^j*(L+1)
  have p : L+1 ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
  have x : m ≡ 0 [MOD 2^(D+1)] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have z : m ≡ 0 [MOD 3^j] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  refine ⟨u+m,by omega,?_,?_⟩
  · have e : u+m ≡ v [MOD 2^(D+1)] := by simpa only [add_zero] using b.add x
    exact (e.mul_left _).trans f
  have e : u+m ≡ w [MOD 3^j] := by simpa only [add_zero] using c.add z
  exact (e.mul_left _).trans g

theorem populate (hh : 0<h) (p : 2≤D) (j L : ℕ) :
    ∃ N r y, L<N ∧ 3^j ∣ N ∧ y%2=1 ∧ Rise N h r D y := by
  obtain ⟨r,c,f,g⟩:=clocks h D j (L+1+2^D)
  have l : r ≤ 2^h*r := Nat.le_mul_of_pos_left _ (by positivity)
  have k : r ≤ 3^(h+1)*r := Nat.le_mul_of_pos_left _ (by positivity)
  have h₀ : 1+2^D ≤ 3^(h+1)*r := by omega
  have low : L+1 < r := lt_of_le_of_lt (Nat.le_add_right _ _) c
  have h₁ : 1 ≤ 2^h*r := by omega
  have high : L<2^h*r-1 := by omega
  have pos : 0<r := by omega
  obtain ⟨v,e⟩:=(Nat.modEq_iff_dvd' h₀).mp f.symm
  refine ⟨2^h*r-1,r,1+2*v,high,(Nat.modEq_iff_dvd' h₁).mp g.symm,
    by omega,hh,pos,p,Nat.sub_add_cancel h₁,?_⟩
  rw [← Nat.sub_add_cancel h₀,e,pow_succ 2 D]
  ring

theorem ascent (g : Rise N h r D y) (p : 0 < i) (l : i≤h) :
    N<shortcutStep^[i] N := by
  let w := 2^(h-i)*r
  have a:=g.scale
  have e : N+1=2^i*w := by
    unfold w
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le l,g.start]
  have b : 0<w := by unfold w; positivity
  have c := Nat.mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ (by decide : (2:ℕ)<3) (by decide) p.ne') b
  conv => rhs; rw [show N=2^i*w-1 by omega,adaptive_odd_shift _ _ b]
  omega

theorem lip (g : Rise N h r D y) (p : 2≤h) : N<shortcutStep^[h+1] N := by
  have l : 2*2^h < 3^h := by
    have w:=Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) (h-2)
    have z : 0 < 2^(h-2) := by positivity
    rw [show h=(h-2)+2 by omega,pow_add,pow_add]
    omega
  have m := Nat.mul_lt_mul_of_pos_right l g.scale
  rw [mul_assoc,← g.start] at m
  conv => rhs; rw [Function.iterate_succ_apply',show N=2^h*r-1 by rw [← g.start]; omega,
    adaptive_odd_shift h r g.scale]
  simp only [shortcutStep]
  split <;> omega

theorem survive (g : Rise N h r D y) (p : 2≤h) (b : N<y)
    (u : 0 < i) (w : i≤h+D) : N<shortcutStep^[i] N := by
  by_cases k : i≤h
  · exact ascent g u k
  by_cases l : i=h+1
  · exact l.symm ▸ lip g p
  let j := i-(h+2)
  have e : i = j+(h+2) := by unfold j; omega
  have c : D-2=j+(h+D-i) := by unfold j; omega
  rw [e,Function.iterate_add_apply,g.exit,c,pow_add,mul_assoc,shortcutIterate_shortExit_halve]
  exact b.trans_le (Nat.le_mul_of_pos_left _ (by positivity))

private theorem slope (i u : ℕ) : 2^i*(shortcutStep^[i] u+1) ≤ 3^i*(u+1) := by
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    have a : 2*(shortcutStep u+1) ≤ 3*(u+1) := by
      simp only [shortcutStep]
      split <;> omega
    rw [Function.iterate_succ_apply,pow_succ',pow_succ,mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left 2 (ih _)).trans
      (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ a)

/-- No fixed clock bound on smaller starts suffices at these endpoints. -/
theorem necessary (p : 3^t*N≤2^t*y) {u : ℕ} (q : u<N)
    (g : shortcutStep^[i] u=y) : t < i := by
  by_contra! w
  have z:=slope i u
  rw [g] at z
  have c : 2^t*(y+1) ≤ 3^t*N := by
    calc
      _ = 2^(t-i)*(2^i*(y+1)) := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel w]
      _ ≤ 3^(t-i)*(3^i*(u+1)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) z
      _ = 3^t*(u+1) := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel w]
      _ ≤ _ := Nat.mul_le_mul_left _ q
  have r : 0<2^t := by positivity
  rw [mul_add,mul_one] at c
  omega

theorem family (p : 0<t) (s j L : ℕ) :
    ∃ N h r y u, L<N ∧ 3^j ∣ N ∧ y%2=1 ∧
      Test N 6921 h r (width t s) y (t+23) 2 1 1 ∧
      3^t*N ≤ 2^t*y ∧ (∀ i, 0 < i → i≤h+width t s → N<shortcutStep^[i] N) ∧
      (∀ v i, v<N → shortcutStep^[i] v=y → t < i) ∧
      0<u ∧ 6921*u<N ∧ shortcutStep^[t+26] u=y ∧ shortcutStep^[h+width t s] N=y := by
  obtain ⟨a,k⟩:=band (wide t s)
  have w:=k.1
  have d:=wide t s
  obtain ⟨N,r,y,b,c,z,g⟩:=populate (h:=a+t) (D:=width t s) (by omega) (by omega) j L
  have f:=paid k g
  have e:=growth k g
  have v : N<y := by
    have i:=(Nat.mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ (by decide : (2:ℕ)<3) (by decide) p.ne') (show 0<N by omega)).trans_le e
    exact Nat.lt_of_mul_lt_mul_left i
  obtain ⟨u,a₀,a₁,a₂,a₃⟩:=f.meet
  exact ⟨N,a+t,r,y,u,b,c,z,f,e,fun _ => survive g (by omega) v,
    fun _ _ => necessary e,a₀,a₁,a₂,a₃⟩

#print axioms solve
#print axioms clocks
#print axioms populate
#print axioms ascent
#print axioms lip
#print axioms survive
#print axioms necessary
#print axioms family
end CollatzConjecture.PowerInterior
