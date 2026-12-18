import Collatz.Ledger.MixedResiduesMore

/-!
# Short physical meetings are simultaneous and extend to a whole dyadic class

Put m=max(i,j). If the ordinary orbits of B and 9B−1 meet at clocks
i,j with B > 2·3^m, the clocks are equal, the two slopes agree after the
initial factor nine, and every parent B+2^m t has the same meeting.
Thus a lower bound on the first simultaneous meeting automatically rules
out both short independent clocks in this range. The result concerns
actual ordinary iterates and has no rank or wallet assumption.
-/

namespace CollatzConjecture.OriginalMeetingClockDichotomy

open Function

private theorem slopes (i n : ℕ) : Odd (shortcutSlope i n) ∧ shortcutSlope i n ≤ 3^i := by
  induction i generalizing n with
  | zero => change Odd (1:ℕ) ∧ (1:ℕ) ≤ 1;decide
  | succ i ih =>
    obtain ⟨odd,bound⟩ := ih (shortcutStep n)
    rw [shortcutSlope,pow_succ]
    split
    · simpa only [one_mul] using And.intro odd (by omega : shortcutSlope i (shortcutStep n) ≤ 3^i*3)
    · refine ⟨(by decide : Odd (3:ℕ)).mul odd,?_⟩
      have scaled := Nat.mul_le_mul_left 3 bound
      omega

/-- The integer intercept in a shortcut prefix is bounded by the
intercept of the all-odd word of the same length. -/
theorem intercept (i n : ℕ) : ∃ c : ℕ,
    c+2^i ≤ 3^i ∧ 2^i*shortcutStep^[i] n=shortcutSlope i n*n+c := by
  induction i generalizing n with
  | zero => exact ⟨0,by decide,by simp [shortcutSlope]⟩
  | succ i ih =>
    obtain ⟨c,bound,step⟩ := ih (shortcutStep n)
    let S:=shortcutSlope i (shortcutStep n)
    change 2^i*shortcutStep^[i] (shortcutStep n)=S*shortcutStep n+c at step
    have sb : S ≤ 3^i := (slopes i (shortcutStep n)).2
    by_cases even : Even n
    · have e : 2*shortcutStep n=n := by
        rw [shortcutStep,ite_eq_left even];rw [Nat.even_iff] at even;omega
      refine ⟨2*c,by rw [pow_succ,pow_succ (3:ℕ)];omega,?_⟩
      rw [iterate_succ_apply,shortcutSlope,ite_eq_left even,one_mul,pow_succ]
      change 2^i*2*shortcutStep^[i] (shortcutStep n)=S*n+2*c
      calc _ = 2*(2^i*shortcutStep^[i] (shortcutStep n)) := by ring
        _ = S*(2*shortcutStep n)+2*c := by rw [step];ring
        _ = _ := by rw [e]
    · have e : 2*shortcutStep n=3*n+1 := by
        rw [shortcutStep,ite_eq_right even];rw [Nat.even_iff] at even;omega
      refine ⟨S+2*c,by rw [pow_succ,pow_succ (3:ℕ)];omega,?_⟩
      rw [iterate_succ_apply,shortcutSlope,ite_eq_right even,pow_succ]
      change 2^i*2*shortcutStep^[i] (shortcutStep n)=3*S*n+(S+2*c)
      calc _ = 2*(2^i*shortcutStep^[i] (shortcutStep n)) := by ring
        _ = S*(2*shortcutStep n)+2*c := by rw [step];ring
        _ = _ := by rw [e];ring

private theorem scale_bound {i m a : ℕ} (im : i ≤ m) (small : a ≤ 3^i) :
    2^(m-i)*a ≤ 3^m := by
  calc _ ≤ 3^(m-i)*3^i := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) small
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel im]

/-- A prefix with few odd letters has a smaller possible intercept than
the all-odd bound. This version needs no comparison of the input with
the binary period. -/
theorem slope_upper (j n : ℕ) :
    2^j*shortcutStep^[j] n ≤ shortcutSlope j n*(n+2^j) := by
  induction j generalizing n with
  | zero => simp [shortcutSlope]
  | succ j ih =>
    let s:=shortcutSlope j (shortcutStep n)
    have tail := ih (shortcutStep n)
    change 2^j*shortcutStep^[j] (shortcutStep n) ≤ s*(shortcutStep n+2^j) at tail
    have spread : 2^(j+1)*shortcutStep^[j+1] n ≤ s*(2*shortcutStep n+2^(j+1)) := by
      calc _ = 2*(2^j*shortcutStep^[j] (shortcutStep n)) := by rw [iterate_succ_apply,pow_succ];ring
        _ ≤ 2*(s*(shortcutStep n+2^j)) := Nat.mul_le_mul_left 2 tail
        _ = _ := by rw [pow_succ];ring
    by_cases even : Even n
    · have one : 2*shortcutStep n=n := by
        rw [shortcutStep,ite_eq_left even];rw [Nat.even_iff] at even;omega
      rw [shortcutSlope,ite_eq_left even,one_mul]
      rwa [one] at spread
    · have one : 2*shortcutStep n=3*n+1 := by
        rw [shortcutStep,ite_eq_right even];rw [Nat.even_iff] at even;omega
      rw [one] at spread
      have mass : 3*n+1+2^(j+1) ≤ 3*(n+2^(j+1)) := by
        have : 0 < (2:ℕ)^(j+1) := by positivity
        omega
      rw [shortcutSlope,ite_eq_right even]
      exact spread.trans (by simpa only [←Nat.mul_assoc,Nat.mul_comm s 3] using Nat.mul_le_mul_left s mass)

private theorem equal_slopes {B i j m : ℕ} (bp : 0 < B) (im : i ≤ m) (jm : j ≤ m)
    (big : 2*3^m < B) (meet : shortcutStep^[i] B=shortcutStep^[j] (9*B-1)) :
    2^(m-i)*shortcutSlope i B=9*(2^(m-j)*shortcutSlope j (9*B-1)) := by
  obtain ⟨c,cb,lo⟩ := intercept i B
  obtain ⟨d,db,hi⟩ := intercept j (9*B-1)
  let A:=2^(m-i)*shortcutSlope i B
  let C:=2^(m-j)*shortcutSlope j (9*B-1)
  let e:=2^(m-i)*c
  let f:=2^(m-j)*d
  have ecap : e ≤ 3^m := scale_bound im ((Nat.le_add_right c (2^i)).trans cb)
  have fcap : f ≤ 3^m := scale_bound jm ((Nat.le_add_right d (2^j)).trans db)
  have ccap : C ≤ 3^m := scale_bound jm (slopes j _).2
  have left : 2^m*shortcutStep^[i] B=A*B+e := by
    calc _ = 2^(m-i)*(2^i*shortcutStep^[i] B) := by
              rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel im]
      _ = _ := by rw [lo];dsimp [A,e];ring
  have right : 2^m*shortcutStep^[j] (9*B-1)=C*(9*B-1)+f := by
    calc _ = 2^(m-j)*(2^j*shortcutStep^[j] (9*B-1)) := by
              rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel jm]
      _ = _ := by rw [hi];dsimp [C,f];ring
  have sum : A*B+e+C=(9*C)*B+f := by
    calc _ = 2^m*shortcutStep^[j] (9*B-1)+C := by rw [←left,meet]
      _ = C*((9*B-1)+1)+f := by rw [right];ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 9*B)];ring
  change A=9*C
  rcases lt_trichotomy A (9*C) with less|eq|more
  · have gap := Nat.mul_le_mul_right B (show A+1 ≤ 9*C by omega)
    rw [Nat.add_mul,one_mul] at gap
    omega
  · exact eq
  · have gap := Nat.mul_le_mul_right B (show 9*C+1 ≤ A by omega)
    rw [Nat.add_mul,one_mul] at gap
    omega

private theorem even_scale {m i a : ℕ} (lt : i < m) : Even (2^(m-i)*a) := by
  have div : 2∣2^(m-i) := dvd_pow_self 2 (by omega)
  exact (even_iff_two_dvd).mpr (dvd_mul_of_dvd_left div _)

/-- Both the matching clocks and the exact uniform physical class are
forced by the size of the parent whenever the clocks are short. -/
theorem short_meeting {B i j : ℕ} (big : 2*3^(max i j) < B)
    (meet : shortcutStep^[i] B=shortcutStep^[j] (9*B-1)) :
    i=j ∧ shortcutSlope i B=9*shortcutSlope j (9*B-1) ∧
      ∀ t : ℕ, shortcutStep^[i] (B+2^i*t)=shortcutStep^[j] (9*(B+2^i*t)-1) := by
  have bp : 0 < B := by omega
  have slopesEq := equal_slopes bp (le_max_left i j) (le_max_right i j) big meet
  have ij : i=j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · rw [max_eq_right lt.le,Nat.sub_self,pow_zero,one_mul] at slopesEq
      have bad := even_scale (a:=shortcutSlope i B) lt
      rw [slopesEq] at bad
      have o := Nat.odd_iff.mp ((by decide : Odd (9:ℕ)).mul (slopes j (9*B-1)).1)
      have e := Nat.even_iff.mp bad
      omega
    · exact eq
    · rw [max_eq_left gt.le,Nat.sub_self,pow_zero,one_mul] at slopesEq
      have bad := (even_scale (a:=shortcutSlope j (9*B-1)) gt).mul_left 9
      rw [←slopesEq] at bad
      have o := Nat.odd_iff.mp (slopes i B).1
      have e := Nat.even_iff.mp bad
      omega
  subst j
  simp only [max_self,Nat.sub_self,pow_zero,one_mul] at slopesEq
  refine ⟨rfl,slopesEq,?_⟩
  intro t
  have diff : 9*(B+2^i*t)-1=(9*B-1)+2^i*(9*t) := by
    rw [Nat.mul_add,show 9*(2^i*t)=2^i*(9*t) by ring];omega
  rw [diff,shortcutIterate_add_pow,shortcutIterate_add_pow,meet,slopesEq];ring

/-- If a simultaneous meeting has not happened by m and the original
parent exceeds 2·3^m, neither pair of independent clocks through m can
meet. It suffices to check just one inequality at time m. -/
theorem no_early {B m : ℕ} (big : 2*3^m < B)
    (apart : shortcutStep^[m] B ≠ shortcutStep^[m] (9*B-1))
    {i j : ℕ} (im : i ≤ m) (jm : j ≤ m) :
    shortcutStep^[i] B ≠ shortcutStep^[j] (9*B-1) := by
  intro meet
  have le := Nat.pow_le_pow_right (by decide : 0 < 3) (max_le im jm)
  have ij := (short_meeting (by omega) meet).1
  subst j
  apply apart
  calc shortcutStep^[m] B=shortcutStep^[m-i] (shortcutStep^[i] B) := by
         rw [←iterate_add_apply,Nat.sub_add_cancel im]
    _ = _ := by rw [meet,←iterate_add_apply,Nat.sub_add_cancel im]

#print axioms short_meeting
#print axioms no_early
#print axioms slope_upper

end CollatzConjecture.OriginalMeetingClockDichotomy
