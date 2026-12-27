import Collatz.Community.Ledger.WeightedCentrePrefixRawTransportNow

namespace CollatzConjecture.WeightedCentrePrefixRawFactorNow
open Function
open WeightedCentrePrefixRawTransportNow
set_option maxHeartbeats 5000000

/-- A single physical leg for any of the three fixed centres, with an
independently chosen terminal precision and exact raw quotient. -/
theorem leg (b n R prec shift v x j m J o p B : ℕ)
    (hb : b=1 ∨ b=5 ∨ b=7) (hn : 2≤n) (hv : 0<v)
    (hj : j≤J)
    (hprec : (rot b).count true*n+prec≤R+o)
    (bal : 2^m*shortcutStep^[j] x+b=2^shift*3^o*(3^R*v))
    (hit : shortcutStep^[J] x=B)
    (pc : shortcutOddCount j x=o)
    (cnt : shortcutOddCount J x=p) :
    ∃ X : ℕ, X+b=3^prec*((2^(shift+(rot b).length*n)*
        3^(R+o-(rot b).count true*n-prec))*v) ∧
      b<X ∧ 1<X ∧ X%2=1 ∧
      shortcutStep^[((rot b).length*n+m+(J-j))] X=B ∧
      shortcutOddCount ((rot b).length*n+m+(J-j)) X=
        p-o+(rot b).count true*n := by
  let w := rot b
  let z := 2^shift*3^(R+o-w.count true*n)*v
  have hp : w.count true*n≤R+o := by dsimp [w];omega
  have hpow : (3:ℕ)^(w.count true*n)*3^(R+o-w.count true*n)=3^o*3^R := by
    rw [←pow_add,show w.count true*n+(R+o-w.count true*n)=o+R by omega,pow_add]
  have hb0 : 0<b := by rcases hb with rfl | rfl | rfl <;> decide
  have hbo : b%2=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have hwpos : 0<w.length := by
    dsimp [w]
    rcases hb with rfl | rfl | rfl <;> decide
  have hbign : 2*b+1≤(2:ℕ)^(w.length*n) := by
    dsimp [w]
    rcases hb with rfl | rfl | rfl
    · change 3≤(2:ℕ)^(1*n)
      simp only [one_mul]
      have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hn
      exact (by decide : 3≤(2:ℕ)^2).trans h
    · change 11≤(2:ℕ)^(3*n)
      have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 6≤3*n by omega)
      norm_num at h
      omega
    · change 15≤(2:ℕ)^(3*n)
      have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 6≤3*n by omega)
      norm_num at h
      omega
  have rawbal : 3^(w.count true*n)*z=2^m*shortcutStep^[j] x+b := by
    dsimp only [z]
    rw [bal]
    calc
      _ = 2^shift*(3^(w.count true*n)*3^(R+o-w.count true*n))*v := by ring
      _ = _ := by rw [hpow];ring
  obtain ⟨h1,h2,h3⟩ := rot_data b hb
  obtain ⟨X,hX,xb,x1,xo,ht,ct⟩ := transport w b n z x j m J o p B
    h1 h2 h3 (by dsimp [z];positivity) hbo hb0 (Nat.mul_pos hwpos (by omega)) hbign hj
    rawbal hit pc cnt
  have fq : X+b=3^prec*((2^(shift+w.length*n)*
      3^(R+o-w.count true*n-prec))*v) := by
    rw [hX]
    dsimp only [z]
    have he : R+o-w.count true*n=prec+(R+o-w.count true*n-prec) := by
      dsimp [w];omega
    have h3 : (3:ℕ)^(R+o-w.count true*n)=3^prec*3^(R+o-w.count true*n-prec) := by
      calc
        _ = (3:ℕ)^(prec+(R+o-w.count true*n-prec)) := congrArg (fun i : ℕ => (3:ℕ)^i) he
        _ = _ := pow_add _ _ _
    rw [h3,pow_add (2:ℕ) shift]
    ring
  exact ⟨X,fq,xb,x1,xo,ht,ct⟩

#print axioms leg
end CollatzConjecture.WeightedCentrePrefixRawFactorNow
