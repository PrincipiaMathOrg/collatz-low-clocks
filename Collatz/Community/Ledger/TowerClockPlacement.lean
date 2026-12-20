import Collatz.Ledger.MixedResiduesMore

/-!
# Many exact dyadic tower addresses inside one physical budget

The binary price is u=2^s w. For any prescribed dyadic class on the
cofactor w, independently impose w=1 modulo 3. The representatives
produced here all satisfy B/8<u≤B/4 with the same original parent B.
-/
namespace CollatzConjecture.TowerClockPlacement

structure Placed (B s n r w : ℕ) : Prop where
  dyadic : w ≡ r [MOD 2^(n+21)]
  unit : w%3=1
  above : B < 8*(2^s*w)
  below : 4*(2^s*w) ≤ B

/-- The map is strictly increasing, so the first N cofactors give N
distinct prices in the indicated common physical band. -/
theorem many (B s n r N : ℕ) (room : 8*(2^s*(3*2^(n+21)))*(N+1) ≤ B) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i < N, Placed B s n r (f i) := by
  let M:=(2:ℕ)^(n+21)
  let d:=3*M
  let a:=(2:ℕ)^s
  let p:=a*d
  let z:=Nat.chineseRemainder ((by decide : Nat.Coprime 2 3).pow_left (n+21)) r 1
  have zd : z.val < d := by
    have lt := Nat.chineseRemainder_lt_mul ((by decide : Nat.Coprime 2 3).pow_left (n+21)) r 1
      (by positivity) (by decide)
    exact lt.trans_eq (Nat.mul_comm M 3)
  let j:=B/(8*p)
  let f (i : ℕ) := z.val+d*(j+1+i)
  have dp : 0 < d := by dsimp [d,M];positivity
  have ap : 0 < a := by dsimp [a];positivity
  have pp : 0 < p := Nat.mul_pos ap dp
  have first : StrictMono f := by
    intro i i' lt
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega : j+1+i < j+1+i') dp) _
  refine ⟨f,first,?_⟩
  intro i hi
  have rb : (8*p)*j ≤ B := by dsimp only [j];exact Nat.mul_div_le B _
  have rt : B < (8*p)*(j+1) := by
    have rem := Nat.mod_lt B (by positivity : 0 < 8*p)
    have eq := Nat.mod_add_div B (8*p)
    dsimp only [j]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have small : a*z.val < p := Nat.mul_lt_mul_of_pos_left zd ap
  have qr : a*f i=a*z.val+p*j+p*(i+1) := by dsimp only [f,p];ring
  have delta := Nat.mul_le_mul_left p (show i+1 ≤ N by omega)
  have shift : p ≤ p*(i+1) := by rw [Nat.mul_add,Nat.mul_one];omega
  have up : 8*(p*j) ≤ B := by convert rb using 1;ring
  have lo : B < 8*(p*j)+8*p := by convert rt using 1;ring
  change 8*p*(N+1) ≤ B at room
  have space : 8*(p*N)+8*p ≤ B := by convert room using 1;ring
  have addM : M ∣ d*(j+1+i) := by exact ⟨3*(j+1+i),by dsimp only [d];ring⟩
  have add3 : 3 ∣ d*(j+1+i) := by exact ⟨M*(j+1+i),by dsimp only [d];ring⟩
  have bin : f i ≡ r [MOD M] := by
    have drop := z.prop.1.add (Nat.modEq_zero_iff_dvd.mpr addM)
    simpa only [f,Nat.add_zero] using drop
  have ter : f i ≡ 1 [MOD 3] := by
    have drop := z.prop.2.add (Nat.modEq_zero_iff_dvd.mpr add3)
    simpa only [f,Nat.add_zero] using drop
  exact ⟨bin,ter,by change B < 8*(a*f i);omega,by change 4*(a*f i) ≤ B;omega⟩

private theorem diagonal_space (k : ℕ) :
    8*(2^k*(3*2^(k+21)))*(2^k+1) ≤ 2^(3*k+60) := by
  have pos : 0 < (2:ℕ)^k := by positivity
  calc _ ≤ 8*(2^k*(3*2^(k+21)))*(2*2^k) := Nat.mul_le_mul_left _ (by omega)
    _ = 48*2^(3*k+21) := by rw [show 3*k+21=k+(k+21)+k by omega,pow_add (2:ℕ) (k+(k+21)) k,
      pow_add (2:ℕ) k (k+21)];ring
    _ ≤ 2^(3*k+60) := by
      rw [show 3*k+60=39+(3*k+21) by omega,pow_add (2:ℕ) 39]
      exact Nat.mul_le_mul_right _ (by decide)

/-- Grade and clock both move with k; the same cutoff contains at least
2^k distinct addresses. -/
theorem diagonal (B k r : ℕ) (large : 2^(3*k+60) ≤ B) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i < 2^k, Placed B k k r (f i) :=
  many _ _ _ _ _ ((diagonal_space k).trans large)

theorem clock_room {B k : ℕ} (large : 2^(3*k+60) ≤ B) : 10*3^(k+21) < B := by
  have comp := Nat.pow_le_pow_left (by decide : (3:ℕ)≤2^2) (k+21)
  rw [←pow_mul] at comp
  calc _ ≤ 10*2^(2*(k+21)) := Nat.mul_le_mul_left 10 comp
    _ < 16*2^(2*(k+21)) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 2^(4+2*(k+21)) := by rw [pow_add (2:ℕ) 4];rfl
    _ ≤ 2^(3*k+60) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := large

/-- Even the original parent is smaller than the lower tower value
when its binary price is above B/8. -/
theorem crest_above {B s n r w : ℕ} (located : Placed B s n r w) :
    B ≤ 3^(s+2)*w-1 := by
  have v := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) s)
  have hi := located.above
  rw [pow_add,show (3:ℕ)^2=9 by decide]
  have eq : (3^s*9)*w=9*(3^s*w) := by ring
  omega

/-- At high grades the lowest possible value during the exact 21-step
overhead is already above the original physical parent. -/
theorem floor_room {B k n r w : ℕ} (located : Placed B k n r w) (deep : 64 ≤ k) :
    2^21*B < 3^(k+2)*w-1 := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le deep
  have power : 2^25*2^(64+q) ≤ 3^(64+q) := by
    rw [pow_add (2:ℕ) 64,pow_add (3:ℕ) 64,←Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left (by decide) q)
  have wide := Nat.mul_le_mul_right w power
  rw [Nat.mul_assoc] at wide
  have hi := located.above
  have prod := Nat.mul_lt_mul_of_pos_left hi (by positivity : 0 < (2:ℕ)^21)
  rw [pow_add (3:ℕ) (64+q) 2,show (3:ℕ)^2=9 by decide]
  have eq : (3^(64+q)*9)*w=9*(3^(64+q)*w) := by ring
  norm_num at wide prod ⊢
  omega

#print axioms many
#print axioms diagonal
#print axioms floor_room
end CollatzConjecture.TowerClockPlacement
