import Collatz.Community.Ledger.SparseCofinalClockBarrier

/-!
# Finite lower counts for the asymmetric sparse clock barrier

The admissible tails constitute one residue class. At depth L the proof
takes a complete arithmetic progression in the certified reserve, so the
count is for actual distinct parents rather than valuations or addresses.
-/

namespace CollatzConjecture.SparseClockBarrierCount
open Function SparseCofinalClockBarrier

def TailCount (H L : ℕ) : ℕ :=
  (3^L / (2*2^L)) / (2*3^(H+8))

theorem finite_clock_barrier_count (H L : ℕ) (depth : H+13≤ L) :
    ∃ hard : Finset ℕ, hard.card=TailCount H L ∧
      ∀ B∈hard, B < 3^L ∧ TriplingMersenneSupport.S B ∧
        ∀ i g : ℕ, i≤ L → g≤ H → shortcutStep^[i] (9*B-1)≠shortcutStep^[g] B := by
  let M := 3^(H+8)
  let W := 3^L/(2*2^L)
  let J := TailCount H L
  have Mp : 0 < M := by dsimp [M]; positivity
  have Mbig : 17 < M := by
    have lo : (3:ℕ)^8 ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at lo
    omega
  have Mo : M%2=1 := by
    dsimp [M]
    simpa [Nat.odd_iff] using
      (show Odd ((3:ℕ)^(H+8)) from (show Odd (3:ℕ) by decide).pow)
  have C : (2^L).Coprime M := ((by decide : Nat.Coprime 2 3).pow_left L).pow_right _
  obtain ⟨b,bb,phase⟩ := Nat.exists_mul_mod_eq_of_coprime 17 C Mp.ne'
  change 2^L*b ≡ 17 [MOD M] at phase
  let a := if b%2=0 then b+M else b
  have ap : 0 < a := by dsimp [a]; split <;> omega
  have ab : a≤2*M := by dsimp [a]; split <;> omega
  have odd : a%2=1 := by dsimp [a]; split <;> omega
  have shift : a ≡ b [MOD M] := by
    change a%M=b%M
    dsimp [a]
    split
    · simp [Nat.add_mod]
    · rfl
  have phaseA := (shift.mul_left (2^L)).trans phase
  let w (j : ℕ) := a+2*M*j
  have wp (j) : 0 < w j := by dsimp [w]; positivity
  have wphase (j) : 2^L*w j ≡ 17 [MOD M] := by
    have shiftW : w j ≡ a [MOD M] := by
      change (a+2*M*j)%M=a%M
      simp [Nat.add_mod,Nat.mul_mod]
    exact (shiftW.mul_left (2^L)).trans phaseA
  have wbound (j) (hj : j < J) : w j≤ W := by
    have cap : J*(2*M)≤ W := Nat.div_mul_le_self _ _
    have jj : 2*M*(j+1)≤ J*(2*M) := by rw [mul_comm J]; exact Nat.mul_le_mul_left _ (by omega)
    have raw : w j≤2*M*(j+1) := by dsimp [w]; rw [Nat.mul_succ]; omega
    exact raw.trans (jj.trans cap)
  have reserve (j) (hj : j < J) : 2^L*(2*w j)≤3^L := by
    have cap : W*(2*2^L)≤3^L := Nat.div_mul_le_self _ _
    calc
      _ = w j*(2*2^L) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ (wbound j hj)).trans cap
  let k (j : ℕ) := 3^(H+3)*(2^L*w j/M)
  let B (j : ℕ) := 10+144*k j
  have addr (j) : 17+243*k j=2^L*w j := by
    have modEq : (2^L*w j)%M=17 := by
      exact (show (2^L*w j)%M=17%M from wphase j).trans (Nat.mod_eq_of_lt Mbig)
    have calcEq := Nat.mod_add_div (2^L*w j) M
    rw [modEq] at calcEq
    have MF : M=243*3^(H+3) := by
      dsimp [M]
      rw [show H+8=5+(H+3) by omega,pow_add]
      norm_num
    change 17+243*(3^(H+3)*(2^L*w j/M))=2^L*w j
    rw [←mul_assoc,←MF]
    exact calcEq
  have kpos (j) : 0 < k j := by
    have big : (2:ℕ)^13≤2^L := Nat.pow_le_pow_right (by decide) (by omega)
    have p := big.trans (Nat.le_mul_of_pos_right (2^L) (wp j))
    norm_num at p
    have h := addr j
    omega
  have inj : Set.InjOn B ↑(Finset.range J) := by
    intro i _ j _ eq
    have ek : k i=k j := by dsimp [B] at eq;omega
    have ew : 2^L*w i=2^L*w j := by rw [←addr i,←addr j,ek]
    have e1 := Nat.eq_of_mul_eq_mul_left (show 0 < (2:ℕ)^L by positivity) ew
    have e2 : (2*M)*i=(2*M)*j := by dsimp [w] at e1;omega
    exact Nat.eq_of_mul_eq_mul_left (show 0 < 2*M by positivity) e2
  refine ⟨(Finset.range J).image B,by rw [Finset.card_image_of_injOn inj,Finset.card_range],?_⟩
  intro x hx
  obtain ⟨j,jm,rfl⟩ := Finset.mem_image.mp hx
  have jlt := Finset.mem_range.mp jm
  have rs := reserve j jlt
  have eq := addr j
  have p3 : 0 < (3:ℕ)^L := by positivity
  have hB : 27*B j+2=16*(2^L*w j) := by rw [←eq]; dsimp [B]; omega
  have enough : 2*(2^L*w j)≤3^L := by simpa only [show 2^L*(2*w j)=2*(2^L*w j) by ring] using rs
  refine ⟨by omega,sparse_of_odd_run_reserve (kpos j) (wp j) eq rs,?_⟩
  intro i g il gh meet
  have barrier := contact_at_parameters (k:=k j) depth (wp j) (by rfl) eq
  have bp : 0 < B j := by dsimp [B];omega
  have adm : B j%9=1 := by dsimp [B];omega
  have cut := barrier.2 (B j) (B j) i g bp le_rfl adm (Or.inl rfl) il gh meet
  omega

#print axioms finite_clock_barrier_count

end CollatzConjecture.SparseClockBarrierCount
